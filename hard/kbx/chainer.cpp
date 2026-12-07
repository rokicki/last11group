// chainer: turn a trimmed provenance file (provtrim -full) into an explicit
// derivation: for every needed lemma a chain of rewrite steps from its left
// side to its right side, each step using an earlier lemma, a relator, or a
// free cancellation.  The chain is found by a small proof-producing
// Knuth-Bendix completion on the lemma's own dependencies.
//
//   chainer full.txt out.cert -goal NAME WORD [-threads n] relator...
//
// Certificate format (text):
//   rels k            followed by k lines, one relator each
//   L lhs rhs n s1 .. sn     ("-" = empty word)
//     step  idx:rev:pos   replace side (rev ? rhs : lhs) of table entry idx at pos
//     step  d:c:pos       delete the letters c c^-1 at pos (c = 0..3 for a A b B)
//     step  i:c:pos       insert c c^-1 at pos
//   table entries: relators first (relator = empty word), then lemmas in order.
//   The last lemma is  goal = empty.
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>
using namespace std;
typedef vector<uint8_t> W;
struct Step {
  int ref; // >= 0 table index; -1-c free pair of letter c
  bool rev;
  int pos;
};
typedef vector<Step> Chain;
static W parse(const string &s) {
  W w;
  if (s == "-") return w;
  for (char ch : s) {
    const char *p = strchr("aAbB", ch);
    if (!p) {
      fprintf(stderr, "bad letter in %s\n", s.c_str());
      exit(1);
    }
    w.push_back((uint8_t)(p - "aAbB"));
  }
  return w;
}
static string show(const W &w) {
  if (w.empty()) return "-";
  string s;
  for (uint8_t c : w) s += "aAbB"[c];
  return s;
}
static bool greaterSL(const W &a, const W &b) {
  if (a.size() != b.size()) return a.size() > b.size();
  return a > b;
}
static Chain revChain(const Chain &c) {
  Chain r(c.rbegin(), c.rend());
  for (auto &s : r) s.rev = !s.rev;
  return r;
}
static void appendShift(Chain &out, const Chain &c, int shift) {
  for (auto s : c) {
    s.pos += shift;
    out.push_back(s);
  }
}
struct MR {
  W l, r;
  Chain chain; // l -> r
  bool alive = true, done = false;
};
struct Pend {
  W x, y;
  Chain cx, cy; // peak -> x, peak -> y
};
// A small Knuth-Bendix completion that keeps, for every rule, a chain of
// steps over the input lemmas.  Rules whose left side becomes reducible are
// removed (their equation is queued again), so the system stays small.
struct Mini {
  vector<MR> R;
  vector<Pend> pend;
  size_t maxRules, maxChain;
  bool overflow = false, simplify = true;
  chrono::steady_clock::time_point deadline;
  void addInput(const W &u, const W &v, const Chain &c) {
    MR m;
    m.l = u, m.r = v, m.chain = c;
    R.push_back(m);
  }
  void reduce(W &w, Chain &steps) {
    for (;;) {
      bool any = false;
      for (size_t i = 0; i < R.size(); i++) {
        const MR &x = R[i];
        if (!x.alive || x.l.size() > w.size()) continue;
        auto it = search(w.begin(), w.end(), x.l.begin(), x.l.end());
        if (it == w.end()) continue;
        int p = (int)(it - w.begin());
        appendShift(steps, x.chain, p);
        W nw(w.begin(), it);
        nw.insert(nw.end(), x.r.begin(), x.r.end());
        nw.insert(nw.end(), it + x.l.size(), w.end());
        w.swap(nw);
        any = true;
        if (steps.size() > maxChain) {
          overflow = true;
          return;
        }
        break;
      }
      if (!any) return;
    }
  }
  bool join(const W &l, const W &r, Chain &out) {
    W a(l), b(r);
    Chain sa, sb;
    reduce(a, sa);
    reduce(b, sb);
    if (overflow || a != b) return false;
    out = sa;
    Chain rb = revChain(sb);
    out.insert(out.end(), rb.begin(), rb.end());
    return true;
  }
  // l = r also follows if l r^-1 reduces to the empty word: l -> l r^-1 r -> r
  bool joinRel(const W &l, const W &r, Chain &out) {
    W w(l);
    Chain c;
    for (size_t i = r.size(); i-- > 0;) {
      uint8_t x = r[i] ^ 1;
      c.push_back(Step{-1 - (int)x, true, (int)(l.size() + (r.size() - 1 - i))});
    }
    for (size_t i = r.size(); i-- > 0;) w.push_back(r[i] ^ 1);
    Chain sw;
    reduce(w, sw);
    if (overflow || !w.empty()) return false;
    out = c;
    out.insert(out.end(), sw.begin(), sw.end());
    return true;
  }
  // kbx moves letters across an equation (balancing, inverse closure):
  // if l is a prefix (suffix) of a rule's left side u = l t (u = t l), then
  // l = v t^-1 (l = t^-1 v).  Replay that, reducing after every letter.
  bool joinMove(const W &l, const W &r, Chain &out) {
    size_t nr = R.size();
    for (size_t xi = 0; xi < nr && !overflow; xi++) {
      if (!R[xi].alive || R[xi].l.size() <= l.size() || l.empty()) continue;
      const W xl = R[xi].l, xr = R[xi].r;
      const Chain xc = R[xi].chain;
      size_t k = xl.size() - l.size();
      for (int side = 0; side < 2; side++) {
        Chain c;
        W w(xr);
        if (side == 0) {
          if (!equal(l.begin(), l.end(), xl.begin())) continue;
          for (size_t i = 0; i < k; i++) c.push_back(Step{-1 - (int)xl[l.size() + i], true, (int)(l.size() + i)});
          appendShift(c, xc, 0);
          // now  xr t^-1 ; reduce letter by letter
          W done(xr);
          Chain cr;
          reduce(done, cr);
          c.insert(c.end(), cr.begin(), cr.end());
          for (size_t i = k; i-- > 0 && !overflow;) {
            done.push_back(xl[l.size() + i] ^ 1);
            Chain c2;
            reduce(done, c2);
            c.insert(c.end(), c2.begin(), c2.end());
          }
          w = done;
        } else {
          if (!equal(l.begin(), l.end(), xl.begin() + k)) continue;
          for (size_t i = k; i-- > 0;) c.push_back(Step{-1 - (int)(xl[i] ^ 1), true, (int)(k - 1 - i)});
          appendShift(c, xc, (int)k);
          // now  t^-1 xr
          W done;
          for (size_t i = k; i-- > 0;) done.push_back(xl[i] ^ 1);
          done.insert(done.end(), xr.begin(), xr.end());
          Chain c2;
          reduce(done, c2);
          c.insert(c.end(), c2.begin(), c2.end());
          w = done;
        }
        if (overflow) return false;
        Chain rest;
        if (join(w, r, rest) || (!overflow && joinRel(w, r, rest))) {
          out = c;
          out.insert(out.end(), rest.begin(), rest.end());
          return true;
        }
      }
    }
    return false;
  }
  bool joinAny(const W &l, const W &r, Chain &out) {
    if (join(l, r, out)) return true;
    if (overflow) return false;
    return joinRel(l, r, out);
  }
  // Turn the queued equations into rules; returns true if any rule was added.
  bool drain() {
    bool added = false;
    while (!pend.empty() && !overflow) {
      if (chrono::steady_clock::now() > deadline) {
        overflow = true;
        break;
      }
      Pend p;
      p.x.swap(pend.back().x), p.y.swap(pend.back().y);
      p.cx.swap(pend.back().cx), p.cy.swap(pend.back().cy);
      pend.pop_back();
      Chain sx, sy;
      reduce(p.x, sx);
      reduce(p.y, sy);
      if (overflow) break;
      if (p.x == p.y) continue;
      MR n;
      Chain c;
      if (greaterSL(p.x, p.y)) {
        n.l = p.x, n.r = p.y;
        c = revChain(sx);
        Chain t = revChain(p.cx);
        c.insert(c.end(), t.begin(), t.end());
        c.insert(c.end(), p.cy.begin(), p.cy.end());
        c.insert(c.end(), sy.begin(), sy.end());
      } else {
        n.l = p.y, n.r = p.x;
        c = revChain(sy);
        Chain t = revChain(p.cy);
        c.insert(c.end(), t.begin(), t.end());
        c.insert(c.end(), p.cx.begin(), p.cx.end());
        c.insert(c.end(), sx.begin(), sx.end());
      }
      if (c.size() > maxChain) {
        overflow = true;
        break;
      }
      n.chain.swap(c);
      R.push_back(n);
      added = true;
      // rules whose left side contains the new one are replaced by their equation
      const W nl = R.back().l, nr = R.back().r;
      const Chain nc = R.back().chain;
      for (size_t i = 0; simplify && i + 1 < R.size(); i++) {
        MR &x = R[i];
        if (!x.alive || x.l.size() < nl.size()) continue;
        auto it = search(x.l.begin(), x.l.end(), nl.begin(), nl.end());
        if (it == x.l.end()) continue;
        int q = (int)(it - x.l.begin());
        Pend e;
        e.x = x.r, e.cx = x.chain;
        e.y.assign(x.l.begin(), it);
        e.y.insert(e.y.end(), nr.begin(), nr.end());
        e.y.insert(e.y.end(), it + nl.size(), x.l.end());
        appendShift(e.cy, nc, q);
        x.alive = false;
        pend.push_back(e);
      }
    }
    return added;
  }
  void overlaps(size_t i, size_t j) {
    const MR &A = R[i], &B = R[j];
    int n = (int)A.l.size(), mlen = (int)B.l.size();
    for (int t = 1; t < min(n, mlen); t++) {
      if (!equal(A.l.end() - t, A.l.end(), B.l.begin())) continue;
      Pend e;
      e.x = A.r;
      e.x.insert(e.x.end(), B.l.begin() + t, B.l.end());
      e.cx = A.chain;
      e.y.assign(A.l.begin(), A.l.end() - t);
      e.y.insert(e.y.end(), B.r.begin(), B.r.end());
      appendShift(e.cy, B.chain, n - t);
      pend.push_back(e);
    }
    // without simplification: B.l inside A.l is a critical pair too
    if (!simplify && mlen <= n && i != j) {
      for (int p = 0; p + mlen <= n; p++) {
        if (!equal(B.l.begin(), B.l.end(), A.l.begin() + p)) continue;
        Pend e;
        e.x = A.r, e.cx = A.chain;
        e.y.assign(A.l.begin(), A.l.begin() + p);
        e.y.insert(e.y.end(), B.r.begin(), B.r.end());
        e.y.insert(e.y.end(), A.l.begin() + p + mlen, A.l.end());
        appendShift(e.cy, B.chain, p);
        pend.push_back(e);
      }
    }
  }
  // Complete until l and r are joinable.
  bool prove(const W &l, const W &r, Chain &out, double tmax) {
    auto t0 = chrono::steady_clock::now();
    deadline = t0 + chrono::milliseconds((long long)(tmax * 1000));
    // the input lemmas may reduce each other: start from their equations
    if (simplify) {
      vector<MR> in;
      in.swap(R);
      for (auto &m : in) {
        Pend e;
        e.x = m.l, e.y = m.r, e.cy = m.chain; // peak = m.l
        pend.push_back(e);
      }
      reverse(pend.begin(), pend.end());
    }
    drain();
    if (overflow) return false;
    if (joinAny(l, r, out)) return true;
    if (overflow) return false;
    if (joinMove(l, r, out)) return true;
    for (;;) {
      if (overflow) return false;
      // next rule: the oldest alive unprocessed one.  (Shortest-first would
      // let the partial system run away before the long parents of the
      // target are ever overlapped.)
      size_t best = SIZE_MAX;
      for (size_t i = 0; i < R.size(); i++)
        if (R[i].alive && !R[i].done) {
          best = i;
          break;
        }
      if (best == SIZE_MAX) return false; // complete, and still not joinable
      R[best].done = true;
      size_t nr = R.size();
      for (size_t j = 0; j < nr; j++)
        if (R[j].alive && R[j].done) {
          overlaps(best, j);
          if (j != best) overlaps(j, best);
        }
      if (drain()) {
        if (joinAny(l, r, out)) return true;
      }
      if (R.size() > maxRules) return false;
      if (chrono::duration<double>(chrono::steady_clock::now() - t0).count() > tmax) return false;
    }
  }
};
// Fallback that replays the shape of a kbx step exactly.  kbx takes a peak
// word p (a rule's left side, an overlap of two, or a left side with the
// inverse of its first/last letter attached), rewrites it once in two ways,
// reduces both results (always the redex that ends first), and possibly
// moves trailing letters t of the longer side across.  So for the right p:
//   l t  and  y  are among the reducts of p,  and  r is a reduct of y t^-1.
struct Replay {
  vector<MR> R; // input rules, both versions of everything
  size_t budget = 0;
  set<W> seen;
  typedef vector<pair<W, Chain>> Set;
  static W apply(const W &w, const MR &x, int p) {
    W nw(w.begin(), w.begin() + p);
    nw.insert(nw.end(), x.r.begin(), x.r.end());
    nw.insert(nw.end(), w.begin() + p + x.l.size(), w.end());
    return nw;
  }
  // all normal forms reachable by always rewriting a redex that ends first
  void lnf(const W &w0, Chain &c0, Set &out) {
    // depth-first over the (rare) choices, with an explicit stack
    vector<pair<W, Chain>> stk;
    stk.push_back(make_pair(w0, c0));
    while (!stk.empty()) {
      W w;
      Chain c;
      w.swap(stk.back().first);
      c.swap(stk.back().second);
      stk.pop_back();
      for (;;) {
        if (out.size() >= 32 || ++budget > 200000) break;
        if (!seen.insert(w).second) break;
        size_t best = SIZE_MAX;
        vector<pair<int, int>> cand;
        for (size_t i = 0; i < R.size(); i++) {
          const W &l = R[i].l;
          if (l.size() > w.size()) continue;
          auto it = search(w.begin(), w.end(), l.begin(), l.end());
          if (it == w.end()) continue;
          size_t e = (it - w.begin()) + l.size();
          if (e < best) best = e, cand.clear();
          if (e == best) cand.push_back(make_pair((int)i, (int)(it - w.begin())));
        }
        if (cand.empty()) {
          bool dup = false;
          for (auto &o : out)
            if (o.first == w) dup = true;
          if (!dup) out.push_back(make_pair(w, c));
          break;
        }
        for (size_t k = 1; k < cand.size() && stk.size() < 64; k++) {
          Chain c2(c);
          appendShift(c2, R[cand[k].first].chain, cand[k].second);
          stk.push_back(make_pair(apply(w, R[cand[k].first], cand[k].second), c2));
        }
        appendShift(c, R[cand[0].first].chain, cand[0].second);
        w = apply(w, R[cand[0].first], cand[0].second);
      }
    }
  }
  // reducts of p: one arbitrary rewrite, then lnf
  void reducts(const W &p, Set &out) {
    for (size_t i = 0; i < R.size(); i++) {
      const W &l = R[i].l;
      if (l.size() > p.size()) continue;
      for (size_t q = 0; q + l.size() <= p.size(); q++) {
        if (!equal(l.begin(), l.end(), p.begin() + q)) continue;
        Chain c;
        appendShift(c, R[i].chain, (int)q);
        lnf(apply(p, R[i], (int)q), c, out);
      }
    }
  }
  bool tryPeak(const W &p, const W &l, const W &r, Chain &out) {
    Set S;
    budget = 0;
    seen.clear();
    reducts(p, S);
    for (int sw = 0; sw < 2; sw++) {
      const W &L = sw ? r : l, &Rr = sw ? l : r;
      for (auto &a : S) {
        if (a.first.size() < L.size() || !equal(L.begin(), L.end(), a.first.begin())) continue;
        W t(a.first.begin() + L.size(), a.first.end());
        for (auto &y : S) {
          // y t^-1 -> ... -> Rr, a letter at a time
          Set cur(1, make_pair(y.first, Chain())), nxt;
          for (size_t i = t.size(); i-- > 0;) {
            nxt.clear();
            for (auto &w : cur) {
              W w2(w.first);
              w2.push_back(t[i] ^ 1);
              Chain c(w.second);
              seen.clear();
              lnf(w2, c, nxt);
            }
            cur.swap(nxt);
          }
          for (auto &w : cur) {
            if (w.first != Rr) continue;
            // L -> L t t^-1 <- p t^-1 -> y t^-1 -> Rr
            Chain c;
            for (size_t i = 0; i < t.size(); i++) c.push_back(Step{-1 - (int)t[i], true, (int)(L.size() + i)});
            Chain up = revChain(a.second);
            c.insert(c.end(), up.begin(), up.end());
            c.insert(c.end(), y.second.begin(), y.second.end());
            c.insert(c.end(), w.second.begin(), w.second.end());
            out = sw ? revChain(c) : c;
            return true;
          }
        }
      }
    }
    return false;
  }
  bool prove(const W &l, const W &r, Chain &out) {
    size_t n = R.size();
    {
      // plain reduction of both sides
      Set sl, sr;
      Chain c;
      budget = 0;
      seen.clear();
      lnf(l, c, sl);
      c.clear();
      seen.clear();
      lnf(r, c, sr);
      for (auto &x : sl)
        for (auto &y : sr)
          if (x.first == y.first) {
            out = x.second;
            Chain up = revChain(y.second);
            out.insert(out.end(), up.begin(), up.end());
            return true;
          }
    }
    for (size_t i = 0; i < n; i++) {
      const W &u = R[i].l;
      if (tryPeak(u, l, r, out)) return true;
      if (u.size() >= 2) {
        W p(1, u[0] ^ 1);
        p.insert(p.end(), u.begin(), u.end());
        if (tryPeak(p, l, r, out)) return true;
        p = u;
        p.push_back(u.back() ^ 1);
        if (tryPeak(p, l, r, out)) return true;
      }
    }
    for (size_t i = 0; i < n; i++)
      for (size_t j = 0; j < n; j++) {
        const W &A = R[i].l, &B = R[j].l;
        for (size_t t = 1; t < min(A.size(), B.size()); t++) {
          if (!equal(A.end() - t, A.end(), B.begin())) continue;
          W p(A);
          p.insert(p.end(), B.begin() + t, B.end());
          if (tryPeak(p, l, r, out)) return true;
        }
      }
    return false;
  }
};
struct Entry {
  W l, r;
  vector<uint64_t> deps;
  uint64_t ser;
  bool isN, isGoal;
};
int main(int argc, char **argv) {
  const char *inf = argv[1], *outf = argv[2];
  vector<W> rels;
  map<string, W> goalWords;
  size_t ngoalsSeen = 0;
  int nthreads = 8;
  double tmax = 20;
  size_t maxRules = 4000;
  for (int i = 3; i < argc; i++) {
    if (!strcmp(argv[i], "-goal")) goalWords[argv[i + 1]] = parse(argv[i + 2]), i += 2;
    else if (!strcmp(argv[i], "-goals")) {
      // file of lines "name word"
      FILE *gf = fopen(argv[++i], "r");
      static char nm[256], wd[1 << 20];
      while (gf && fscanf(gf, "%255s %1048575s", nm, wd) == 2) goalWords[nm] = parse(wd);
      if (gf) fclose(gf);
    }
    else if (!strcmp(argv[i], "-threads")) nthreads = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-tmax")) tmax = atof(argv[++i]);
    else if (!strcmp(argv[i], "-maxrules")) maxRules = atol(argv[++i]);
    else rels.push_back(parse(argv[i]));
  }
  // table: relators, then entries
  vector<Entry> ent;
  unordered_map<uint64_t, vector<int>> vers; // serial -> entry indices, in order
  unordered_map<uint64_t, W> lhsOf;
  {
    FILE *f = fopen(inf, "r");
    static char buf[1 << 22];
    while (fgets(buf, sizeof buf, f)) {
      vector<string> tok;
      for (char *p = strtok(buf, " \n"); p; p = strtok(nullptr, " \n")) tok.push_back(p);
      if (tok.empty()) continue;
      Entry e;
      e.isN = e.isGoal = false;
      size_t d0;
      if (tok[0] == "R" || tok[0] == "X") {
        e.ser = strtoull(tok[1].c_str(), nullptr, 10);
        e.l = parse(tok[2]);
        e.r = parse(tok[3]);
        lhsOf[e.ser] = e.l;
        d0 = 4;
      } else if (tok[0] == "N") {
        e.ser = strtoull(tok[1].c_str(), nullptr, 10);
        e.l = lhsOf[e.ser];
        e.r = parse(tok[2]);
        e.isN = true;
        d0 = 3;
      } else {
        if (!goalWords.count(tok[1])) continue;
        e.ser = UINT64_MAX;
        e.l = goalWords[tok[1]];
        ngoalsSeen++;
        e.isGoal = true;
        d0 = 2;
      }
      for (size_t i = d0; i < tok.size(); i++) e.deps.push_back(strtoull(tok[i].c_str(), nullptr, 10));
      ent.push_back(e);
    }
    fclose(f);
  }
  if (ngoalsSeen != goalWords.size()) {
    fprintf(stderr, "%zu of %zu goals found in %s\n", ngoalsSeen, goalWords.size(), inf);
    return 1;
  }
  int nrel = (int)rels.size();
  // versions available to entry i: those with index < i
  vector<vector<int>> dlist(ent.size());
  for (size_t i = 0; i < ent.size(); i++) {
    Entry &e = ent[i];
    vector<uint64_t> ds = e.deps;
    if (e.isN) ds.push_back(e.ser);
    for (uint64_t d : ds) {
      auto it = vers.find(d);
      if (it == vers.end()) {
        fprintf(stderr, "entry %zu depends on serial %llu, not seen before it\n", i, (unsigned long long)d);
        return 1;
      }
      for (int x : it->second) dlist[i].push_back(x);
    }
    if (!e.isGoal) vers[e.ser].push_back((int)i);
  }
  vector<Chain> chains(ent.size());
  vector<char> ok(ent.size(), 0), usedRels(ent.size(), 0);
  atomic<size_t> next(0), nfail(0), ndone(0), nreplay(0);
  auto work = [&]() {
    for (;;) {
      size_t i = next.fetch_add(1);
      if (i >= ent.size()) break;
      const Entry &e = ent[i];
      if (!dlist[i].empty()) {
        Replay rp;
        for (int c = 0; c < 4; c++) rp.R.push_back(MR{W{(uint8_t)c, (uint8_t)(c ^ 1)}, W{}, Chain{Step{-1 - c, false, 0}}});
        for (int x : dlist[i]) {
          const W &u = ent[x].l, &v = ent[x].r;
          if (u == v) continue;
          if (greaterSL(u, v)) rp.R.push_back(MR{u, v, Chain{Step{nrel + x, false, 0}}});
          else rp.R.push_back(MR{v, u, Chain{Step{nrel + x, true, 0}}});
        }
        Chain c;
        if (rp.prove(e.l, e.r, c)) {
          chains[i].swap(c);
          ok[i] = 1;
          nreplay++;
        }
      }
      // passes: plain completion on the dependencies; the same with the
      // relators; then both again with rule simplification
      for (int pass4 = 0; pass4 < 4 && !ok[i]; pass4++) {
        int pass = pass4 & 1;
        Mini mk;
        mk.simplify = pass4 >= 2;
        mk.maxRules = maxRules;
        mk.maxChain = 2000000;
        for (int c = 0; c < 4; c++) mk.addInput(W{(uint8_t)c, (uint8_t)(c ^ 1)}, W{}, Chain{Step{-1 - c, false, 0}});
        auto add = [&](const W &u, const W &v, int idx) {
          if (u == v) return;
          if (greaterSL(u, v)) mk.addInput(u, v, Chain{Step{idx, false, 0}});
          else mk.addInput(v, u, Chain{Step{idx, true, 0}});
        };
        {
          vector<int> dl(dlist[i]);
          stable_sort(dl.begin(), dl.end(), [&](int p, int q) {
            return ent[p].l.size() + ent[p].r.size() < ent[q].l.size() + ent[q].r.size();
          });
          for (int x : dl) add(ent[x].l, ent[x].r, nrel + x);
        }
        if (pass == 1 || dlist[i].empty())
          for (int k = 0; k < nrel; k++) add(rels[k], W{}, k);
        Chain c;
        if (mk.prove(e.l, e.r, c, tmax)) {
          chains[i].swap(c);
          ok[i] = 1;
          usedRels[i] = (pass == 1 || dlist[i].empty());
        }
      }
      if (!ok[i]) nfail++;
      size_t d = ++ndone;
      if (d % 10000 == 0) fprintf(stderr, "%zu / %zu done, %zu failed\n", d, ent.size(), nfail.load());
    }
  };
  vector<thread> th;
  for (int t = 0; t < nthreads; t++) th.emplace_back(work);
  for (auto &t : th) t.join();
  FILE *o = fopen(outf, "w");
  fprintf(o, "rels %d\n", nrel);
  for (auto &r : rels) fprintf(o, "%s\n", show(r).c_str());
  size_t totSteps = 0, maxSteps = 0, withRels = 0;
  for (size_t i = 0; i < ent.size(); i++) {
    if (!ok[i]) {
      fprintf(o, "F %s %s\n", show(ent[i].l).c_str(), show(ent[i].r).c_str());
      continue;
    }
    fprintf(o, "L %s %s %zu", show(ent[i].l).c_str(), show(ent[i].r).c_str(), chains[i].size());
    for (auto &s : chains[i]) {
      if (s.ref >= 0) fprintf(o, " %d:%d:%d", s.ref, (int)s.rev, s.pos);
      else fprintf(o, " %c:%d:%d", s.rev ? 'i' : 'd', -1 - s.ref, s.pos);
    }
    fprintf(o, "\n");
    totSteps += chains[i].size();
    maxSteps = max(maxSteps, chains[i].size());
    withRels += usedRels[i];
  }
  fclose(o);
  printf("%zu by replay; ", nreplay.load());
  printf("%zu lemmas, %zu failed, %zu used the relators; %zu steps in all, longest chain %zu\n",
         ent.size(), nfail.load(), withRels, totSteps, maxSteps);
  for (size_t i = 0, shown = 0; i < ent.size() && shown < 10; i++)
    if (!ok[i]) {
      printf("FAILED entry %zu serial %llu%s: %s = %s (%zu deps)\n", i, (unsigned long long)ent[i].ser,
             ent[i].isN ? " (rhs update)" : "", show(ent[i].l).c_str(), show(ent[i].r).c_str(), dlist[i].size());
      shown++;
    }
  return nfail.load() ? 2 : 0;
}
