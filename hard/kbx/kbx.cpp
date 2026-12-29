// kbx: Knuth-Bendix completion for 2-generator groups (shortlex,
// letters a<A<b<B, A=a^-1, B=b^-1).            (v4; earlier stages: kbx_v*.cpp)
//
// Structure (built so that the expensive part is read-only and can be run
// by several threads):
//
//   repeat
//     take the next `batch` rules from the queue (oldest first)
//     GENERATE (read-only, parallel): for each such rule k, form its overlaps
//       with all older processed rules and reduce both sides against the
//       frozen automaton; orient and balance each non-trivial result, and
//       close it under overlaps with the inverse rules (its "rotations").
//       The output is a list of proposed rules.
//     MERGE (sequential, in rule order): insert each proposed rule into the
//       automaton.  The insertion itself detects a reducible left-hand side;
//       only then is the proposal re-reduced the slow way.
//   occasionally TIDY: find rules whose LHS has become reducible (parallel),
//     drop them and re-propose their equations; when more than half of all
//     stored rules are dead, compact storage and rebuild the automaton.
//
// Reduction uses one Aho-Corasick automaton over all left-hand sides, with
// one table lookup per letter.  It is updated incrementally on insertion
// (inverse failure links locate the transitions that change), so there is
// no rebuild between tidies.  The result is deterministic for a given
// -batch, whatever the number of threads.
//
// usage: kbx [-batch n] [-threads t] [-tidy n] [-noskip] [-noinv]
//            [-maxrules n] relator...          (relators over aAbB)
#include <algorithm>
#include <array>
#include <atomic>
#include <condition_variable>
#include <functional>
#include <limits>
#include <mutex>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <unordered_set>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>
#include <sys/mman.h>
using namespace std;
typedef uint8_t L;
typedef vector<L> W;
typedef int64_t sid; // state index (stored in 5 bytes)
typedef int64_t rid; // rule index
// 16 bytes.  anchor/tlen: the last tlen states on the LHS path are not
// stored ("virtual tail"); anchor is the last stored state before them.
struct Rule {
  uint64_t off : 40;
  uint64_t ll : 16;
  uint64_t alive : 1;
  uint64_t proc : 1;
  uint64_t anchor : 38;
  uint64_t rl : 16;
  uint64_t tlen : 8;
  Rule() : off(0), ll(0), alive(0), proc(0), anchor(0), rl(0), tlen(0) {}
};
static vector<uint8_t> pool;
static vector<Rule> rules;
static size_t nalive = 0;
// ---- provenance: every rule gets a serial number that survives compaction;
// every equation in flight carries the serials of the rules it was derived
// from (overlap partners and every rule applied in a reduction).
typedef vector<uint64_t> Dp;
static bool prov = false;
static FILE *provF = nullptr;
static vector<uint64_t> ruleSer;
static uint64_t nextSer = 0;
// Second pass ("-cone file -chain out"): the needed serials are known.  Every
// worker-local rule gets an auxiliary id (>= AUXBASE) and is recorded with its
// direct dependencies, so that each recorded lemma follows from its
// dependencies by one elementary completion step.  Only needed lemmas (and the
// auxiliary lemmas they depend on) are written, as text.
static const uint64_t AUXBASE = 1ULL << 39;
static bool provAux = false;
static FILE *chainF = nullptr;
static vector<bool> coneSet;
static std::atomic<uint64_t> auxCtr{0};
struct AuxRec {
  uint64_t id;
  vector<uint8_t> l, r;
  Dp d;
};
typedef std::shared_ptr<vector<AuxRec>> Pack;
static std::unordered_set<uint64_t> auxWritten;
static inline bool inCone(uint64_t ser) { return ser < coneSet.size() && coneSet[ser]; }
static void chainWord(const vector<uint8_t> &w) {
  if (w.empty()) fputc('-', chainF);
  for (uint8_t c : w) fputc("aAbB"[c], chainF);
}
static void chainDeps(const Dp &d) {
  for (uint64_t x : d) fprintf(chainF, " %llu", (unsigned long long)x);
  fputc('\n', chainF);
}
// write the auxiliary lemmas that the dependencies d need (dependencies first)
static void chainAux(const Dp &d, const vector<Pack> &packs) {
  vector<pair<const AuxRec *, size_t>> st;
  auto find = [&](uint64_t id) -> const AuxRec * {
    for (auto &p : packs) {
      if (p->empty() || id < p->front().id || id > p->back().id) continue;
      auto it = lower_bound(p->begin(), p->end(), id, [](const AuxRec &a, uint64_t v) { return a.id < v; });
      if (it != p->end() && it->id == id) return &*it;
    }
    fprintf(stderr, "internal error: auxiliary lemma %llu not in any pack\n", (unsigned long long)id);
    exit(1);
  };
  auto push = [&](uint64_t id) {
    if (id < AUXBASE || auxWritten.count(id)) return;
    st.push_back(make_pair(find(id), (size_t)0));
  };
  for (uint64_t x : d) {
    push(x);
    while (!st.empty()) {
      const AuxRec *a = st.back().first;
      size_t &i = st.back().second;
      if (auxWritten.count(a->id)) {
        st.pop_back();
        continue;
      }
      if (i < a->d.size()) {
        uint64_t y = a->d[i++];
        push(y);
        continue;
      }
      auxWritten.insert(a->id);
      fprintf(chainF, "X %llu ", (unsigned long long)a->id);
      chainWord(a->l);
      fputc(' ', chainF);
      chainWord(a->r);
      chainDeps(a->d);
      st.pop_back();
    }
  }
}
static inline void dnorm(Dp &d) {
  sort(d.begin(), d.end());
  d.erase(unique(d.begin(), d.end()), d.end());
}
static void provWords(const W &l, const W &r) {
  uint16_t ll = (uint16_t)l.size(), rl = (uint16_t)r.size();
  fwrite(&ll, 2, 1, provF);
  fwrite(&rl, 2, 1, provF);
  uint8_t acc = 0;
  size_t n = 0;
  for (int h = 0; h < 2; h++)
    for (L c : (h ? r : l)) {
      acc |= (uint8_t)(c << (2 * (n & 3)));
      if ((++n & 3) == 0) fputc(acc, provF), acc = 0;
    }
  if (n & 3) fputc(acc, provF);
}
static void provDeps(const Dp &d) {
  uint32_t nd = (uint32_t)d.size();
  fwrite(&nd, 4, 1, provF);
  for (uint64_t x : d) fwrite(&x, 5, 1, provF);
}
// type 'R': new rule; 'N': new right-hand side for an existing rule
static void provRule(char type, uint64_t ser, const W &l, const W &r, const Dp &d,
                     const vector<Pack> *packs = nullptr) {
  if (provAux) {
    if (!inCone(ser)) return;
    static const vector<Pack> none;
    chainAux(d, packs ? *packs : none);
    if (type == 'R') {
      fprintf(chainF, "R %llu ", (unsigned long long)ser);
      chainWord(l);
      fputc(' ', chainF);
    } else
      fprintf(chainF, "N %llu ", (unsigned long long)ser);
    chainWord(r);
    chainDeps(d);
    return;
  }
  fputc(type, provF);
  fwrite(&ser, 8, 1, provF);
  provWords(l, r);
  provDeps(d);
}

static inline L getL(uint64_t off, uint32_t i) {
  return (pool[off + (i >> 2)] >> ((i & 3) * 2)) & 3;
}
static inline void putL(uint64_t off, uint32_t i, L c) {
  uint8_t &b = pool[off + (i >> 2)];
  b = (b & ~(3 << ((i & 3) * 2))) | (c << ((i & 3) * 2));
}
static void getLhs(rid r, W &w) {
  const Rule &x = rules[r];
  w.resize(x.ll);
  for (uint32_t i = 0; i < x.ll; i++) w[i] = getL(x.off, i);
}
static void getRhs(rid r, W &w) {
  const Rule &x = rules[r];
  w.resize(x.rl);
  for (uint32_t i = 0; i < x.rl; i++) w[i] = getL(x.off, x.ll + i);
}

static double now() {
  return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();
}
static double tWalk = 0, tIns = 0, tRetryPar = 0, tRetrySer = 0;
static uint64_t retryItems = 0;
// ---- automaton ----------------------------------------------------------------
// All states live in one preallocated block, 40 bytes each: eight 5-byte
// little-endian fields.  Fields 0..3 are the transitions: bit 39 = "the word
// read ends with the LHS of rule <low 38 bits>", bit 38 = "own": the target
// is this state's trie child, or the rule's LHS is exactly this state's word
// plus the letter.  Fields 4..7 are the failure link and the child list of
// the failure tree (first child, next, previous); all ones = none.  A dead
// state (its word contains an LHS) has failure link = none.
static const uint64_t M40 = (1ULL << 40) - 1, M37 = (1ULL << 37) - 1;
static const uint64_t FMATCH = 1ULL << 39, FOWN = 1ULL << 38, FTAIL = 1ULL << 37;
// A third kind of transition (always "own"): TAIL(j), the entry to the
// virtual tail of rule j.  Decoded it is TBASE - j.  The states of a tail
// are not stored; while reading, a position inside the tail of rule j after
// q letters of it is the "virtual state" VB + (j << 8) + q.  Nothing stored
// ever refers to a virtual state: a tail state is made real ("materialised")
// the moment a failure link or an inherited transition would need it.
static const sid TBASE = -(1LL << 50), VB = 1LL << 60, HIDDEN = INT64_MIN;
static inline bool isTailV(sid v) { return v <= TBASE; }
static inline rid tailRule(sid v) { return (rid)(TBASE - v); }
static bool useTails = true;
enum { F_FL = 4, F_FC, F_FN, F_FP };
static uint8_t *sbase = nullptr;
static size_t nstates = 0, capStates = 0;
static thread_local uint64_t nretarget = 0;
// A worker's private automaton over its own rules only (ids from 0).  It
// is small enough to stay in the cache.  While `ov` points to one, all the
// automaton code below works on it instead of the shared block; reduction
// runs the shared automaton and the private one side by side.
struct LRule {
  W l, r;
  bool alive;
  Dp d;
  uint64_t aux = 0;
};
struct Ov {
  size_t nloc = 0;
  vector<uint8_t> loc;
  vector<LRule> lr;
  vector<rid> killed;
  bool bailed = false;
  Pack pack;             // this job's auxiliary lemmas (filled at the end)
  vector<Pack> inPacks;  // packs the job's source equations depend on
};
static thread_local Ov *ov = nullptr;
static inline uint64_t fgetAt(const uint8_t *b, sid s, int i) {
  uint64_t v;
  memcpy(&v, b + s * 40 + i * 5, 8);
  return v & M40;
}
static inline uint64_t fget(sid s, int i) {
  Ov *o = ov;
  return fgetAt(o ? o->loc.data() : sbase, s, i);
}
static inline void fput(sid s, int i, uint64_t v) {
  Ov *o = ov;
  memcpy((o ? o->loc.data() : sbase) + s * 40 + i * 5, &v, 5);
}
static inline sid dec(uint64_t v) {
  sid x = (sid)(v & M37);
  return (v & FMATCH) ? ~x : (v & FTAIL) ? TBASE - x : x;
}
static inline sid trgAt(const uint8_t *b, sid s, int c) { return dec(fgetAt(b, s, c)); }
// transition, decoded: >= 0 next state; < 0 rule ~v
static inline sid trg(sid s, int c) { return dec(fget(s, c)); }
static inline bool own(sid s, int c) { return (fget(s, c) & FOWN) != 0; }
static inline void trs(sid s, int c, sid v, bool o) {
  uint64_t x = isTailV(v) ? ((uint64_t)tailRule(v) | FTAIL)
                          : v < 0 ? ((uint64_t)~v | FMATCH) : (uint64_t)v;
  if (o) x |= FOWN;
  fput(s, c, x);
}
static inline sid lget(sid s, int i) {
  uint64_t v = fget(s, i);
  return v == M40 ? -1 : (sid)v;
}
static inline void lput(sid s, int i, sid v) { fput(s, i, v < 0 ? M40 : (uint64_t)v); }
static void allocStates(double gb) {
  capStates = (size_t)(gb * 1e9 / 40);
  size_t bytes = capStates * 40 + 4096;
  void *p = mmap(nullptr, bytes, PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
  if (p == MAP_FAILED) {
    fprintf(stderr, "cannot reserve %.0f GB for states\n", gb);
    exit(1);
  }
#ifdef MADV_HUGEPAGE
  madvise(p, bytes, MADV_HUGEPAGE);
#endif
  sbase = (uint8_t *)p;
}
// give back the memory of the states beyond the current count
static void releaseTail(size_t oldCount) {
  size_t a = (nstates * 40 + 4096 + 4095) / 4096 * 4096, b = oldCount * 40 / 4096 * 4096;
  if (b > a) {
#ifdef __linux__
    madvise(sbase + a, b - a, MADV_DONTNEED);
#else
    madvise(sbase + a, b - a, MADV_FREE);
#endif
  }
}
static inline void flink(sid x, sid f) {
  sid h = lget(f, F_FC);
  lput(x, F_FL, f);
  lput(x, F_FP, -1);
  lput(x, F_FN, h);
  if (h >= 0) lput(h, F_FP, x);
  lput(f, F_FC, x);
}
static inline void funlink(sid x) {
  sid f = lget(x, F_FL), p = lget(x, F_FP), nx = lget(x, F_FN);
  if (p >= 0) lput(p, F_FN, nx);
  else lput(f, F_FC, nx);
  if (nx >= 0) lput(nx, F_FP, p);
}
static thread_local vector<sid> stk, pruned;
// Every state y in the failure subtree of p whose c-transition is oldv gets
// newv (not "own").  States where it differs are returned in `pruned`.
static void retarget(sid p, int c, sid oldv, sid newv) {
  pruned.clear();
  stk.clear();
  stk.push_back(p);
  while (!stk.empty()) {
    sid y = stk.back();
    stk.pop_back();
    nretarget++;
    if (trg(y, c) == oldv) {
      trs(y, c, newv, false);
      for (sid w = lget(y, F_FC); w >= 0; w = lget(w, F_FN)) stk.push_back(w);
    } else
      pruned.push_back(y);
  }
}
// Rules found reducible by an insertion are flagged at once and listed
// here; the caller re-queues their equations.
static vector<rid> killedNow;
static uint64_t nkillEv = 0, nkillSame = 0, nkillProc = 0;
static thread_local uint64_t ndeadStates = 0;
static rid mergeStartId = 0;
static inline void killRule(rid j) {
  Ov *o = ov;
  if (o) {
    if (o->lr[j].alive) {
      o->lr[j].alive = false;
      o->killed.push_back(j);
    }
    return;
  }
  if (rules[j].alive) {
    rules[j].alive = 0;
    nalive--;
    nkillEv++;
    if (j >= mergeStartId) nkillSame++;
    if (rules[j].proc) nkillProc++;
    killedNow.push_back(j);
  }
}
// The trie subtree at z has become unreachable: kill its rules and take
// its states out of the failure tree.
static thread_local vector<sid> st3;
static void killSubtree(sid z) {
  st3.clear();
  st3.push_back(z);
  while (!st3.empty()) {
    sid x = st3.back();
    st3.pop_back();
    if (lget(x, F_FL) < 0) continue;
    funlink(x);
    lput(x, F_FL, -1);
    ndeadStates++;
    for (int c = 0; c < 4; c++) {
      uint64_t raw = fget(x, c);
      if (!(raw & FOWN)) continue;
      if (raw & (FMATCH | FTAIL)) killRule((rid)(raw & M37));
      else st3.push_back((sid)(raw & M37));
    }
  }
}
// Every state in the failure subtree of p0 whose word, followed by c, ends
// with the LHS of rule r gets a c-transition signalling r.  Initially those
// are the states whose c-transition is old0.  A state met on the way that
// has its own trie child or its own rule there loses it (that word ends
// with the LHS of r), and the search continues below it.
static void signalRule(sid p0, int c, sid old0, rid r) {
  vector<pair<sid, sid>> wk;
  vector<sid> pr;
  wk.push_back(make_pair(p0, old0));
  while (!wk.empty()) {
    sid p = wk.back().first, oldv = wk.back().second;
    wk.pop_back();
    retarget(p, c, oldv, ~(sid)r);
    pr = pruned;
    for (sid y : pr) {
      if (lget(y, F_FL) < 0) continue;
      if (!own(y, c)) continue;
      sid z = trg(y, c);
      if (z >= 0) killSubtree(z);
      else if (isTailV(z)) killRule(tailRule(z));
      else killRule((rid)~z);
      wk.push_back(make_pair(y, z));
    }
  }
}
static sid newState() {
  Ov *o = ov;
  if (o) {
    sid x = (sid)o->nloc++;
    if (o->loc.size() < o->nloc * 40 + 8) o->loc.resize(o->nloc * 80 + 4096);
    lput(x, F_FL, 0);
    lput(x, F_FC, -1);
    lput(x, F_FN, -1);
    lput(x, F_FP, -1);
    return x;
  }
  if (nstates >= capStates) {
    fprintf(stderr, "out of state space (%zu states)\n", nstates);
    exit(1);
  }
  sid x = (sid)nstates++;
  lput(x, F_FL, 0);
  lput(x, F_FC, -1);
  lput(x, F_FN, -1);
  lput(x, F_FP, -1);
  return x;
}
// ---- virtual tails: reading (shared automaton only) ---------------------------
static sid stepX(sid S, int c, int &back, rid &k);
static std::atomic<uint64_t> cStep{0}, cVstep{0}, cVfail{0}, cVfailStep{0}, cHid{0}, cHidLoop{0};
static thread_local uint64_t tStep = 0, tVstep = 0, tVfail = 0, tVfailStep = 0, tHid = 0, tHidLoop = 0;
static void flushCnt() { cStep += tStep; cVstep += tVstep; cVfail += tVfail; cVfailStep += tVfailStep; cHid += tHid; cHidLoop += tHidLoop; tStep = tVstep = tVfail = tVfailStep = tHid = tHidLoop = 0; }
// Failure state of the virtual state (j, q): the automaton state of the
// longest proper suffix of its word.  Computed from the anchor's failure
// link by re-reading the tail letters.  If on the way some rule's LHS turns
// out to end inside the tail, returns HIDDEN with that rule in k and the
// number of letters between the end of that LHS and the end of the word in
// `back`.
static sid vfail(rid j, int q, int &back, rid &k) {
  const Rule &x = rules[j];
  int td = (int)x.ll - 1 - (int)x.tlen;
  sid a = (sid)x.anchor;
  sid F = a ? (sid)(fgetAt(sbase, a, F_FL)) : 0;
  tVfail++;
  for (int i = td; i < td + q; i++) {
    tVfailStep++;
    if (i == 0) {
      F = 0;
      continue;
    }
    int b2 = 0;
    rid k2 = 0;
    sid nx = stepX(F, getL(x.off, i), b2, k2);
    if (nx == HIDDEN) {
      back = b2 + (td + q - i);
      k = k2;
      return HIDDEN;
    }
    if (nx < 0) {
      k = (rid)~nx;
      back = td + q - (i + 1);
      return HIDDEN;
    }
    F = nx;
  }
  return F;
}
// One step of the shared automaton from a real or virtual state.  Returns
// the next state (real or virtual), ~rule if an LHS ends with this letter,
// or HIDDEN (see vfail) if an LHS was found to end earlier.
static sid stepX(sid S, int c, int &back, rid &k) {
  tStep++;
  for (;;) {
    if (S < VB) {
      uint64_t raw = fgetAt(sbase, S, c);
      sid x = (sid)(raw & M37);
      if (raw & FTAIL) return VB | (x << 8) | 1;
      return (raw & FMATCH) ? ~x : x;
    }
    tVstep++;
    rid j = (rid)((S - VB) >> 8);
    int q = (int)(S & 255);
    const Rule &r = rules[j];
    int td = (int)r.ll - 1 - (int)r.tlen;
    if (getL(r.off, td + q) == c) return q == (int)r.tlen ? ~(sid)j : S + 1;
    sid F = vfail(j, q, back, k);
    if (F == HIDDEN) return HIDDEN;
    S = F;
  }
}
// Does the word of the (virtual) state S end with... no: contain an LHS that
// the walk has not reported yet?  Follows the failure chain down to a real
// state; every virtual state on it is re-read from its anchor.
static inline bool hiddenAt(sid S, int &back, rid &k) {
  if (S >= VB) tHid++;
  while (S >= VB) {
    tHidLoop++;
    S = vfail((rid)((S - VB) >> 8), (int)(S & 255), back, k);
    if (S == HIDDEN) return true;
  }
  return false;
}
// Is u reducible by the shared rules?  j = a rule that applies; atEnd = its
// LHS ends exactly at the end of u.
static bool lhsReducible(const W &u, rid &j, bool &atEnd) {
  sid q = 0;
  int back = 0;
  rid k = 0;
  for (size_t i = 0; i < u.size(); i++) {
    q = stepX(q, u[i], back, k);
    if (q == HIDDEN) {
      j = k;
      atEnd = false;
      return true;
    }
    if (q < 0) {
      j = (rid)~q;
      atEnd = i + 1 == u.size();
      return true;
    }
  }
  if (hiddenAt(q, back, k)) {
    j = k;
    atEnd = false;
    return true;
  }
  return false;
}

// ---- virtual tails: writing (merge thread, shared automaton) ------------------
static sid materializeOne(sid n, int c);
// The value of slot (f, c) as another state may inherit it: a tail entry
// there is made real first.
static sid realSlot(sid f, int c) {
  sid v = trg(f, c);
  return isTailV(v) ? materializeOne(f, c) : v;
}
// Slot (n, c) is TAIL(j): store the first state of that tail.  Returns the
// new value of the slot: the new state, or a match if the word of that
// state turns out to end with another LHS (rule j is then dead).
static sid materializeOne(sid n, int c) {
  rid j = tailRule(trg(n, c));
  int td = (int)rules[j].ll - 1 - (int)rules[j].tlen;
  sid f = n ? realSlot(lget(n, F_FL), c) : 0;
  if (f < 0) {
    trs(n, c, f, false);
    rules[j].tlen = 0;
    killRule(j);
    return f;
  }
  // Link the new state in before filling its row: making the inherited
  // values real can come back to this very slot (two tails at the root).
  sid xs = newState();
  trs(n, c, xs, true);
  int c2 = getL(rules[j].off, td + 1);
  rules[j].tlen = rules[j].tlen - 1;
  if (rules[j].tlen == 0) {
    trs(xs, c2, ~(sid)j, true);
  } else {
    trs(xs, c2, TBASE - (sid)j, true);
    rules[j].anchor = (uint64_t)xs;
  }
  // (if f is n itself, i.e. the root, its c-slot is the new state)
  for (int d = 0; d < 4; d++)
    if (d != c2) trs(xs, d, (f == n && d == c) ? xs : realSlot(f, d), false);
  flink(xs, f);
  return xs;
}
static void materializeAll() {
  for (size_t j = 0; j < rules.size(); j++)
    while (rules[j].alive && rules[j].tlen) {
      int td = (int)rules[j].ll - 1 - (int)rules[j].tlen;
      materializeOne((sid)rules[j].anchor, getL(rules[j].off, td));
    }
}
// May the rest of a new LHS below state n (next letter c) stay virtual?
// Only if no state would have to refer to the first tail state: every
// failure child of n must have its own rule or tail on c.
static bool cleanForTail(sid n, int c) {
  for (sid y = lget(n, F_FC); y >= 0; y = lget(y, F_FN)) {
    uint64_t raw = fget(y, c);
    if (!(raw & FOWN) || !(raw & (FMATCH | FTAIL))) return false;
  }
  return true;
}
// Insert the word u as the LHS of rule r.  Fails (returns false) if u is
// reducible by an existing rule; dupHit is then the rule whose LHS equals u,
// if there is one, else -1.
static thread_local rid dupHit = -1;
static uint64_t ntailStart = 0, nmaterial = 0;
static thread_local int failWhere = 0;
static thread_local rid failRule = 0;
static bool dfaInsert(const W &u, rid r) {
  dupHit = -1;
  sid n = 0;
  size_t len = u.size();
  const bool shared = ov == nullptr;
  vector<sid> pr;
  size_t i = 0;
  while (i + 1 < len) {
    int c = u[i];
    sid t = trg(n, c);
    if (isTailV(t)) {
      // the path runs into the tail of rule j: store one more state of it
      rid j = tailRule(t);
      if (rules[j].ll <= len) {
        bool pre = true;
        for (size_t m = i; m < rules[j].ll && pre; m++) pre = getL(rules[j].off, (uint32_t)m) == u[m];
        if (pre) { failWhere = 1; failRule = j; return false; } // LHS of j is a prefix of u
      }
      nmaterial++;
      materializeOne(n, c);
      continue;
    }
    if (t < 0) { failWhere = 2; failRule = ~t; return false; }
    if (own(n, c)) {
      n = t;
      i++;
      continue;
    }
    if (shared && useTails && len - 1 - i <= 255 && cleanForTail(n, c)) {
      trs(n, c, TBASE - (sid)r, true);
      rules[r].anchor = (uint64_t)n;
      rules[r].tlen = len - 1 - i;
      ntailStart++;
      return true;
    }
    sid f = n ? (shared ? realSlot(lget(n, F_FL), c) : trg(lget(n, F_FL), c)) : 0;
    if (f < 0) { failWhere = 3; failRule = ~f; return false; }
    t = trg(n, c);
    sid x = newState();
    for (int d = 0; d < 4; d++) trs(x, d, shared ? realSlot(f, d) : trg(f, d), false);
    flink(x, f);
    retarget(n, c, t, x);
    trs(n, c, x, true);
    pr = pruned;
    for (sid y : pr) {
      if (!own(y, c)) continue;
      sid z = trg(y, c);
      if (z >= 0) {
        funlink(z);
        flink(z, x);
      }
    }
    n = x;
    i++;
  }
  int c = u[len - 1];
  sid old = trg(n, c);
  if (isTailV(old)) {
    // u is a proper prefix of the LHS of that rule
    killRule(tailRule(old));
  } else if (old < 0) {
    if (own(n, c)) dupHit = (rid)~old;
    failWhere = 4; failRule = ~old;
    return false;
  } else if (own(n, c))
    killSubtree(old);
  signalRule(n, c, old, r);
  trs(n, c, ~(sid)r, true);
  return true;
}
// Build the automaton from scratch from the alive rules (by inserting them
// one by one; a rule found reducible on the way is killed and re-queued).
static void buildDFA() {
  size_t oldCount = nstates;
  nstates = 0;
  newState();
  for (int c = 0; c < 4; c++) trs(0, c, 0, false);
  W u;
  for (size_t r = 0; r < rules.size(); r++) {
    if (!rules[r].alive) continue;
    rules[r].tlen = 0;
    rules[r].anchor = 0;
    getLhs((rid)r, u);
    rid j = 0;
    bool atEnd = false;
    if (lhsReducible(u, j, atEnd) || !dfaInsert(u, (rid)r)) killRule((rid)r);
  }
  releaseTail(oldCount);
}

// ---- reduction (read-only on the global state) ------------------------------
struct Scratch {
  W in, st, u, v, path, a, b, t1, t2;
  Dp used;
  Dp vd; // rules used by checkRule to reduce the RHS it leaves in v
  vector<sid> ss;
  vector<int32_t> sl;
  Ov ov;
  uint64_t nreduce = 0, nsteps = 0, npairs = 0, nskip = 0;
};
// Reduce w to normal form with respect to the shared rules and, in a
// worker job, the worker's own rules; returns true if any rule was applied.
static bool reduce(W &w, Scratch &s) {
  s.nreduce++;
  if ((s.nreduce & 1023) == 0) flushCnt();
  s.in.assign(w.rbegin(), w.rend());
  s.st.clear();
  s.ss.clear();
  s.sl.clear();
  Ov *o = ov;
  // A local rule with a one-letter LHS lives in the root state and adds no
  // state, so the state count alone does not say whether local rules exist.
  const bool loc = o && (o->nloc > 1 || !o->lr.empty());
  const uint8_t *lb = loc ? o->loc.data() : nullptr;
  bool any = false;
  int back = 0;
  rid hk = 0;
  for (;;) {
    sid t;
    L c = 0;
    if (s.in.empty()) {
      // a word that ends inside a virtual tail may hide a reducible part
      if (s.ss.empty() || s.ss.back() < VB) break;
      if (!hiddenAt(s.ss.back(), back, hk)) break;
      t = HIDDEN;
    } else {
      c = s.in.back();
      s.in.pop_back();
      t = stepX(s.ss.empty() ? 0 : s.ss.back(), c, back, hk);
      if (t == HIDDEN) s.in.push_back(c);
    }
    if (t == HIDDEN) {
      // the LHS of rule hk ends `back` letters before the end of the stack
      for (int i = 0; i < back; i++) {
        s.in.push_back(s.st.back());
        s.st.pop_back();
        s.ss.pop_back();
        if (loc) s.sl.pop_back();
      }
      const Rule &x = rules[hk];
      if (prov) s.used.push_back(ruleSer[hk]);
      s.nsteps++;
      any = true;
      size_t pop = x.ll;
      s.st.resize(s.st.size() - pop);
      s.ss.resize(s.ss.size() - pop);
      if (loc) s.sl.resize(s.sl.size() - pop);
      for (uint32_t i = x.rl; i-- > 0;) s.in.push_back(getL(x.off, x.ll + i));
      continue;
    }
    sid tl = 0;
    if (loc && t >= 0) tl = trgAt(lb, s.sl.empty() ? 0 : s.sl.back(), c);
    if (t >= 0 && tl >= 0) {
      s.st.push_back(c);
      s.ss.push_back(t);
      if (loc) s.sl.push_back((int32_t)tl);
      continue;
    }
    s.nsteps++;
    any = true;
    size_t pop;
    if (t < 0) {
      const Rule &x = rules[~t];
      if (prov) s.used.push_back(ruleSer[~t]);
      pop = x.ll - 1;
      for (uint32_t i = x.rl; i-- > 0;) s.in.push_back(getL(x.off, x.ll + i));
    } else {
      const LRule &x = o->lr[~tl];
      if (prov) {
        if (provAux) s.used.push_back(x.aux);
        else s.used.insert(s.used.end(), x.d.begin(), x.d.end());
        if (s.used.size() > 100000) dnorm(s.used);
      }
      pop = x.l.size() - 1;
      for (size_t i = x.r.size(); i-- > 0;) s.in.push_back(x.r[i]);
    }
    s.st.resize(s.st.size() - pop);
    s.ss.resize(s.ss.size() - pop);
    if (loc) s.sl.resize(s.sl.size() - pop);
  }
  w = s.st;
  return any;
}
static inline bool greaterSL(const W &a, const W &b) {
  if (a.size() != b.size()) return a.size() > b.size();
  return a > b;
}

// ---- tries over processed rules (for finding overlap partners) --------------
struct Trie {
  vector<array<int32_t, 4>> c;
  vector<rid> rule;
  Trie() { clear(); }
  void clear() {
    c.assign(1, array<int32_t, 4>{0, 0, 0, 0});
    rule.assign(1, -1);
  }
  template <class It> void ins(It b, It e, rid r) {
    int n = 0;
    for (; b != e; ++b) {
      int x = c[n][*b];
      if (!x) {
        x = (int)c.size();
        c[n][*b] = x;
        c.push_back(array<int32_t, 4>{0, 0, 0, 0});
        rule.push_back(-1);
      }
      n = x;
    }
    rule[n] = r;
  }
};
static Trie Fp, Rv; // forward / reversed LHS of processed rules

// ---- candidate generation (read-only, one rule at a time) -------------------
enum { RULE, KILL, NEWRHS, EQ };
struct Cand {
  int type;
  rid k;
  W a, b;
  Dp d;
  vector<Pack> packs;
};
struct TodoE {
  W a, b;
  Dp d;
  vector<Pack> packs;
};
static bool useSkip = true, invClose = true;

// Start / finish a worker job.  Between the two, propose() adds equations
// to the worker's private overlay exactly as a sequential Knuth-Bendix
// would add them to the real system: reduce, orient, balance, insert (which
// kills the worker's own rules that became reducible; their equations are
// added again), and close under overlaps with the inverse rules.  What is
// left alive at the end is what the worker proposes.
static size_t ovLimit = 4000000;
static atomic<uint64_t> nbail(0);
static void beginLocal(Scratch &s) {
  Ov &o = s.ov;
  o.nloc = 0;
  o.lr.clear();
  o.killed.clear();
  o.bailed = false;
  if (provAux) {
    o.pack = std::make_shared<vector<AuxRec>>();
    o.inPacks.clear();
  }
  ov = &o;
  newState();
  for (int c = 0; c < 4; c++) trs(0, c, 0, false);
}
static void endLocal(rid k, Scratch &s, vector<Cand> &out, size_t out0 = 0) {
  for (auto &x : s.ov.lr)
    if (x.alive) out.push_back(Cand{RULE, k, x.l, x.r, x.d});
  if (provAux) {
    Ov &o = s.ov;
    // a rule proposed as it stands is the auxiliary lemma itself
    {
      size_t ci = out.size();
      for (size_t i = o.lr.size(); i-- > 0;)
        if (o.lr[i].alive) {
          ci--;
          out[ci].d.assign(1, o.lr[i].aux);
        }
    }
    for (auto &x : o.lr) o.pack->push_back(AuxRec{x.aux, x.l, x.r, x.d});
    vector<Pack> all(o.inPacks);
    if (!o.pack->empty()) all.push_back(o.pack);
    for (size_t i = out0; i < out.size(); i++)
      if ((out[i].type == RULE || out[i].type == EQ) && out[i].packs.empty()) out[i].packs = all;
    o.pack.reset();
    o.inPacks.clear();
  }
  ov = nullptr;
}
static void propose(W a, W b, rid k, Scratch &s, vector<Cand> &out, const Dp &d0 = Dp(),
                    const vector<Pack> *p0 = nullptr) {
  Ov &o = s.ov;
  if (provAux && p0)
    for (auto &p : *p0)
      if (find(o.inPacks.begin(), o.inPacks.end(), p) == o.inPacks.end()) o.inPacks.push_back(p);
  vector<TodoE> todo;
  todo.push_back(TodoE{a, b, d0});
  while (!todo.empty()) {
    if (o.bailed) {
      // the overlay has grown too big (a short rule is rewriting much of
      // the automaton): hand the remaining equations to the merge as they
      // are, so that the big change is made once, in the real automaton
      for (auto &e : todo) out.push_back(Cand{EQ, k, e.a, e.b, e.d});
      nbail++;
      return;
    }
    W l, r;
    Dp d;
    l.swap(todo.back().a);
    r.swap(todo.back().b);
    d.swap(todo.back().d);
    todo.pop_back();
    if (prov) s.used.clear();
    reduce(l, s);
    reduce(r, s);
    if (l == r) continue;
    if (greaterSL(r, l)) l.swap(r);
    while (l.size() > r.size() + 2) {
      r.push_back(l.back() ^ 1);
      l.pop_back();
      reduce(r, s);
    }
    if (prov) {
      d.insert(d.end(), s.used.begin(), s.used.end());
      dnorm(d);
    }
    rid id = (rid)o.lr.size();
    o.lr.push_back(LRule{l, r, true, d});
    if (provAux) {
      o.lr.back().aux = AUXBASE + auxCtr.fetch_add(1);
      d.assign(1, o.lr.back().aux); // what follows from this rule depends on it alone
    }
    if (!dfaInsert(l, id)) {
      fprintf(stderr, "internal error: local insertion of a reducible lhs\n");
      exit(1);
    }
    for (rid j : o.killed)
      todo.push_back(TodoE{o.lr[j].l, o.lr[j].r, provAux ? Dp(1, o.lr[j].aux) : o.lr[j].d});
    o.killed.clear();
    if (o.nloc > ovLimit) o.bailed = true;
    if (invClose && l.size() >= 2) {
      // l = l'x  =>  l' = r x^-1 ;   l = x l''  =>  l'' = x^-1 r
      W r2(1, (L)(l[0] ^ 1)), l2(l.begin() + 1, l.end());
      r2.insert(r2.end(), r.begin(), r.end());
      todo.push_back(TodoE{l2, r2, d});
      W r1(r), l1(l.begin(), l.end() - 1);
      r1.push_back(l.back() ^ 1);
      todo.push_back(TodoE{l1, r1, d});
    }
  }
}

// Is the LHS of k reducible by another rule, or its RHS reducible?
// Emits KILL (followed by proposals for its equation) or NEWRHS.
// Leaves lhs in s.u, rhs in s.v.
static bool checkRule(rid k, Scratch &s, vector<Cand> &out) {
  getLhs(k, s.u);
  getRhs(k, s.v);
  size_t n = s.u.size();
  if (prov) s.used.clear();
  s.vd.clear();
  if (n >= 2) {
    // The equation of a rule found reducible is rebuilt from the reduced
    // part: reducing the whole LHS could apply the rule itself (it is still
    // in the automaton) and make the equation look trivial.
    W a;
    s.t1.assign(s.u.begin(), s.u.end() - 1);
    bool bad = reduce(s.t1, s);
    if (bad) {
      a = s.t1;
      a.push_back(s.u.back());
    } else {
      s.t1.assign(s.u.begin() + 1, s.u.end());
      bad = reduce(s.t1, s);
      if (bad) {
        a.assign(1, s.u[0]);
        a.insert(a.end(), s.t1.begin(), s.t1.end());
      }
    }
    if (bad) {
      out.push_back(Cand{KILL, k, W(), W()});
      W b(s.v);
      reduce(a, s);
      reduce(b, s);
      Dp d;
      if (prov) {
        d = s.used;
        d.push_back(ruleSer[k]);
      }
      if (a != b) propose(a, b, k, s, out, d);
      return false;
    }
  }
  if (reduce(s.v, s)) {
    Dp d;
    if (prov) {
      d = s.used;
      dnorm(d);
      // the overlaps of k are formed with this reduced RHS, whether or not
      // the update itself is accepted by the merge
      s.vd = d;
    }
    out.push_back(Cand{NEWRHS, k, s.v, W(), d});
  }
  return true;
}

struct Gen {
  Scratch &s;
  vector<Cand> &out;
  rid k;
  int n, t;
  int hb = 0;
  rid hk = 0;
  void emit(rid j) {
    s.npairs++;
    if (prov) s.used.clear();
    reduce(s.a, s);
    reduce(s.b, s);
    if (s.a != s.b) {
      Dp d;
      if (prov) {
        d = s.used;
        d.push_back(ruleSer[k]);
        d.push_back(ruleSer[j]);
        d.insert(d.end(), s.vd.begin(), s.vd.end());
      }
      propose(s.a, s.b, k, s, out, d);
    }
  }
  // node = Fp node of suffix_t(u).path; q = automaton state after the
  // interior u[1..].path[0..d-1).  An overlap whose interior is reducible
  // is redundant: it follows from shorter overlaps.
  void dfsA(int node, int d, sid q) {
    rid j = Fp.rule[node];
    if (j >= 0 && d >= 1 && j <= k && rules[j].alive) {
      // lhs_j = suffix_t(u).path ; overlap word = u.path
      s.a = s.v;
      s.a.insert(s.a.end(), s.path.begin(), s.path.end());
      s.b.assign(s.u.begin(), s.u.begin() + (n - t));
      const Rule &x = rules[j];
      for (uint32_t i = 0; i < x.rl; i++) s.b.push_back(getL(x.off, x.ll + i));
      emit(j);
    }
    sid q2 = q;
    if (d >= 1) {
      q2 = stepX(q, s.path[d - 1], hb, hk);
      if (q2 < 0) {
        s.nskip++;
        if (useSkip) return;
        q2 = 0;
      }
    }
    for (int c = 0; c < 4; c++) {
      int x = Fp.c[node][c];
      if (x) {
        s.path.push_back(c);
        dfsA(x, d + 1, q2);
        s.path.pop_back();
      }
    }
  }
  bool interiorB() { // is reverse(path).u[0..n-1) irreducible?
    sid q = 0;
    for (size_t i = s.path.size(); i-- > 0;) {
      q = stepX(q, s.path[i], hb, hk);
      if (q < 0) return false;
    }
    for (int i = 0; i + 1 < n; i++) {
      q = stepX(q, s.u[i], hb, hk);
      if (q < 0) return false;
    }
    return true;
  }
  void dfsB(int node, int d) {
    rid j = Rv.rule[node];
    if (j >= 0 && d >= 1 && j < k && rules[j].alive) {
      // lhs_j = w.prefix_t(u), w = reverse(path); overlap word = w.u
      const Rule &x = rules[j];
      s.a.clear();
      for (uint32_t i = 0; i < x.rl; i++) s.a.push_back(getL(x.off, x.ll + i));
      s.a.insert(s.a.end(), s.u.begin() + t, s.u.end());
      s.b.assign(s.path.rbegin(), s.path.rend());
      s.b.insert(s.b.end(), s.v.begin(), s.v.end());
      emit(j);
    }
    if (d >= 1 && !interiorB()) {
      s.nskip++;
      if (useSkip) return;
    }
    for (int c = 0; c < 4; c++) {
      int x = Rv.c[node][c];
      if (x) {
        s.path.push_back(c);
        dfsB(x, d + 1);
        s.path.pop_back();
      }
    }
  }
  void run() {
    if (!rules[k].alive) return;
    beginLocal(s);
    run2();
    endLocal(k, s, out);
  }
  void run2() {
    if (!checkRule(k, s, out)) return;
    n = (int)s.u.size();
    sid q0 = 0;
    for (int i = 1; i < n; i++) {
      q0 = stepX(q0, s.u[i], hb, hk);
      if (q0 < 0) return;
    }
    for (t = 1; t < n; t++) {
      int node = 0;
      for (int i = n - t; i < n; i++) {
        node = Fp.c[node][s.u[i]];
        if (!node) break;
      }
      if (node) {
        s.path.clear();
        dfsA(node, 0, q0);
      }
      node = 0;
      for (int i = t - 1; i >= 0; i--) {
        node = Rv.c[node][s.u[i]];
        if (!node) break;
      }
      if (node) {
        s.path.clear();
        dfsB(node, 0);
      }
    }
  }
};

// ---- merge (sequential) ---------------------------------------------------------
static Scratch ms; // scratch of the merging thread
static vector<TodoE> pend;
static vector<TodoE> retryList; // proposals whose LHS was reducible

static void requeueKilled();
static void addRule(const W &l, const W &r, const Dp &d) {
  Rule x;
  x.off = pool.size();
  x.ll = (uint16_t)l.size();
  x.rl = (uint16_t)r.size();
  x.alive = 1;
  x.proc = 0;
  if (l.size() > 65535 || r.size() > 65535) {
    fprintf(stderr, "rule too long\n");
    exit(1);
  }
  pool.resize(pool.size() + (l.size() + r.size() + 3) / 4, 0);
  for (uint32_t i = 0; i < l.size(); i++) putL(x.off, i, l[i]);
  for (uint32_t i = 0; i < r.size(); i++) putL(x.off, x.ll + i, r[i]);
  rid id = (rid)rules.size();
  rules.push_back(x);
  if (prov) {
    ruleSer.push_back(nextSer++);
    provRule('R', ruleSer.back(), l, r, d);
  }
  nalive++;
  if (!dfaInsert(l, id)) {
    fprintf(stderr, "internal error: reducible lhs inserted: rule %lld lhs ", (long long)id);
    for (L ch : l) fputc("aAbB"[ch], stderr);
    fprintf(stderr, " [where %d rule %lld: ", failWhere, (long long)failRule);
    { W q; getLhs(failRule, q); for (L ch : q) fputc("aAbB"[ch], stderr); fprintf(stderr, " alive %d tlen %d]", (int)rules[failRule].alive, (int)rules[failRule].tlen); }
    fprintf(stderr, " rhs ");
    for (L ch : r) fputc("aAbB"[ch], stderr);
    fprintf(stderr, "\n");
    exit(1);
  }
  if (!killedNow.empty()) requeueKilled();
}
static string stateWord(sid target) {
  // debugging: find the word of a state by searching the trie
  vector<pair<sid, string>> st;
  st.push_back(make_pair((sid)0, string()));
  while (!st.empty()) {
    sid x = st.back().first;
    string w = st.back().second;
    st.pop_back();
    if (x == target) return w;
    for (int c = 0; c < 4; c++)
      if (own(x, c) && trg(x, c) >= 0) st.push_back(make_pair(trg(x, c), w + "aAbB"[c]));
  }
  return "?";
}
static void naiveCheck(const W &w, const char *what) {
  W l;
  for (size_t j = 0; j < rules.size(); j++) {
    if (!rules[j].alive) continue;
    getLhs((rid)j, l);
    auto it = search(w.begin(), w.end(), l.begin(), l.end());
    if (it == w.end()) continue;
    fprintf(stderr, "NAIVE %s: word ", what);
    for (L ch : w) fputc("aAbB"[ch], stderr);
    fprintf(stderr, " contains lhs of rule %zu ", j);
    for (L ch : l) fputc("aAbB"[ch], stderr);
    fprintf(stderr, " (tlen %d anchor %lld) at %ld\n", (int)rules[j].tlen, (long long)rules[j].anchor, (long)(it - w.begin()));
    sid q = 0;
    int back = 0;
    rid k = 0;
    for (size_t i = 0; i < w.size(); i++) {
      q = stepX(q, w[i], back, k);
      if (q >= VB) fprintf(stderr, "  %zu %c -> virt(rule %lld, q %d; tlen %d ll %d)\n", i, "aAbB"[w[i]], (long long)((q - VB) >> 8), (int)(q & 255), (int)rules[(q - VB) >> 8].tlen, (int)rules[(q - VB) >> 8].ll);
      else fprintf(stderr, "  %zu %c -> %lld (fl %lld)\n", i, "aAbB"[w[i]], (long long)q, q > 0 ? (long long)lget(q, F_FL) : 0LL);
      if (q < 0) break;
    }
    if (q >= VB) {
      rid jj = (rid)((q - VB) >> 8);
      const Rule &x = rules[jj];
      int td = (int)x.ll - 1 - (int)x.tlen;
      sid F = x.anchor ? (sid)lget((sid)x.anchor, F_FL) : 0;
      fprintf(stderr, "  rule %lld lhs ", (long long)jj);
      { W q2; getLhs(jj, q2); for (L ch : q2) fputc("aAbB"[ch], stderr); }
      fprintf(stderr, " anchor %lld td %d F0 %lld\n", (long long)x.anchor, td, (long long)F);
      for (int i = td; i < td + (int)(q & 255); i++) {
        sid nx = stepX(F, getL(x.off, i), back, k);
        if (F < VB) fprintf(stderr, "   F=%s fl=%s\n", stateWord(F).c_str(), stateWord(F ? lget(F, F_FL) : 0).c_str());
        else { W q3; getLhs((rid)((F - VB) >> 8), q3); fprintf(stderr, "   F virtual in rule "); for (L ch : q3) fputc("aAbB"[ch], stderr); fprintf(stderr, " tlen %d\n", (int)rules[(F - VB) >> 8].tlen); }
        fprintf(stderr, "   i %d letter %c: F %lld -> %lld%s [slots of F:", i, "aAbB"[getL(x.off, i)], (long long)F, (long long)(nx >= VB ? -777 : nx), nx >= VB ? " (virtual)" : "");
        if (F < VB) for (int d = 0; d < 4; d++) fprintf(stderr, " %lld%s", (long long)trg(F, d), own(F, d) ? "*" : "");
        fprintf(stderr, "]\n");
        if (nx < 0) break;
        F = nx;
      }
    }
    exit(1);
  }
}
static bool debugNaive = false;
static void addEq1(W a, W b, Dp d) {
  if (prov) ms.used.clear();
  reduce(a, ms);
  reduce(b, ms);
  if (debugNaive) naiveCheck(a, "after reduce"), naiveCheck(b, "after reduce");
  if (a == b) return;
  if (greaterSL(b, a)) a.swap(b);
  // balance: move trailing letters of the lhs to the rhs as inverses
  while (a.size() > b.size() + 2) {
    b.push_back(a.back() ^ 1);
    a.pop_back();
    reduce(b, ms);
  }
  if (prov) {
    d.insert(d.end(), ms.used.begin(), ms.used.end());
    dnorm(d);
  }
  addRule(a, b, d);
  if (invClose && a.size() >= 2) {
    // overlaps with the inverse rules, done at once (as kbprog does)
    Dp d2;
    if (prov) d2.push_back(nextSer - 1);
    W r1(b), l1(a.begin(), a.end() - 1);
    r1.push_back(a.back() ^ 1);
    pend.push_back(TodoE{r1, l1, d2});
    W r2(1, (L)(a[0] ^ 1)), l2(a.begin() + 1, a.end());
    r2.insert(r2.end(), b.begin(), b.end());
    pend.push_back(TodoE{r2, l2, d2});
  }
}
static void addEq(const W &a, const W &b) {
  addEq1(a, b, Dp());
  while (!pend.empty()) {
    TodoE e = pend.back();
    pend.pop_back();
    addEq1(e.a, e.b, e.d);
  }
}
static uint64_t nfast = 0, ndup = 0, nslow = 0, ndrop = 0, nrounds = 0;
static size_t lcap = 0;               // if > 0: drop rules with longer LHS
static bool truncated = false;
static void requeueKilled() {
  W l, r;
  for (rid j : killedNow) {
    getLhs(j, l);
    getRhs(j, r);
    Dp d;
    if (prov) d.push_back(ruleSer[j]);
    retryList.push_back(TodoE{l, r, d});
  }
  killedNow.clear();
}
static size_t nlate = 0;
// The LHS of proposal c is reducible: rule j matched, at the end if atEnd.
static void failCand(const Cand &c, rid j, bool atEnd) {
  if (atEnd && rules[j].alive && rules[j].ll == c.a.size()) {
    W r;
    getRhs(j, r);
    if (r == c.b) {
      ndup++;
      return;
    }
  }
  nslow++;
  retryList.push_back(TodoE{c.a, c.b, c.d, c.packs});
}
static size_t shortLen = 36, shortAfter = 1000000;
static const char *dumpFile = nullptr;
static void mergeCand(const Cand &c) {
  if (c.type == RULE) {
    if (lcap && c.a.size() > lcap) {
      ndrop++;
      truncated = true;
      return;
    }
    // read-only walk first: a reducible LHS must not leave states behind
    {
      double tw0 = now();
      rid j = 0;
      bool atEnd = false;
      bool red = lhsReducible(c.a, j, atEnd);
      tWalk += now() - tw0;
      if (red) {
        failCand(c, j, atEnd);
        return;
      }
    }
    double ti0 = now();
    struct TI {
      double t0;
      ~TI() { tIns += now() - t0; }
    } ti{ti0};
    size_t psz = pool.size();
    Rule x;
    x.off = psz;
    x.ll = (uint16_t)c.a.size();
    x.rl = (uint16_t)c.b.size();
    x.alive = 1;
    x.proc = 0;
    pool.resize(psz + (c.a.size() + c.b.size() + 3) / 4, 0);
    for (uint32_t i = 0; i < c.a.size(); i++) putL(x.off, i, c.a[i]);
    for (uint32_t i = 0; i < c.b.size(); i++) putL(x.off, x.ll + i, c.b[i]);
    rid id = (rid)rules.size();
    rules.push_back(x);
    if (prov) ruleSer.push_back(nextSer);
    bool ok = c.a.size() < 65536 && c.b.size() < 65536 && dfaInsert(c.a, id);
    if (!ok && !killedNow.empty()) requeueKilled();
    if (ok) {
      nalive++;
      nfast++;
      if (prov) provRule('R', nextSer++, c.a, c.b, c.d, &c.packs);
      if (c.a.size() + c.b.size() <= shortLen && rules.size() > shortAfter) {
        // a short consequence found late is worth knowing about
        printf("SHORT %zu rule#%zu ", c.a.size() + c.b.size(), rules.size() - 1);
        for (L ch : c.a) putchar("aAbB"[ch]);
        printf(" -> ");
        for (L ch : c.b) putchar("aAbB"[ch]);
        printf("\n");
        fflush(stdout);
      }
      if (!killedNow.empty()) requeueKilled();
      return;
    }
    rules.pop_back();
    if (prov) ruleSer.pop_back();
    pool.resize(psz);
    if (dupHit >= 0) {
      W r;
      getRhs(dupHit, r);
      if (r == c.b) {
        ndup++;
        return;
      }
    }
    nslow++;
    retryList.push_back(TodoE{c.a, c.b, c.d, c.packs});
  } else if (c.type == EQ) {
    retryList.push_back(TodoE{c.a, c.b, c.d, c.packs});
  } else if (c.type == KILL) {
    if (rules[c.k].alive) {
      rules[c.k].alive = 0;
      nalive--;
    }
  } else if (rules[c.k].alive && c.a.size() <= rules[c.k].rl) {
    Rule &x = rules[c.k];
    for (uint32_t i = 0; i < c.a.size(); i++) putL(x.off, x.ll + i, c.a[i]);
    x.rl = (uint16_t)c.a.size();
    if (prov) provRule('N', ruleSer[c.k], W(), c.a, c.d);
  }
}

// Merge a list of proposals in order.  The serial cost is memory latency,
// so the LHS walks of a group of proposals are first done interleaved, with
// prefetches: a proposal found reducible there is reducible for good (rules
// are only ever added), and the others have their paths in the cache when
// they are walked again and inserted.
static bool usePrefetch = true;
static uint64_t nprefail = 0;
static void mergeAll(vector<vector<Cand>> &outs, size_t *ncand) {
  const int G = 32;
  const Cand *grp[G];
  sid q[G];
  uint32_t pos[G];
  rid frule[G];
  bool fend[G];
  int act[G];
  size_t oi = 0, ci = 0;
  for (;;) {
    int g = 0;
    while (g < G && oi < outs.size()) {
      if (ci >= outs[oi].size()) {
        oi++;
        ci = 0;
        continue;
      }
      grp[g++] = &outs[oi][ci++];
    }
    if (!g) break;
    int na = 0;
    if (usePrefetch) {
      double t0 = now();
      for (int i = 0; i < g; i++) {
        q[i] = 0;
        pos[i] = 0;
        if (grp[i]->type == RULE && !(lcap && grp[i]->a.size() > lcap)) act[na++] = i;
      }
      while (na) {
        int nb = 0;
        for (int a = 0; a < na; a++) {
          int i = act[a];
          const W &u = grp[i]->a;
          int hb = 0;
          rid hk = 0;
          sid t = stepX(q[i], u[pos[i]], hb, hk);
          if (t < 0) {
            // failed: remember the rule
            q[i] = -1;
            frule[i] = t == HIDDEN ? hk : (rid)~t;
            fend[i] = t != HIDDEN && pos[i] + 1 == u.size();
            continue;
          }
          q[i] = t;
          if (++pos[i] < u.size()) {
            if (t < VB) {
              __builtin_prefetch(sbase + t * 40);
              __builtin_prefetch(sbase + t * 40 + 39);
            }
            act[nb++] = i;
          }
        }
        na = nb;
      }
      tWalk += now() - t0;
    }
    for (int i = 0; i < g; i++) {
      const Cand &c = *grp[i];
      if (ncand) {
        ncand[c.type]++;
        if (c.type == KILL) nlate++;
      }
      if (usePrefetch && c.type == RULE && q[i] < 0) {
        nprefail++;
        failCand(c, frule[i], fend[i]);
      } else
        mergeCand(c);
    }
  }
}

// ---- parallel driver ---------------------------------------------------------------
static int nthreads = 1;
static vector<Scratch> scr;
struct Pool {
  vector<thread> th;
  mutex m;
  condition_variable cv, cvd;
  function<void(int)> job;
  size_t gen = 0;
  int active = 0;
  bool stop = false;
  void start(int n) {
    for (int t = 0; t < n; t++)
      th.emplace_back([this, t]() {
        size_t seen = 0;
        for (;;) {
          {
            unique_lock<mutex> lk(m);
            cv.wait(lk, [&]() { return stop || gen != seen; });
            if (stop) return;
            seen = gen;
          }
          job(t);
          {
            lock_guard<mutex> lk(m);
            if (--active == 0) cvd.notify_all();
          }
        }
      });
  }
  void run(function<void(int)> f) {
    unique_lock<mutex> lk(m);
    job = f;
    active = (int)th.size();
    gen++;
    cv.notify_all();
    cvd.wait(lk, [&]() { return active == 0; });
  }
  void shutdown() {
    {
      lock_guard<mutex> lk(m);
      stop = true;
    }
    cv.notify_all();
    for (auto &x : th) x.join();
  }
};
static Pool threadPool;
// Run f(index, scratch) for index in [0,n) on the worker threads.
template <class F> static void parallelFor(size_t n, F f) {
  if (nthreads <= 1 || n < 2) {
    for (size_t i = 0; i < n; i++) f(i, scr[0]);
    return;
  }
  atomic<size_t> next(0);
  threadPool.run([&](int t) {
    for (;;) {
      size_t i = next.fetch_add(1);
      if (i >= n) break;
      f(i, scr[t]);
    }
  });
}

// Proposals that failed to insert are re-reduced against the current
// automaton by the workers and proposed again, until none are left.
static int retryChunk = 256, retryMin = 32;
static void retryRounds() {
  while (!retryList.empty()) {
    nrounds++;
    vector<TodoE> cur;
    cur.swap(retryList);
    retryItems += cur.size();
    // enough chunks to keep every thread busy, but not tiny ones
    size_t CH = min((size_t)retryChunk, max((size_t)retryMin, cur.size() / (2 * (size_t)nthreads) + 1));
    double tr0 = now();
    size_t nch = (cur.size() + CH - 1) / CH;
    vector<vector<Cand>> outs(nch);
    parallelFor(nch, [&](size_t ci, Scratch &s) {
      beginLocal(s);
      for (size_t i = ci * CH; i < cur.size() && i < (ci + 1) * CH; i++)
        propose(cur[i].a, cur[i].b, -1, s, outs[ci], cur[i].d, &cur[i].packs);
      endLocal(-1, s, outs[ci]);
    });
    double tr1 = now();
    mergeAll(outs, nullptr);
    tRetryPar += tr1 - tr0;
    tRetrySer += now() - tr1;
  }
}
static double memGB() {
  return (nstates * 40.0 + pool.size() + rules.size() * 16.0) / 1e9;
}

// ---- tidy --------------------------------------------------------------------------
static size_t qhead = 0; // rules [0,qhead) have been processed (or are dead)
static double tdCheck = 0, tdMerge = 0, tdCompact = 0, tdBuild = 0;
static size_t ncompact = 0;
static bool verify = false, histo = false, scanNow = false;
static void tidy(bool force) {
  // 1. find rules with reducible LHS / RHS (read-only), then apply
  size_t n0 = rules.size();
  const size_t CH = 4096;
  size_t nch = (n0 + CH - 1) / CH;
  vector<vector<Cand>> outs((verify || scanNow) ? nch : 0);
  double t1 = now();
  if (verify || scanNow) {
    // debugging only: a full scan must find no rule with a reducible LHS
    parallelFor(nch, [&](size_t ci, Scratch &s) {
      for (size_t k = ci * CH; k < n0 && k < (ci + 1) * CH; k++)
        if (rules[k].alive) {
          beginLocal(s);
          checkRule((rid)k, s, outs[ci]);
          endLocal((rid)k, s, outs[ci]);
        }
    });
    for (auto &o : outs)
      for (auto &c : o) {
        if (c.type == KILL) nlate++;
        mergeCand(c);
      }
    retryRounds();
  }
  outs.clear();
  double t2 = now();
  double t3 = now();
  tdCheck += t2 - t1;
  tdMerge += t3 - t2;
  ncompact++;
  // 2. compact rules and pool
  vector<Rule> nr;
  vector<uint8_t> np;
  vector<uint64_t> nser;
  nr.reserve(nalive);
  size_t nq = 0;
  for (size_t k = 0; k < rules.size(); k++) {
    if (k == qhead) nq = nr.size();
    if (!rules[k].alive) continue;
    Rule x = rules[k];
    size_t bytes = (x.ll + x.rl + 3) / 4;
    uint64_t o = np.size();
    np.insert(np.end(), pool.begin() + x.off, pool.begin() + x.off + bytes);
    x.off = o;
    nr.push_back(x);
    if (prov) nser.push_back(ruleSer[k]);
  }
  if (qhead >= rules.size()) nq = nr.size();
  rules.swap(nr);
  pool.swap(np);
  if (prov) ruleSer.swap(nser);
  qhead = nq;
  vector<Rule>().swap(nr);
  vector<uint8_t>().swap(np);
  // 3. rebuild the automaton and the partner tries
  double t4 = now();
  buildDFA();
  if (!killedNow.empty()) requeueKilled();
  tdCompact += t4 - t3;
  tdBuild += now() - t4;
  Fp.clear();
  Rv.clear();
  W u;
  for (size_t k = 0; k < qhead; k++)
    if (rules[k].proc) {
      getLhs((rid)k, u);
      Fp.ins(u.begin(), u.end(), (rid)k);
      Rv.ins(u.rbegin(), u.rend(), (rid)k);
    }
}

static W parse(const char *s) {
  W w;
  for (; *s; s++) {
    const char *p = strchr("aAbB", *s);
    if (!p) {
      fprintf(stderr, "bad letter %c\n", *s);
      exit(1);
    }
    w.push_back(p - "aAbB");
  }
  return w;
}

int main(int argc, char **argv) {
  size_t batch = 1, tidyInt = 1000000, maxrules = 0;
  double tidyFrac = 0.5, maxGB = 0;
  vector<pair<string, W>> goals;
  vector<char> goalDone;
  vector<W> rels;
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "-batch")) batch = atol(argv[++i]);
    else if (!strcmp(argv[i], "-threads")) nthreads = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-tidy")) tidyInt = atol(argv[++i]);
    else if (!strcmp(argv[i], "-tidyfrac")) tidyFrac = atof(argv[++i]);
    else if (!strcmp(argv[i], "-maxrules")) maxrules = atol(argv[++i]);
    else if (!strcmp(argv[i], "-noinv")) invClose = false;
    else if (!strcmp(argv[i], "-verify")) verify = true;
    else if (!strcmp(argv[i], "-debugnaive")) debugNaive = true;
    else if (!strcmp(argv[i], "-notails")) useTails = false;
    else if (!strcmp(argv[i], "-short")) shortLen = atol(argv[++i]);
    else if (!strcmp(argv[i], "-shortafter")) shortAfter = atol(argv[++i]);
    else if (!strcmp(argv[i], "-histo")) histo = true;
    else if (!strcmp(argv[i], "-dump")) dumpFile = argv[++i];
    else if (!strcmp(argv[i], "-cone")) {
      // file of needed serials (first column), from provtrim -out
      FILE *cf = fopen(argv[++i], "r");
      if (!cf) {
        fprintf(stderr, "cannot open cone file\n");
        exit(1);
      }
      static char cb[1 << 16];
      while (fgets(cb, sizeof cb, cf)) {
        uint64_t x = strtoull(cb, nullptr, 10);
        if (x >= coneSet.size()) coneSet.resize(x + 1, false);
        coneSet[x] = true;
      }
      fclose(cf);
    } else if (!strcmp(argv[i], "-chain")) {
      prov = provAux = true;
      chainF = fopen(argv[++i], "w");
      if (!chainF) {
        fprintf(stderr, "cannot open chain file\n");
        exit(1);
      }
      setvbuf(chainF, nullptr, _IOFBF, 1 << 24);
    }
    else if (!strcmp(argv[i], "-prov")) {
      prov = true;
      provF = fopen(argv[++i], "wb");
      if (!provF) {
        fprintf(stderr, "cannot open provenance file\n");
        exit(1);
      }
      setvbuf(provF, nullptr, _IOFBF, 1 << 26);
    }
    else if (!strcmp(argv[i], "-rchunk")) retryChunk = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-rmin")) retryMin = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-ovlimit")) ovLimit = atol(argv[++i]);
    else if (!strcmp(argv[i], "-noprefetch")) usePrefetch = false;
    else if (!strcmp(argv[i], "-maxgb")) maxGB = atof(argv[++i]);
    else if (!strcmp(argv[i], "-lcap")) lcap = atol(argv[++i]);
    else if (!strcmp(argv[i], "-goals")) {
      FILE *f = fopen(argv[++i], "r");
      char nm[256];
      static char wd[1 << 20];
      if (!f) {
        fprintf(stderr, "cannot open goals file\n");
        exit(1);
      }
      while (fscanf(f, "%255s %1048575s", nm, wd) == 2)
        goals.push_back(make_pair(string(nm), parse(wd)));
      fclose(f);
      goalDone.assign(goals.size(), 0);
    }
    else if (!strcmp(argv[i], "-noskip")) useSkip = false;
    else rels.push_back(parse(argv[i]));
  }
  if (nthreads < 1) nthreads = 1;
  if (batch < 1) batch = 1;
  allocStates(maxGB > 0 ? maxGB : 64);
  newState();
  for (int c = 0; c < 4; c++) trs(0, c, 0, false);
  scr.resize(nthreads);
  if (nthreads > 1) threadPool.start(nthreads);
  auto t0 = chrono::steady_clock::now();
  auto secs = [&]() {
    return chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  };
  for (L c = 0; c < 4; c++) addEq(W{c, (L)(c ^ 1)}, W{});
  for (auto &r : rels) addEq(r, W{});
  size_t nproc = 0, created = 0, ntidy = 0;
  (void)tidyInt;
  (void)tidyFrac;
  auto checkGoals = [&]() {
    for (size_t g = 0; g < goals.size(); g++)
      if (!goalDone[g]) {
        W w(goals[g].second);
        if (prov) ms.used.clear();
        reduce(w, ms);
        if (w.empty()) {
          goalDone[g] = 1;
          if (provAux) {
            dnorm(ms.used);
            fprintf(chainF, "G %s", goals[g].first.c_str());
            chainDeps(ms.used);
          } else if (prov) {
            dnorm(ms.used);
            fputc('G', provF);
            uint16_t nl = (uint16_t)goals[g].first.size();
            fwrite(&nl, 2, 1, provF);
            fwrite(goals[g].first.data(), 1, nl, provF);
            provDeps(ms.used);
          }
          printf("GOAL PROVED: %s reduces to the identity (rules=%zu alive=%zu "
                 "secs=%.1f)\n",
                 goals[g].first.c_str(), rules.size(), nalive, secs());
          fflush(stdout);
        }
      }
  };
  double lastp = 0, tgen = 0, tmerge = 0, ttidy = 0;
  size_t ncand[4] = {0, 0, 0, 0};
  bool confluent = false;
  vector<vector<Cand>> outs;
  vector<rid> bk;
  W u;
  bool wall = false;
  double lastGoal = 0;
  auto compact = [&](const char *why) {
    size_t n0 = rules.size(), s0 = nstates;
    created += rules.size();
    double tt = secs();
    tidy(true);
    ttidy += secs() - tt;
    created -= rules.size();
    ntidy++;
    printf("  compact (%s): %zu rules, %zu states -> %zu rules, %zu states, "
           "%.1f GB, took %.1f s, secs=%.1f\n",
           why, n0, s0, rules.size(), nstates, memGB(), secs() - tt, secs());
    fflush(stdout);
  };
  for (;;) {
    if (qhead >= rules.size()) {
      // every live rule has been processed, and insertions kill reducible
      // rules as they happen: the system is confluent (unless truncated)
      // (with virtual tails a rule made reducible inside its tail is only
      // found by a scan, so the last word belongs to a full scan)
      scanNow = useTails;
      compact("final");
      scanNow = false;
      retryRounds();
      if (qhead >= rules.size()) {
        confluent = true;
        break;
      }
      continue;
    }
    if (rules.size() > 1000000 && rules.size() >= 2 * nalive) {
      compact("half dead");
      retryRounds();
      checkGoals();
      continue;
    }
    if (maxrules && rules.size() > maxrules) break;
    {
      bool over = (maxGB > 0 && memGB() > maxGB) ||
                  false ||
                  (double)nstates > 0.97 * (double)capStates;
      if (over) {
        // out of room: compact; if that frees too little, stop cleanly
        compact("memory limit");
        retryRounds();
        checkGoals();
        bool still = (maxGB > 0 && memGB() > 0.8 * maxGB) ||
                     false ||
                     (double)nstates > 0.8 * (double)capStates;
        if (still) {
          printf("MEMORY WALL: %zu live rules fill the limit; stopping\n", nalive);
          wall = true;
          break;
        }
        continue;
      }
    }
    if (secs() > lastGoal + 60) {
      lastGoal = secs();
      checkGoals();
    }
    // form a batch
    bk.clear();
    while (bk.size() < batch && qhead < rules.size()) {
      rid k = (rid)qhead++;
      if (!rules[k].alive) continue;
      getLhs(k, u);
      Fp.ins(u.begin(), u.end(), k);
      Rv.ins(u.rbegin(), u.rend(), k);
      rules[k].proc = 1;
      bk.push_back(k);
    }
    outs.assign(bk.size(), vector<Cand>());
    double ta = secs();
    parallelFor(bk.size(), [&](size_t i, Scratch &s) {
      Gen g{s, outs[i], bk[i], 0, 0, 0, 0};
      g.run();
    });
    double tb = secs();
    mergeStartId = (rid)rules.size();
    mergeAll(outs, ncand);
    retryRounds();
    tgen += tb - ta;
    tmerge += secs() - tb;
    nproc += bk.size();
    if (secs() > lastp + (lastp < 600 ? 5 : 60)) {
      lastp = secs();
      uint64_t np = 0, nr = ms.nreduce;
      for (auto &s : scr) np += s.npairs, nr += s.nreduce;
      printf("  processed=%zu rules=%zu alive=%zu created=%zu pairs=%llu "
             "reduces=%llu states=%zu GB=%.1f gen=%.0f merge=%.0f (walk %.0f ins %.0f "
             "rpar %.0f rser %.0f rounds %llu) compact=%.0f secs=%.1f\n",
             nproc, rules.size(), nalive, created + rules.size(),
             (unsigned long long)np, (unsigned long long)nr, nstates, memGB(),
             tgen, tmerge, tWalk, tIns, tRetryPar, tRetrySer,
             (unsigned long long)nrounds, ttidy, lastp);
      fflush(stdout);
    }
  }
  uint64_t np = 0, nr = ms.nreduce, nk = 0;
  for (auto &s : scr) np += s.npairs, nr += s.nreduce, nk += s.nskip;
  printf("processed=%zu created=%zu pairs=%llu skipped=%llu reduces=%llu "
         "retarget=%llu tidies=%zu\n",
         nproc, created + rules.size(), (unsigned long long)np,
         (unsigned long long)nk, (unsigned long long)nr,
         (unsigned long long)nretarget, ntidy);
  printf("time: generate %.1f merge %.1f tidy %.1f; proposals=%zu kill=%zu "
         "newrhs=%zu; inserted fast=%llu dup=%llu slow=%llu; "
         "merge-thread reduces=%llu; compactions=%zu\n",
         tgen, tmerge, ttidy, ncand[0], ncand[1], ncand[2],
         (unsigned long long)nfast, (unsigned long long)ndup,
         (unsigned long long)nslow, (unsigned long long)ms.nreduce, ncompact);
  printf("compaction: copy %.1f build %.1f; rules killed by insertion=%llu, "
         "dead states=%llu, late kills (should be 0)=%zu%s\n",
         tdCompact, tdBuild, (unsigned long long)nkillEv,
         (unsigned long long)ndeadStates, nlate, wall ? "; stopped at memory wall" : "");
  printf("worker overlays that hit the size limit: %llu\n", (unsigned long long)nbail.load());
  printf("kills: %llu total, %llu of rules made in the same batch, %llu of processed rules\n",
         (unsigned long long)nkillEv, (unsigned long long)nkillSame, (unsigned long long)nkillProc);
  printf("merge detail: walk %.1f insert %.1f; retry rounds: parallel %.1f serial %.1f, "
         "items %llu\n", tWalk, tIns, tRetryPar, tRetrySer, (unsigned long long)retryItems);
  if (histo) {
    // How many distinct relators are there?  Rule l -> r is the relator
    // l r^-1; rules that are rotations or inverses of each other's relator
    // carry the same information.
    {
      auto least = [](const W &w) { // start of the least rotation (Booth/Duval style)
        size_t n = w.size(), i = 0, j = 1, k = 0;
        while (i < n && j < n && k < n) {
          L x = w[(i + k) % n], y = w[(j + k) % n];
          if (x == y) {
            k++;
            continue;
          }
          if (x > y) i += k + 1;
          else j += k + 1;
          if (i == j) j++;
          k = 0;
        }
        return min(i, j);
      };
      vector<uint64_t> hs;
      hs.reserve(nalive);
      W l, r, w, v, best;
      vector<size_t> orbit;
      for (size_t k = 0; k < rules.size(); k++) {
        if (!rules[k].alive) continue;
        getLhs((rid)k, l);
        getRhs((rid)k, r);
        w = l;
        for (size_t i = r.size(); i-- > 0;) w.push_back(r[i] ^ 1);
        // free reduction, then cyclic reduction
        v.clear();
        for (L c : w) {
          if (!v.empty() && v.back() == (c ^ 1)) v.pop_back();
          else v.push_back(c);
        }
        size_t lo = 0, hi = v.size();
        while (hi - lo >= 2 && v[lo] == (v[hi - 1] ^ 1)) lo++, hi--;
        w.assign(v.begin() + lo, v.begin() + hi);
        if (w.empty()) continue;
        size_t s1 = least(w);
        best.clear();
        for (size_t i = 0; i < w.size(); i++) best.push_back(w[(s1 + i) % w.size()]);
        v.clear();
        for (size_t i = w.size(); i-- > 0;) v.push_back(w[i] ^ 1);
        size_t s2 = least(v);
        W b2;
        for (size_t i = 0; i < v.size(); i++) b2.push_back(v[(s2 + i) % v.size()]);
        if (b2 < best) best.swap(b2);
        uint64_t h = 1469598103934665603ULL;
        for (L c : best) h = (h ^ (c + 1)) * 1099511628211ULL;
        h = (h ^ best.size()) * 1099511628211ULL;
        hs.push_back(h);
      }
      sort(hs.begin(), hs.end());
      size_t classes = 0;
      vector<size_t> oh(400, 0);
      for (size_t i = 0; i < hs.size();) {
        size_t j = i;
        while (j < hs.size() && hs[j] == hs[i]) j++;
        classes++;
        oh[min((size_t)399, j - i)]++;
        i = j;
      }
      printf("distinct relators (up to rotation and inversion): %zu for %zu rules "
             "(%.1f rules per relator)\n", classes, hs.size(), (double)hs.size() / classes);
      printf("rules per relator histogram:");
      for (size_t i = 0; i < 400; i++)
        if (oh[i]) printf(" %zu:%zu", i, oh[i]);
      printf("\n");
    }

    {
      size_t vt = 0;
      for (auto &x : rules)
        if (x.alive) vt += x.tlen;
      printf("virtual tail states: %zu (%.2f per rule); stored states: %zu (%.2f per rule)\n", vt,
             (double)vt / nalive, nstates, (double)nstates / nalive);
    }
    // How many states are "private tail" states: on the trie path of one
    // rule only, nothing has them as failure link, nothing inherits a
    // transition to them.  Those are the states a lazily expanded trie
    // (as in kb11) would not need.
    if (!useTails) {
      size_t nofc = 0, tail = 0, live = 0, ownslots[5] = {0, 0, 0, 0, 0};
      vector<size_t> tl(64, 0);
      for (size_t st = 0; st < nstates; st++) {
        if (lget((sid)st, F_FL) < 0) continue;
        live++;
        int no = 0;
        for (int c = 0; c < 4; c++) no += own((sid)st, c);
        ownslots[no]++;
        if (lget((sid)st, F_FC) < 0) nofc++;
      }
      W u;
      vector<sid> path;
      for (size_t k = 0; k < rules.size(); k++) {
        if (!rules[k].alive) continue;
        getLhs((rid)k, u);
        path.clear();
        sid q = 0;
        for (size_t i = 0; i + 1 < u.size(); i++) {
          q = trg(q, u[i]);
          path.push_back(q);
        }
        size_t t = 0;
        for (size_t i = path.size(); i-- > 0;) {
          sid x = path[i];
          int no = 0;
          for (int c = 0; c < 4; c++) no += own(x, c);
          if (no != 1 || lget(x, F_FC) >= 0) break;
          t++;
        }
        // the first tail state must not be inherited by a failure child of its parent
        if (t > 0) {
          size_t i = path.size() - t;
          sid par = i ? path[i - 1] : 0;
          bool inh = false;
          for (sid y = lget(par, F_FC); y >= 0; y = lget(y, F_FN))
            if (trg(y, u[i]) == path[i]) inh = true;
          if (inh) t--;
        }
        tail += t;
        tl[min(t, (size_t)63)]++;
      }
      printf("states: %zu live; own slots 0/1/2/3/4: %zu %zu %zu %zu %zu; without failure "
             "children: %zu\n", live, ownslots[0], ownslots[1], ownslots[2], ownslots[3],
             ownslots[4], nofc);
      printf("private tail states: %zu (%.1f%% of live states), %.2f per rule; states left: "
             "%.2f per rule\n", tail, 100.0 * tail / live, (double)tail / nalive,
             (double)(live - tail) / nalive);
      printf("tail length histogram:");
      for (size_t i = 0; i < 64; i++)
        if (tl[i]) printf(" %zu:%zu", i, tl[i]);
      printf("\n");
    }

    // relator length (lhs + rhs) of the live rules, and the shortest ones
    vector<size_t> h(400, 0);
    for (auto &x : rules)
      if (x.alive) h[min((size_t)399, (size_t)x.ll + x.rl)]++;
    printf("relator length histogram (length: rules):");
    for (size_t i = 0; i < 400; i++)
      if (h[i]) printf(" %zu:%zu", i, h[i]);
    printf("\n");
    // when were the short rules found?  (rule number = order of creation)
    for (size_t cap : {24, 30, 36, 42}) {
      size_t late[5] = {0, 0, 0, 0, 0};
      for (size_t k = 0; k < rules.size(); k++)
        if (rules[k].alive && (size_t)rules[k].ll + rules[k].rl <= cap)
          late[k < 100000 ? 0 : k < 1000000 ? 1 : k < 10000000 ? 2 : k < 100000000 ? 3 : 4]++;
      printf("relators of length <= %zu by rule number: <100k: %zu, <1M: %zu, <10M: %zu, "
             "<100M: %zu, later: %zu\n", cap, late[0], late[1], late[2], late[3], late[4]);
    }
    W l, r;
    size_t shown = 0;
    for (size_t len = 0; len < 400 && shown < 60; len++)
      for (size_t k = 0; k < rules.size() && shown < 60; k++)
        if (rules[k].alive && (size_t)rules[k].ll + rules[k].rl == len && len > 4) {
          getLhs((rid)k, l);
          getRhs((rid)k, r);
          printf("RULE %zu ", len);
          for (L c : l) putchar("aAbB"[c]);
          printf(" -> ");
          for (L c : r) putchar("aAbB"[c]);
          printf("\n");
          shown++;
        }
  }
  checkGoals();
  if (dumpFile) {
    FILE *df = fopen(dumpFile, "w");
    W l, r;
    for (size_t k = 0; k < rules.size(); k++) {
      if (!rules[k].alive) continue;
      getLhs((rid)k, l);
      getRhs((rid)k, r);
      for (L ch : l) fputc("aAbB"[ch], df);
      fputc(' ', df);
      for (L ch : r) fputc("aAbB"[ch], df);
      fputc('\n', df);
    }
    fclose(df);
  }
  printf("steps=%llu virtual=%llu vfail=%llu vfailsteps=%llu endchecks=%llu endloops=%llu\n", (unsigned long long)cStep.load(), (unsigned long long)cVstep.load(), (unsigned long long)cVfail.load(), (unsigned long long)cVfailStep.load(), (unsigned long long)cHid.load(), (unsigned long long)cHidLoop.load());
  printf("retry rounds=%llu dropped by lcap=%llu (lcap=%zu)\n",
         (unsigned long long)nrounds, (unsigned long long)ndrop, lcap);
  if (confluent && nstates > 100000000) {
    printf("queue empty with %zu rules; automaton too large to count\n", nalive);
  } else if (confluent) {
    materializeAll(); // the count below needs every state
    if (!killedNow.empty()) printf("WARNING: rules died while materialising tails\n");
    size_t ns = nstates;
    vector<double> cnt(ns, 0), nx(ns);
    cnt[0] = 1;
    double total = 0;
    bool inf = true;
    for (size_t len = 0; len <= ns + 1; len++) {
      double sum = 0;
      for (double x : cnt) sum += x;
      if (sum == 0) {
        inf = false;
        break;
      }
      total += sum;
      fill(nx.begin(), nx.end(), 0.0);
      for (size_t st = 0; st < ns; st++)
        if (cnt[st] != 0)
          for (int c = 0; c < 4; c++)
            if (trg(st, c) >= 0) nx[trg(st, c)] += cnt[st];
      cnt.swap(nx);
    }
    if (truncated) {
      // rules were dropped, so the system need not be confluent; but every
      // rule is a valid equation, so a finite count is an upper bound.
      if (inf)
        printf("queue empty under length cap: %zu rules, no conclusion\n", nalive);
      else
        printf("queue empty under length cap: %zu rules, UPPER BOUND %.0f on the order\n",
               nalive, total);
    } else if (inf)
      printf("confluent: %zu rules, group is infinite\n", nalive);
    else
      printf("confluent: %zu rules, order %.0f\n", nalive, total);
  } else
    printf("not confluent: %zu rules\n", nalive);
  printf("secs=%.1f\n", secs());
  fflush(stdout);
  if (provF) fclose(provF);
  if (chainF) fclose(chainF);
  if (nthreads > 1) threadPool.shutdown();
  return 0;
}
