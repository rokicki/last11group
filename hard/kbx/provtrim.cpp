// provtrim log [-goal name]... [-out file] [-all]
// Reads a kbx provenance log, walks backwards from the goals (all goals if
// none named) and reports the rules the goals depend on.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <string>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <vector>
using namespace std;
static const uint8_t *m;
static size_t msz;
static inline uint64_t rd(size_t p, int n) {
  uint64_t v = 0;
  memcpy(&v, m + p, n);
  return v;
}
struct Rec { // parsed header of an R/N record
  uint64_t ser;
  uint32_t ll, rl, nd;
  size_t words, deps, next;
};
static Rec parse(size_t p) {
  Rec r;
  r.ser = rd(p + 1, 8);
  r.ll = (uint32_t)rd(p + 9, 2);
  r.rl = (uint32_t)rd(p + 11, 2);
  r.words = p + 13;
  size_t wb = (r.ll + r.rl + 3) / 4;
  r.nd = (uint32_t)rd(r.words + wb, 4);
  r.deps = r.words + wb + 4;
  r.next = r.deps + 5 * (size_t)r.nd;
  return r;
}
static string word(size_t wp, uint32_t from, uint32_t len) {
  string s;
  for (uint32_t i = from; i < from + len; i++) s += "aAbB"[(m[wp + i / 4] >> (2 * (i & 3))) & 3];
  return s;
}
int main(int argc, char **argv) {
  vector<string> want;
  const char *outf = nullptr, *fullf = nullptr;
  for (int i = 2; i < argc; i++) {
    if (!strcmp(argv[i], "-goal")) want.push_back(argv[++i]);
    else if (!strcmp(argv[i], "-out")) outf = argv[++i];
    else if (!strcmp(argv[i], "-full")) fullf = argv[++i];
  }
  int fd = open(argv[1], O_RDONLY);
  struct stat st;
  fstat(fd, &st);
  msz = st.st_size;
  m = (const uint8_t *)mmap(nullptr, msz, PROT_READ, MAP_PRIVATE, fd, 0);
  vector<uint64_t> off;                 // serial -> offset of its R record
  vector<pair<uint64_t, uint64_t>> amend; // (serial, offset of N record)
  vector<uint64_t> roots;
  uint64_t nR = 0, nN = 0, nG = 0, totDeps = 0;
  size_t p = 0;
  while (p < msz) {
    char t = (char)m[p];
    if (t == 'R' || t == 'N') {
      Rec r = parse(p);
      if (t == 'R') {
        if (r.ser >= off.size()) off.resize(r.ser + 1, UINT64_MAX);
        off[r.ser] = p;
        nR++;
      } else {
        amend.push_back(make_pair(r.ser, (uint64_t)p));
        nN++;
      }
      totDeps += r.nd;
      p = r.next;
    } else if (t == 'G') {
      uint32_t nl = (uint32_t)rd(p + 1, 2);
      string name((const char *)m + p + 3, nl);
      uint32_t nd = (uint32_t)rd(p + 3 + nl, 4);
      size_t dp = p + 3 + nl + 4;
      bool use = want.empty();
      for (auto &w : want)
        if (w == name) use = true;
      if (use) {
        for (uint32_t i = 0; i < nd; i++) roots.push_back(rd(dp + 5 * (size_t)i, 5));
        printf("goal %s: %u rules used directly\n", name.c_str(), nd);
      }
      nG++;
      p = dp + 5 * (size_t)nd;
    } else {
      fprintf(stderr, "bad record type %d at %zu\n", t, p);
      return 1;
    }
  }
  printf("log: %llu rules, %llu rhs updates, %llu goals, %.1f deps per record, %.1f bytes per rule\n",
         (unsigned long long)nR, (unsigned long long)nN, (unsigned long long)nG,
         (double)totDeps / (double)(nR + nN), (double)msz / (double)nR);
  sort(amend.begin(), amend.end());
  vector<uint8_t> need(off.size(), 0);
  vector<uint64_t> stk;
  for (uint64_t r : roots)
    if (!need[r]) need[r] = 1, stk.push_back(r);
  uint64_t cone = 0, axioms = 0;
  auto visit = [&](size_t q) {
    Rec r = parse(q);
    for (uint32_t i = 0; i < r.nd; i++) {
      uint64_t d = rd(r.deps + 5 * (size_t)i, 5);
      if (d >= need.size() || off[d] == UINT64_MAX) {
        fprintf(stderr, "dangling dependency %llu\n", (unsigned long long)d);
        exit(1);
      }
      if (!need[d]) need[d] = 1, stk.push_back(d);
    }
    return r.nd;
  };
  while (!stk.empty()) {
    uint64_t s = stk.back();
    stk.pop_back();
    cone++;
    uint32_t nd = visit(off[s]);
    if (nd == 0) axioms++;
    auto it = lower_bound(amend.begin(), amend.end(), make_pair(s, (uint64_t)0));
    for (; it != amend.end() && it->first == s; ++it) visit(it->second);
  }
  printf("cone: %llu rules (%.3f%% of all), of which %llu axioms\n", (unsigned long long)cone,
         100.0 * (double)cone / (double)nR, (unsigned long long)axioms);
  // where in the run do the cone rules lie, and how long are they?
  const int NB = 20;
  vector<uint64_t> hb(NB, 0), hl(2000, 0);
  uint64_t maxser = 0, maxlen = 0;
  FILE *of = outf ? fopen(outf, "w") : nullptr;
  for (uint64_t s = 0; s < need.size(); s++)
    if (need[s]) {
      Rec r = parse(off[s]);
      hb[min((uint64_t)NB - 1, s * NB / need.size())]++;
      hl[min((uint32_t)1999, r.ll + r.rl)]++;
      maxser = s;
      maxlen = max(maxlen, (uint64_t)r.ll + r.rl);
      if (of) fprintf(of, "%llu %s %s\n", (unsigned long long)s, word(r.words, 0, r.ll).c_str(),
                      word(r.words, r.ll, r.rl).c_str());
    }
  if (of) fclose(of);
  // -full file: every needed record in log order, with its dependencies:
  //   R serial lhs rhs deps...      N serial newrhs deps...
  if (fullf) {
    FILE *ff = fopen(fullf, "w");
    size_t q = 0;
    while (q < msz) {
      char t = (char)m[q];
      if (t == 'G') {
        uint32_t nl = (uint32_t)rd(q + 1, 2);
        uint32_t nd = (uint32_t)rd(q + 3 + nl, 4);
        string name((const char *)m + q + 3, nl);
        bool use = want.empty();
        for (auto &w : want)
          if (w == name) use = true;
        if (use) {
          fprintf(ff, "G %s", name.c_str());
          for (uint32_t i = 0; i < nd; i++)
            fprintf(ff, " %llu", (unsigned long long)rd(q + 3 + nl + 4 + 5 * (size_t)i, 5));
          fprintf(ff, "\n");
        }
        q = q + 3 + nl + 4 + 5 * (size_t)nd;
        continue;
      }
      Rec r = parse(q);
      if (need[r.ser]) {
        if (t == 'R')
          fprintf(ff, "R %llu %s %s", (unsigned long long)r.ser, word(r.words, 0, r.ll).c_str(),
                  r.rl ? word(r.words, r.ll, r.rl).c_str() : "-");
        else
          fprintf(ff, "N %llu %s", (unsigned long long)r.ser, r.rl ? word(r.words, r.ll, r.rl).c_str() : "-");
        for (uint32_t i = 0; i < r.nd; i++) fprintf(ff, " %llu", (unsigned long long)rd(r.deps + 5 * (size_t)i, 5));
        fprintf(ff, "\n");
      }
      q = r.next;
    }
    fclose(ff);
  }
  printf("cone rules by position in the run (20 equal slices of the serial range):");
  for (int i = 0; i < NB; i++) printf(" %llu", (unsigned long long)hb[i]);
  printf("\nlast cone serial %llu; longest cone relator %llu letters\n", (unsigned long long)maxser,
         (unsigned long long)maxlen);
  printf("cone relator lengths (length:count):");
  for (size_t i = 0; i < hl.size(); i++)
    if (hl[i]) printf(" %zu:%llu", i, (unsigned long long)hl[i]);
  printf("\n");
  return 0;
}
