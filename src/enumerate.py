#!/usr/bin/env python3
"""Enumerate group presentations of total relator length n, up to the obvious
equivalences, and apply the cheap reductions.

A presentation is a set of relators over generators a,b,c,... (capital = inverse).
Two presentations are "obviously equal" if one is obtained from the other by
  * reordering relators,
  * rotating a relator or replacing it by its inverse,
  * renaming generators (any permutation, any generator swapped with its inverse).
Each class is represented by its least member (see canon()).

Dropped as not interesting (the group is infinite, or already has a presentation
of smaller total length):
  D1  a relator that is not cyclically reduced            (shorter presentation)
  D2  a repeated relator (up to rotation/inversion)       (shorter presentation)
  D3  a relator of length 1                               (shorter presentation)
  D4  a relator of length 2 in two different generators   (eliminate one: shorter)
  D5  a generator occurring exactly once in the whole
      presentation                                        (eliminate it: shorter)
  D6  fewer relators than generators                      (infinite)
  D7  the generators fall into two sets with no relator
      involving both (free product)                       (infinite, or a factor is
                                                           trivial: shorter)
D1-D4 are applied while generating; D5-D7 are applied afterwards and counted.

Output: one line per presentation, relators separated by spaces, e.g. "aaa abAbbbaB".
"""
import sys, itertools
from math import gcd

LET = "abcde"

def inv(w):                      # w is a tuple of nonzero ints, +g / -g
    return tuple(-x for x in reversed(w))

def necklace(w):                 # least rotation of w or its inverse
    best = None
    for v in (w, inv(w)):
        for i in range(len(v)):
            r = v[i:] + v[:i]
            if best is None or key(r) < key(best):
                best = r
    return best

def key(w):                      # order letters a < A < b < B < ...
    return tuple(2 * abs(x) - (x > 0) for x in w)

def cyc_reduced_words(k, n):
    """All cyclically reduced words of length n over k generators, as necklaces."""
    letters = [s * g for g in range(1, k + 1) for s in (1, -1)]
    out = set()
    def rec(w):
        if len(w) == n:
            if w[0] != -w[-1] or n == 1:
                out.add(necklace(tuple(w)))
            return
        for x in letters:
            if w and x == -w[-1]:
                continue
            w.append(x)
            rec(w)
            w.pop()
    # fix nothing: n <= 9 and k <= 5 keep this small enough
    rec([])
    return sorted(out, key=key)

def pkey(p):
    return (tuple(len(w) for w in p), tuple(key(w) for w in p))

def canon(p, k):
    """Least image of the presentation p under signed permutations of generators."""
    best = None
    for perm in itertools.permutations(range(1, k + 1)):
        for signs in itertools.product((1, -1), repeat=k):
            m = {}
            for g in range(1, k + 1):
                m[g] = signs[g - 1] * perm[g - 1]
                m[-g] = -m[g]
            q = sorted((necklace(tuple(m[x] for x in w)) for w in p),
                       key=lambda w: (len(w), key(w)))
            q = tuple(q)
            if best is None or pkey(q) < pkey(best):
                best = q
    return best

def show(p):
    return " ".join("".join(LET[abs(x) - 1] if x > 0 else LET[abs(x) - 1].upper() for x in w) for w in p)

def partitions(n, r, lo=2):
    """Non-decreasing r-tuples of integers >= lo with sum n."""
    if r == 1:
        if n >= lo:
            yield (n,)
        return
    for a in range(lo, n // r + 1):
        for rest in partitions(n - a, r - 1, a):
            yield (a,) + rest

def connected(p, k):
    par = list(range(k + 1))
    def f(x):
        while par[x] != x:
            x = par[x]
        return x
    for w in p:
        gs = sorted(set(abs(x) for x in w))
        for g in gs[1:]:
            par[f(g)] = f(gs[0])
    return len(set(f(g) for g in range(1, k + 1))) == 1

def enumerate_n(n, stats):
    res = set()
    for k in range(1, n // 2 + 1):          # every relator has length >= 2 (D3)
        words = {}
        for L in range(2, n - 2 * (k - 1) + 1):
            ws = cyc_reduced_words(k, L)
            if L == 2:                       # D4: only squares
                ws = [w for w in ws if abs(w[0]) == abs(w[1])]
            words[L] = ws
        for r in range(k, n // 2 + 1):       # D6: at least k relators
            for lens in partitions(n, r):
                if any(L not in words for L in lens):
                    continue
                # choose relators length by length, without repetition (D2)
                groups = [(L, len(list(g))) for L, g in itertools.groupby(lens)]
                choices = [itertools.combinations(words[L], m) for L, m in groups]
                for combo in itertools.product(*choices):
                    p = tuple(w for part in combo for w in part)
                    cnt = {}
                    for w in p:
                        for x in w:
                            cnt[abs(x)] = cnt.get(abs(x), 0) + 1
                    if len(cnt) != k:        # must use all k generators
                        continue
                    stats["raw"] += 1
                    if min(cnt.values()) == 1:
                        stats["D5"] += 1
                        continue
                    if not connected(p, k):
                        stats["D7"] += 1
                        continue
                    res.add((k, canon(p, k)))
    return sorted(res, key=lambda t: (t[0], pkey(t[1])))

if __name__ == "__main__":
    n = int(sys.argv[1])
    stats = {"raw": 0, "D5": 0, "D7": 0}
    ps = enumerate_n(n, stats)
    for k, p in ps:
        print(show(p))
    print(f"n={n}: {len(ps)} presentations (raw {stats['raw']}, dropped D5 {stats['D5']}, D7 {stats['D7']})", file=sys.stderr)
