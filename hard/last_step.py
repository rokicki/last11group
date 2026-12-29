# The last step of the proof that G4 = < a, b | a^3, a b a b^-3 a^-1 b^-1 > is
# finite: part (iii) of the proof of t = 1, in the paper's section "Step 4".
#
#   python3 hard/last_step.py          (well under a second)
#
# THIS CHECKS ONE STEP ONLY.  It takes from the rest of the proof:
#   - that t has at most 28 conjugates t_0 = t, ..., t_27, that they commute
#     and have order dividing 3, and that they are permuted as in TABLE;
#   - that t is the product of the t_i^nu[i], for the vector nu below.
# The first is Steps 1 and 2, the second comes from the two long derivations.
# See hard/proof/README.md and lean/README.md for the checks of those.
#
# Given these, every vector (e_0 - nu).u, u a word, stands for the element 1.
# If some of them add up to e_0, which stands for t, then t = 1.
#
# All data is typed in below as it is printed in the paper (A = a^-1, B = b^-1),
# so that it can be compared by eye.

# i, the word r_i, and the rows i.a, i.A, i.b, i.B
TABLE = """
 0 -     2  1  3  4      14 ABA   6 12 12 18
 1 A     0  2  5  6      15 aBA   7 16 15 15
 2 a     1  0  6  7      16 aBa  15  7 25 26
 3 b     8  5  9  0      17 aBB  21 27  7 27
 4 B    11 10  0 12      18 bab  25 24 14  8
 5 Ab    3  8 13  1      19 bbA   9 20 22 23
 6 AB   12 14  1  2      20 bba  19  9 26 21
 7 aB   16 15  2 17      21 BAb  27 17 20 10
 8 ba    5  3 18 11      22 BAB  23 13 10 19
 9 bb   20 19 11  3      23 AbbA 13 22 19 25
10 BA    4 11 21 22      24 Abbb 18 25 27 13
11 Ba   10  4  8  9      25 aBab 24 18 23 16
12 BB   14  6  4 14      26 aBaB 26 26 16 20
13 Abb  22 23 24  5      27 aBBA 17 21 17 24
"""

NU = (2,2,2,0,1,1,0,0,1,0,0,0,1,0,1,2,0,0,2,2,0,2,2,0,1,2,0,0)

# the 31 words u_k; - is the empty word
WORDS = """
- - a a b b aa ab ab ba ba bb bb bba baa aaba bbb abaa
abab abab abbb baab baba bbaa bbaa babb babb bbba bbab bbbb aabab
"""

failed = 0
def check(what, ok):
    global failed
    print("ok    " if ok else "FAILED", what)
    failed += not ok

def word(s):
    return "" if s == "-" else s

rep, move = {}, {}
fields = TABLE.split()
for k in range(0, len(fields), 6):
    i = int(fields[k])
    rep[i] = word(fields[k + 1])
    for x, j in zip("aAbB", fields[k + 2:k + 6]):
        move[i, x] = int(j)

def go(i, w):                       # the number i.w
    for x in w:
        i = move[i, x]
    return i

N = range(28)
check("the table has 28 rows", sorted(rep) == list(N))
check("a and A, b and B act as inverse permutations",
      all(go(i, w) == i for i in N for w in ("aA", "Aa", "bB", "Bb")))
check("the word r_i leads from 0 to i", all(go(0, rep[i]) == i for i in N))
check("(T2): 0 is fixed by r_k^-1 z^171 r_k for every k, z = bABa",
      all(go(k, "bABa" * 171) == k for k in N))

words = [word(s) for s in WORDS.split()]
check("there are 31 words", len(words) == 31)

v = [((i == 0) - NU[i]) % 3 for i in N]          # v = e_0 - nu
total = [0] * 28
for u in words:
    for i in N:
        total[go(i, u)] += v[i]                  # e_i . u = e_(i.u)
total = [n % 3 for n in total]
print("sum of v.u_k mod 3 =", *total)
check("the sum is e_0", total == [1] + [0] * 27)

print("FAILED" if failed else
      "All correct.  With Steps 1-3 of the paper, this gives t = 1.")
raise SystemExit(failed > 0)
