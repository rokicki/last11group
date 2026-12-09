# Checks a list of relators, each derived from two earlier ones.
#
# File format, one relator per line (capital letter = inverse):
#     WORD              a given relator
#     WORD i j U        claims WORD follows from relators number i and j
#                       (lines are numbered from 1; a minus sign means
#                       "use the inverse"; U is a word, or - for empty)
#
# The rule: if A = 1 and B = 1 then  A * U * B * U^-1 = 1.
# Cancelling x x^-1, and moving a letter from the front of a relator to
# the back, do not change whether a word equals 1.
import sys

def inverse(w):
    return w[::-1].swapcase()

def cancel(w):
    s = []
    for c in w:
        if s and s[-1] == c.swapcase():
            s.pop()                       # x x^-1 in the middle
        else:
            s.append(c)
    i, j = 0, len(s) - 1
    while i < j and s[i] == s[j].swapcase():
        i, j = i + 1, j - 1               # x ... x^-1 at the two ends
    return ''.join(s[i:j + 1])

rel = [None]
for line in open(sys.argv[1]):
    f = line.split()
    if len(f) == 1:
        rel.append(f[0])
        print('given', f[0])
        continue
    c, i, j, u = f[0], int(f[1]), int(f[2]), f[3].replace('-', '')
    assert 0 < abs(i) < len(rel) and 0 < abs(j) < len(rel), line
    a = rel[i] if i > 0 else inverse(rel[-i])
    b = rel[j] if j > 0 else inverse(rel[-j])
    x = cancel(a + u + b + inverse(u))
    assert len(x) == len(c) and c in x + x, 'WRONG: ' + line
    rel.append(c)
    print(a + ', ' + b + ' => ' + c)
print('all', len(rel) - 1, 'lines are valid; the last relator is', rel[-1])
