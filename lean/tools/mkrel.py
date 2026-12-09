# Convert a kbcheck certificate (lemmas l = r with rewrite chains) into the
# two-parent relator list read by check.py.   pypy3 mkrel.py in.cert out.txt
import sys
def inv(w): return w[::-1].swapcase()
def fr(w):
    s = []
    for c in w:
        if s and s[-1] == c.swapcase(): s.pop()
        else: s.append(c)
    return ''.join(s)
def cyc(g):          # g freely reduced; returns P, h with g = h P h^-1
    i, j = 0, len(g) - 1
    while i < j and g[i] == g[j].swapcase(): i += 1; j -= 1
    return g[i:j + 1], g[:i]
LET = 'aAbB'
src = open(sys.argv[1]); out = open(sys.argv[2], 'w')
nrel = int(src.readline().split()[1])
L = []; R = []; REF = []; KK = []
nline = 0
for _ in range(nrel):
    w = src.readline().strip(); out.write(w + '\n'); nline += 1
    P, h = cyc(fr(w)); assert P == w
    L.append(w); R.append(''); REF.append(nline); KK.append('')
for line in src:
    f = line.split()
    if not f: continue
    l = f[1]; r = '' if f[2] == '-' else f[2]
    w = l; ref = 0; h = ''
    for st in f[4:]:
        x, y, z = st.split(':'); y = int(y); z = int(z)
        if x == 'i':
            w = w[:z] + LET[y] + LET[y ^ 1] + w[z:]
        elif x == 'd':
            assert w[z:z + 2] == LET[y] + LET[y ^ 1]; w = w[:z] + w[z + 2:]
        else:
            n = int(x)
            ml, mr = (L[n], R[n]) if y == 0 else (R[n], L[n])
            assert w[z:z + len(ml)] == ml, line[:80]
            pre = w[:z]; w = pre + mr + w[z + len(ml):]
            if REF[n] == 0: continue
            sb = REF[n] if y == 0 else -REF[n]
            if ref == 0:
                ref = sb; h = fr(pre + KK[n])
            else:
                u = fr(inv(h) + pre + KK[n])
                P, hh = cyc(fr(l + inv(w)))
                if P == '':
                    ref = 0; h = ''
                else:
                    out.write('%s %d %d %s\n' % (P, ref, sb, u or '-')); nline += 1
                    ref = nline; h = hh
    assert w == r, line[:80]
    L.append(l); R.append(r); REF.append(ref); KK.append(h)
out.close()
print('lines', nline, 'last lemma', l, '=', r or '(empty)', 'is line', ref, 'conjugated by', h or '(empty)')
