# One-off: move the proof data from the old letters (a = paper's a^-1,
# relator abAbbbaB) to the paper's letters (relators aaa, abaBBBAB).
#   pypy3 convert.py rel  in.txt  out.txt     relator list
#   pypy3 convert.py cert in.cert out.cert    Lean chain certificate (relators become AAA, AbabbbAB)
#   pypy3 convert.py table in out
import sys
SW = str.maketrans('aA', 'Aa')
def fr(w):
    s = []
    for c in w:
        if s and s[-1] == c.swapcase(): s.pop()
        else: s.append(c)
    return ''.join(s)
mode, fin, fout = sys.argv[1:4]
out = open(fout, 'w')
if mode == 'rel':
    n = 0
    for line in open(fin):
        f = line.split(); n += 1
        w = f[0].translate(SW)
        if len(f) == 1:
            if n == 1: assert w == 'AAA'; w = 'aaa'
            if n == 2: assert w == 'AbabbbAB'; w = 'abaBBBAB'
            out.write(w + '\n'); continue
        i, j = int(f[1]), int(f[2]); u = f[3].replace('-', '').translate(SW)
        if abs(i) == 2: u = 'a' + u
        if abs(j) == 2: u = u + 'A'
        if abs(i) <= 2: i = -i
        if abs(j) <= 2: j = -j
        out.write('%s %d %d %s\n' % (w, i, j, fr(u) or '-'))
elif mode == 'cert':
    for line in open(fin):
        f = line.split()
        if not f: continue
        if f[0] == 'rels': out.write(line); continue
        if f[0] != 'L': out.write(f[0].translate(SW) + '\n'); continue
        st = []
        for s in f[4:]:
            x, y, z = s.split(':')
            if x in 'id' and y in '01': y = '10'[int(y)]
            st.append(x + ':' + y + ':' + z)
        out.write(' '.join(['L', f[1].translate(SW), f[2].translate(SW), f[3]] + st) + '\n')
elif mode == 'table':
    for line in open(fin):
        f = line.split()
        if f: out.write(' '.join([f[0], f[1].translate(SW), f[3], f[2], f[4], f[5]]) + '\n')
