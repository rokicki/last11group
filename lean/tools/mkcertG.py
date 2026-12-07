# Extend the kbx/chainer certificate for G by lemmas built by hand:
#   crossing lemmas  (g t = t g, G t = t G, Z t = t Z),
#   y = s  for every Schreier word y (s its expression in z, g),
#   and finally  y t y^-1 t^-1 = 1  for all 112 Schreier words.
import json, sys
inv=lambda w: w[::-1].translate(str.maketrans('aAbB','AaBb'))
E={'z':'baBA','Z':'abAB','g':'aBabbb','G':'BBBAbA'}
t='baBA'*171; T=inv(t)
lines=open('full4.cert').read().split('\n')
nrel=int(lines[0].split()[1]); head=lines[:1+nrel]; lem=[l for l in lines[1+nrel:] if l]
index={}
for k,l in enumerate(lem):
    p=l.split(' ',4); index[(p[1],p[2])]=nrel+k
table=[]   # (lhs, rhs) of all entries, for simulation
for r in head[1:]: table.append((r,''))
for l in lem:
    p=l.split(' ',4); table.append((p[1].replace('-','') if p[1]=='-' else p[1], '' if p[2]=='-' else p[2]))
class Ch:
    def __init__(s,w): s.w=list(w); s.lhs=w; s.st=[]
    def dele(s,pos):
        c=s.w[pos]; assert s.w[pos+1]==c.swapcase(), 'del'
        s.st.append(f"d:{'aAbB'.index(c)}:{pos}"); del s.w[pos:pos+2]
    def ins(s,pos,c):
        s.st.append(f"i:{'aAbB'.index(c)}:{pos}"); s.w[pos:pos]=[c,c.swapcase()]
    def insword(s,pos,X):      # insert X X^-1 at pos
        for k,c in enumerate(X): s.ins(pos+k,c)
    def reduce(s,lo,hi):       # free reduction of w[lo:hi]; returns new hi
        i=lo+1
        while i<hi:
            if i>lo and s.w[i-1]==s.w[i].swapcase():
                s.dele(i-1); hi-=2; i-=1
                if i<=lo: i=lo+1
            else: i+=1
        return hi
    def rw(s,idx,rev,pos):
        l,r=table[idx]
        if rev: l,r=r,l
        assert ''.join(s.w[pos:pos+len(l)])==l, ('rw',idx,rev,pos)
        s.st.append(f"{idx}:{int(rev)}:{pos}"); s.w[pos:pos+len(l)]=list(r)
    def done(s,rhs):
        assert ''.join(s.w)==rhs, 'end'
        table.append((s.lhs,rhs)); lem.append(f"L {s.lhs or '-'} {rhs or '-'} {len(s.st)} {' '.join(s.st)}".rstrip())
        return len(table)-1
g=E['g']; G=E['G']; Z=E['Z']
cg=index[(g+t+G+T,'-')]
c=Ch(g+t); c.insword(len(g+t),G+T); c.rw(cg,False,0); Lg=c.done(t+g)
c=Ch(G+t); c.insword(len(G+t),g); c.rw(Lg,True,len(G)); c.reduce(0,len(c.w)); LG=c.done(t+G)
c=Ch(Z+t); c.reduce(0,len(c.w)); c.insword(len(c.w),'baBA'); LZ=c.done(t+Z)
cross={'g':Lg,'G':LG,'Z':LZ}
rows=[l.split() for l in open('table.txt')]
rep=[('' if r[1]=='-' else r[1]) for r in rows]; nxt=[list(map(int,r[2:])) for r in rows]
sw=json.load(open('swords.json'))
nsteps=0
for i in range(28):
    for cl in range(4):
        y=rep[i]+'aAbB'[cl]+inv(rep[nxt[i][cl]])
        s=sw[f"{i}_{cl}"]; S=''.join(E[x] for x in s)
        # lemma A: y = S
        c=Ch(y); c.insword(len(y),inv(S)); hi=c.reduce(0,len(y)+len(S))
        if hi>0: c.rw(index[(''.join(c.w[:hi]),'-')],False,0)
        A=c.done(S)
        # lemma C: y t y^-1 t^-1 = 1
        c=Ch(y+t+inv(y)+T)
        if y!=S: c.rw(A,False,0)
        p=len(S)+len(t)
        c.insword(p,inv(S))
        if y!=S: c.rw(A,True,p+len(S))
        c.reduce(p+len(S),p+len(S)+2*len(y))
        assert ''.join(c.w)==S+t+inv(S)+T
        pos=len(S)
        for x in reversed(s):
            pos-=len(E[x])
            if x!='z': c.rw(cross[x],False,pos)
        c.reduce(0,len(c.w)); c.done('')
        nsteps+=len(c.st)
open('certG.cert','w').write('\n'.join(head+lem)+'\n')
print(len(lem),'lemmas in certG;',nsteps,'steps in the commutation lemmas')
