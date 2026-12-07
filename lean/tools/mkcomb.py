# Find words u_k (repetition = coefficient) with  sum_k move(v, u_k) = e_0  over F_3,
# where v = e_0 + 2*nu  (so that phi(v) = t * t^2 = 1).
nxt=[list(map(int,l.split()[2:])) for l in open('table.txt')]
nu=[int(c) for c in open('nug.txt').read().strip()]
v=[(2*x)%3 for x in nu]; v[0]=(v[0]+1)%3
def act(u,c):
    w=[0]*28
    for i in range(28): w[nxt[i][c]]=(w[nxt[i][c]]+u[i])%3
    return w
# echelon basis with combinations: each row = (pivot, vec, combo dict word->coef)
basis=[]
def red(u,cmb):
    u=u[:]; cmb=dict(cmb)
    for p,b,bc in basis:
        if u[p]:
            f=u[p]
            u=[(x-f*y)%3 for x,y in zip(u,b)]
            for k,c in bc.items(): cmb[k]=(cmb.get(k,0)-f*c)%3
    return u,cmb
def add(u,word):
    u,cmb=red(u,{word:1})
    for p in range(28):
        if u[p]:
            inv=1 if u[p]==1 else 2
            basis.append((p,[(x*inv)%3 for x in u],{k:(c*inv)%3 for k,c in cmb.items()})); return True
    return False
q=[('',v)]; add(v,'')
while q and len(basis)<28:
    w,u=q.pop(0)
    for c in (0,2):
        u2=act(u,c); w2=w+'aAbB'[c]
        if add(u2,w2): q.append((w2,u2))
assert len(basis)==28
e0=[1]+[0]*27
r,cmb=red(e0,{})
assert not any(r)
words=[]
for k,c in cmb.items():
    c=(-c)%3
    words+= [k]*c
# verify
tot=[0]*28
for w in words:
    u=v
    for ch in w: u=act(u,'aAbB'.index(ch))
    tot=[(x+y)%3 for x,y in zip(tot,u)]
assert tot==e0
open('comb.txt','w').write('\n'.join(w or '-' for w in words)+'\n')
print(len(words),'words, longest',max(map(len,words)))
