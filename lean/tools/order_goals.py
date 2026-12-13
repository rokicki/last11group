# For the order proof (KBCheck/Order.lean): write the words that the
# certificate order.cert must prove trivial, as lines "name word":
#   z^171,  g^18,  g z g^-1 z^-158,  and  r_k c r_k'^-1 g^-f z^-e  for all k, c
# (powers written with the shorter of w^e and (w^-1)^(n-e); words that are
# freely trivial are left out).  Reads order_exps.txt; writes order_goals.txt.
inv=lambda w: w[::-1].swapcase()
z='bABa'; g='ABAbbb'
rows=[l.split() for l in open('../../hard/proof/table.txt') if len(l.split())==6]
rep=[('' if r[1]=='-' else r[1]) for r in rows]
zs=lambda e: z*e if 2*e<=171 else inv(z)*(171-e)
gs=lambda f: g*f if 2*f<=18 else inv(g)*(18-f)
out=[('z171',z*171),('g18',g*18),('gz',g+z+inv(g)+inv(zs(158)))]
for l in open('order_exps.txt'):
    i,c,j,e,f=map(int,l.split())
    w=rep[i]+'aAbB'[c]+inv(rep[j])+inv(gs(f))+inv(zs(e))
    out.append((f's_{i}_{c}',w))
def fr(w):
    s=[]
    for ch in w:
        if s and s[-1]==ch.swapcase(): s.pop()
        else: s.append(ch)
    return ''.join(s)
triv=[n for n,w in out if fr(w)=='']
print(len(out),'goals;',len(triv),'freely trivial; max len',max(len(w) for n,w in out))
open('order_goals.txt','w').write(''.join(f'{n} {w}\n' for n,w in out if fr(w)!=''))
