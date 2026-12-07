# Schreier words y(i,c) = r_i c r_j^-1 of our transversal as words in z, g (from GAP's modified Todd-Coxeter)
import re, json
txt=open('mtc.out').read()
def grab(name):
    i=txt.index('\n'+name+' = ')+len(name)+4
    # read balanced brackets
    j=txt.index('[',i); d=0; k=j
    while True:
        if txt[k]=='[': d+=1
        elif txt[k]==']':
            d-=1
            if d==0: break
        k+=1
    s=txt[j:k+1].replace('\n','')
    s=re.sub(r',\s*,',',None,',s); s=re.sub(r'\[\s*,',' [None,',s); s=re.sub(r',\s*,',',None,',s)
    return eval(s)
ct=grab('ct'); aug=grab('aug'); sec=grab('secondary')
col={0:3,2:4,1:1,3:0}      # our letters a A b B -> GAP columns (offset 3: a=4, b=5, A=2, B=1; 0-based)
memo={}
def expand(k):   # generator number -> string over z Z g G
    if k<0: return expand(-k)[::-1].swapcase()
    if k==1: return 'z'
    if k==2: return 'g'
    if k not in memo: memo[k]=''.join(expand(x) for x in sec[k-1])
    return memo[k]
def frs(w):
    o=[]
    for ch in w:
        if o and o[-1]==ch.swapcase(): o.pop()
        else: o.append(ch)
    return ''.join(o)
rows=[l.split() for l in open('table.txt')]
rep=[('' if r[1]=='-' else r[1]) for r in rows]; nxt=[list(map(int,r[2:])) for r in rows]
def walk(w,cos=1):   # returns (subgroup word, end coset) with rho_cos * w = s * rho_end
    s=''
    for ch in w:
        c='aAbB'.index(ch)
        s+=''.join(expand(x) for x in aug[col[c]][cos-1]); cos=ct[col[c]][cos-1]
    return s,cos
sig={}; gc={}
for i in range(28): sig[i],gc[i]=walk(rep[i])
assert len(set(gc.values()))==28
res={}
for i in range(28):
    for c in range(4):
        j=nxt[i][c]
        s1,e=walk('aAbB'[c],gc[i]); assert e==gc[j]
        s=frs(sig[i]+s1+sig[j][::-1].swapcase())
        res[f"{i}_{c}"]=s
json.dump(res,open('swords.json','w'))
print('longest s:',max(len(s) for s in res.values()),' total',sum(len(s) for s in res.values()))
E={'z':'baBA','Z':'abAB','g':'aBabbb','G':'BBBAbA'}
inv=lambda w: w[::-1].translate(str.maketrans('aAbB','AaBb'))
goals={}
for k,s in res.items():
    i,c=map(int,k.split('_'))
    y=rep[i]+'aAbB'[c]+inv(rep[nxt[i][c]])
    q=frs(y+inv(''.join(E[x] for x in s)))
    if q: goals[k]=q
t='baBA'*171
with open('goals4.txt','w') as f:
    for k,q in goals.items(): f.write(f"q{k} {q}\n")
    f.write(f"cg {'aBabbb'+t+'BBBAbA'+inv(t)}\nz513 {'baBA'*513}\nctl abab\n")
print(len(goals),'nontrivial goals; longest',max(map(len,goals.values())))
