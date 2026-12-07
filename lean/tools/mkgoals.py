# transversal for the 28 cosets of S=<z,g>, Schreier words, and the goals
#   [y, t] = 1  for every y = r_i c r_j^-1,   and  z^513 = 1
tab=[[2,3,1,6,11,9,15,16,4,20,12,5,7,24,13,17,8,28,25,21,10,18,14,23,26,19,27,22],
     [3,1,2,9,12,4,13,17,6,21,5,11,15,23,7,8,16,22,26,10,20,28,24,14,19,25,27,18],
     [4,6,7,10,1,14,2,3,19,12,22,9,5,25,13,16,26,8,15,23,27,21,11,20,28,24,17,18],
     [5,7,8,1,13,2,3,18,12,4,23,10,15,6,19,16,27,28,9,24,22,11,20,26,14,17,21,25]]
nxt=[[tab[c][i]-1 for c in range(4)] for i in range(28)]   # letters a A b B
L='aAbB'
inv=lambda w: w[::-1].translate(str.maketrans('aAbB','AaBb'))
def fr(w):
    o=[]
    for ch in w:
        if o and o[-1]==ch.swapcase(): o.pop()
        else: o.append(ch)
    return ''.join(o)
rep={0:''}; q=[0]
for i in q:
    for c in range(4):
        j=nxt[i][c]
        if j not in rep: rep[j]=rep[i]+L[c]; q.append(j)
t='baBA'*171
goals={}
with open('table.txt','w') as f:
    for i in range(28):
        f.write(f"{i} {rep[i] or '-'} {' '.join(str(x) for x in nxt[i])}\n")
ys=set()
for i in range(28):
    for c in range(4):
        y=fr(rep[i]+L[c]+inv(rep[nxt[i][c]]))
        if y and y not in ys and inv(y) not in ys: ys.add(y)
ys=sorted(ys,key=lambda s:(len(s),s))
with open('goals.txt','w') as f:
    for k,y in enumerate(ys): f.write(f"c{k} {fr(y+t+inv(y)+inv(t))}\n")
    f.write(f"z513 {'baBA'*513}\n"); f.write("ctl abab\n")
open('ys.txt','w').write('\n'.join(ys)+'\n')
print(len(ys),ys)
