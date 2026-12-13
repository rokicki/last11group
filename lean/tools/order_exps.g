# For the order proof (KBCheck/Order.lean): for every row k of the coset table
# and letter c, find e, f with  r_k c = z^e g^f r_k'  in the group of order
# 86184 (z = bABa, g = ABAbbb).  Writes order_exps.txt, lines "k c k' e f".
# Run in lean/tools:  gap -q order_exps.g < /dev/null
# Nothing here is trusted: the relations are proved by the certificate.
F:=FreeGroup("a","b");; a:=F.1;; b:=F.2;;
w:=function(s) local r,c; r:=One(F); for c in s do
 if c='a' then r:=r*a; elif c='A' then r:=r/a; elif c='b' then r:=r*b; elif c='B' then r:=r/b; fi; od; return r; end;;
G:=F/[a^3, a*b*a*b^-3*a^-1*b^-1, w("aBaBaBBAbbaBabABaBABAB")];;
hom:=FactorCosetAction(G,TrivialSubgroup(G));;
A:=Image(hom,G.1);; B:=Image(hom,G.2);; L:=[A,A^-1,B,B^-1];;
ev:=function(s) return MappedWord(w(s),[a,b],[A,B]); end;;
z:=B*A^-1*B^-1*A;; g:=A^-1*B^-1*A^-1*B^3;;
# table of z^e g^f
tab:=NewDictionary(z,true);;
for e in [0..170] do for f in [0..17] do AddDictionary(tab,z^e*g^f,[e,f]); od; od;
lines:=SplitString(StringFile("../../hard/proof/table.txt"),"\n");;
reps:=[];; nx:=[];;
for l in lines do t:=SplitString(l," "); if Length(t)=6 then Add(reps,t[2]); Add(nx,List(t{[3..6]},Int)); fi; od;
Print("rows ",Length(reps),"\n");
out:="";;
for i in [1..28] do for c in [1..4] do
  j:=nx[i][c]+1; s:=ev(reps[i])*L[c]*ev(reps[j])^-1; ef:=LookupDictionary(tab,s);
  if ef=fail then Print("FAIL ",i," ",c,"\n"); fi;
  Append(out,Concatenation(String(i-1)," ",String(c-1)," ",String(j-1)," ",String(ef[1])," ",String(ef[2]),"\n"));
od; od;
PrintTo("order_exps.txt",out);
Print("g z g^-1 = z^158: ",g*z*g^-1=z^158,"  g^18=1: ",g^18=A^0,"  z^171=1: ",z^171=A^0,"\n");
