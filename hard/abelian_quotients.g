# The quotients of order 171 and 333 of the section "Why 19 and 37" of the paper.
#
#   gap -q hard/abelian_quotients.g < /dev/null
#
# G4 = < a, b | a^3, a b a b^-3 a^-1 b^-1 >:  d = b^-3, u = b^3 a^-1.
# G7 = < a, b | a^3, a b a b^3  a^-1 b^-1 >:  d = b^3,  u = b^-3 a^-1.
# Add the relators saying that u, d^-1 u d, d^-2 u d^2 commute.  The paper shows
# that the order is then at most 9*19 (resp. 9*37).  It is exactly that:
F := FreeGroup("a", "b");; a := F.1;; b := F.2;;
for e in [-3, 3] do
  d := b^e;; u := b^-e*a^-1;;
  cs := [u, d^-1*u*d, d^-2*u*d^2];;
  G := F / [a^3, a*b*a*b^e*a^-1*b^-1, Comm(cs[1],cs[2]), Comm(cs[1],cs[3]), Comm(cs[2],cs[3])];;
  Print("exponent ", e, ": order ", Size(G), ", ", StructureDescription(G), "\n");
od;
# The same without coset enumeration: explicit maps of Z/p,
#   a : x -> m x + 1,   b : x -> k x.
Check := function(p, k, m, e) local pa, pb;
  pa := PermList(List([0..p-1], x -> ((m*x + 1) mod p) + 1));
  pb := PermList(List([0..p-1], x -> ((k*x) mod p) + 1));
  Print("p = ", p, ", a: x -> ", m, "x+1, b: x -> ", k, "x: relators hold: ",
        IsOne(pa^3) and IsOne(pa*pb*pa*pb^e*pa^-1*pb^-1),
        ", order of the group generated: ", Size(Group(pa, pb)),
        ", u moves 0 to ", (1^(pb^-e*pa^-1)) - 1, " and is a translation: ",
        ForAll([0..p-1], x -> ((x+1)^(pb^-e*pa^-1) - 1 - x) mod p = ((1^(pb^-e*pa^-1)) - 1) mod p), "\n");
end;;
Check(19, 9, 7, -3);
Check(37, 12, 10, 3);
QUIT;
