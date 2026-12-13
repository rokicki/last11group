# Computations behind the paragraph "The argument in brief" (Section 1.4 of the paper)
# for  G4 = < a, b | a^3, a b a b^-3 a^-1 b^-1 >.
#
#   gap -q hard/G4_standard.g < /dev/null
#
# Everything here is done in the presented group G4 itself (coset enumeration and
# Reidemeister-Schreier), except where G3 is named.
F := FreeGroup("a", "b");; a := F.1;; b := F.2;;
r1 := a^3;; r2 := a*b*a*b^-3*a^-1*b^-1;;
R22 := (a*b^-1)^2*a*b^-2*a^-1*b^2*a*b^-1*a*b*a^-1*b^-1*a*b^-1*a^-1*b^-1*a^-1*b^-1;;
Print("length of R22: ", Length(R22), "\n");
W := function(G, w) return MappedWord(w, [a, b], GeneratorsOfGroup(G)); end;;
z := b*a^-1*b^-1*a;;  g := a^-1*b^-1*a^-1*b^3;;

# 1. G3 = G4 / <<R22>> has order 86184, and z has order 171 in it.
G3 := F / [r1, r2, R22];;
iso := IsomorphismPermGroup(G3);;  P := Image(iso);;
Print("|G3| = ", Size(P), "\n");
zP := Image(iso, W(G3, z));;  gP := Image(iso, W(G3, g));;
Print("order of z in G3: ", Order(zP), "\n");

# 2. S = <z, g> has index 28 in G4 (coset enumeration in the infinite-looking group).
G4 := F / [r1, r2];;
S := Subgroup(G4, [W(G4, z), W(G4, g)]);;
Print("index of S in G4: ", Index(G4, S), "\n");

# 3. The image of S in G3 also has index 28.  Hence K = ker(G4 -> G3) lies in S.
Print("index of the image of S in G3: ", Index(P, Subgroup(P, [zP, gP])), "\n");

# 4. K is perfect.  K is the preimage in G4 of the trivial subgroup of G3;
#    AbelianInvariants computes a presentation of K by Reidemeister-Schreier
#    from the presentation of G4 (not of G3) and abelianises it.
hom := GroupHomomorphismByImagesNC(G4, P, GeneratorsOfGroup(G4), GeneratorsOfGroup(P));;
K := PreImage(hom, TrivialSubgroup(P));;
Print("index of K in G4: ", Index(G4, K), "\n");
Print("abelian invariants of K: ", AbelianInvariants(K), "\n");
QUIT;
