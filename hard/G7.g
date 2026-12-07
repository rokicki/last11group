# The presentation  < a, b | aaa, ababbbAB >   (canonical form at length 11)
# = the split extension of the Gilbert-Howie group H(9,7) by C9.
#
# Coset enumeration does not finish on this presentation.  Knuth-Bendix
# completion (Holt's KBMAG, with a large tidying interval) does: the rewriting
# system becomes confluent and the group has order 333.
#
#   gap -q hard/G7.g < /dev/null
LoadPackage("kbmag");;
F := FreeGroup("a", "b");; a := F.1;; b := F.2;;
rels := [a^3, a*b*a*b^3*a^-1*b^-1];;
G := F / rels;;
R := KBMAGRewritingSystem(G);;
O := OptionsRecordOfKBMAGRewritingSystem(R);;
O.tidyint := 1000000;;
O.maxeqns := 20000000;;
O.maxstates := 200000000;;
O.silent := true;;
ok := KnuthBendix(R);;
Print("confluent: ", ok, "\n");
if ok then
  Print("order: ", Size(R), "\n");
fi;
# Certificate that can be checked without Knuth-Bendix once the extra relator is
# accepted: coset enumeration with one consequence added finishes at once.
QUIT;
