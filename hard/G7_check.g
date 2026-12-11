# G7 = < a, b | aaa, ababbbAB > has order 333, without Knuth-Bendix.
#
# The relator  b^-2 a b a^-1 b^-3 a b^-2  holds in G7: hard/proof/G7_relator.txt.bz2
# derives it from the two defining relators in 37,501 small steps (checked by
# hard/proof/check.py, and as a chain certificate by the Lean checker).
# With it added, coset enumeration over the trivial subgroup finishes at once.
#
#   gap -q hard/G7_check.g < /dev/null
F := FreeGroup("a", "b");; a := F.1;; b := F.2;;
G := F / [a^3, a*b*a*b^3*a^-1*b^-1, b^-2*a*b*a^-1*b^-3*a*b^-2];;
Print("order: ", Size(G), "\n");
Print("structure: ", StructureDescription(G), "\n");
QUIT;
