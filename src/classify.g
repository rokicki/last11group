# Classify presentations: finite (with order and identification) or infinite.
#
# Usage:  run through src/run.py, which sets the environment variables
#         RC_IN, RC_OUT, RC_MAXCOSETS, RC_MAXINDEX and starts GAP.
#
# For each presentation (one per line, relators separated by blanks, capital
# letters are inverses) one output line is written:
#
#   relators | FINITE   | order | id | structure | TC <cosets defined>
#   relators | INFINITE | -     | -  | -         | <proof>
#   relators | UNKNOWN  | -     | -  | -         | <what was tried>
#
# Proofs of infiniteness used here:
#   AB              the abelianisation is infinite
#   DS i [..]       the derived subgroup (index i) has infinite abelianisation
#   LIS i [..]      a subgroup of index i has infinite abelianisation; the list
#                   gives its abelian invariants
# Finiteness is always proved by coset enumeration over the trivial subgroup
# (Todd-Coxeter), which also gives the order.

INFILE := GAPInfo.SystemEnvironment.RC_IN;;
OUTFILE := GAPInfo.SystemEnvironment.RC_OUT;;
MAXCOSETS := Int(GAPInfo.SystemEnvironment.RC_MAXCOSETS);;
MAXINDEX := Int(GAPInfo.SystemEnvironment.RC_MAXINDEX);;

GENLETTERS := "abcdefgh";;

ParseWord := function(F, s)
  local w, ch, p;
  w := One(F);
  for ch in s do
    p := Position(GENLETTERS, ch);
    if p <> fail then
      w := w * F.(p);
    else
      p := Position(GENLETTERS, LowercaseChar(ch));
      w := w * F.(p)^-1;
    fi;
  od;
  return w;
end;;

Classify := function(line)
  local strs, k, s, ch, F, rels, G, ab, tab, P, ord, id, sd, L, H, abh, i;
  strs := SplitString(line, " ");
  k := 0;
  for s in strs do for ch in s do
    k := Maximum(k, Position(GENLETTERS, LowercaseChar(ch)));
  od; od;
  F := FreeGroup(k);
  rels := List(strs, s -> ParseWord(F, s));
  G := F / rels;
  ab := AbelianInvariants(G);
  if 0 in ab then
    return ["INFINITE", "-", "-", "-", "AB"];
  fi;
  tab := CosetTableFromGensAndRels(GeneratorsOfGroup(F), rels, [] : max := MAXCOSETS, silent);
  if tab <> fail then
    ord := Length(tab[1]);
    P := Group(List([1, 3 .. 2 * k - 1], i -> PermList(tab[i])), ());
    if ord <= 2000 and not ord in [512, 768, 1024, 1152, 1536, 1920] then
      id := IdGroup(P);
      id := Concatenation(String(id[1]), ",", String(id[2]));
    else
      id := "?";
    fi;
    if ord <= 100000 then
      sd := StructureDescription(P);
    else
      sd := "?";
    fi;
    return ["FINITE", String(ord), id, sd, "TC"];
  fi;
  # the derived subgroup has finite index; is its abelianisation infinite?
  if Product(ab) <= 5000 then
    H := DerivedSubgroup(G);
    abh := AbelianInvariants(H);
    if 0 in abh then
      return ["INFINITE", "-", "-", "-",
              Concatenation("DS ", String(Product(ab)), " ", String(abh))];
    fi;
  fi;
  if MAXINDEX > 1 then
    L := LowIndexSubgroupsFpGroup(G, MAXINDEX);
    SortBy(L, H -> Index(G, H));
    for H in L do
      abh := AbelianInvariants(H);
      if 0 in abh then
        return ["INFINITE", "-", "-", "-",
                Concatenation("LIS ", String(Index(G, H)), " ", String(abh))];
      fi;
    od;
  fi;
  return ["UNKNOWN", "-", "-", "-",
          Concatenation("TC ", String(MAXCOSETS), ", LIS ", String(MAXINDEX),
                        ", ab ", String(ab))];
end;;

inp := InputTextFile(INFILE);;
out := OutputTextFile(OUTFILE, false);;
SetPrintFormattingStatus(out, false);;
line := ReadLine(inp);;
while line <> fail do
  line := Chomp(line);
  if Length(line) > 0 then
    r := Classify(line);
    AppendTo(out, line, " | ", r[1], " | ", r[2], " | ", r[3], " | ", r[4], " | ", r[5], "\n");
  fi;
  line := ReadLine(inp);
od;
CloseStream(out);;
QUIT;
