# The two hard presentations of length 11

Both are split extensions of a Gilbert-Howie group
H(9,m) = < x_0..x_8 | x_i x_{i+m} = x_{i+1} > by the shift of order 9.
Coset enumeration does not finish on either.

## `aaa,ababbbAB`: order 333

This is H(9,7) : C9.  Knuth-Bendix completion finishes if the tidying interval
is large:

    gap -q hard/G7.g < /dev/null      (about 14 minutes; prints "order: 333")
    gap -q hard/G7_check.g < /dev/null   (instant; uses the relator derived in proof/G7_relator.txt.bz2)

So H(9,7) is cyclic of order 37.  (First found in 2024,
https://mathoverflow.net/a/477760.)

## `aaa,abaBABBB`: order 86184

In the form used in the paper,

    G = < a, b | a^3, a b a b^-3 a^-1 b^-1 > = H(9,4) : C9          (`aaa`, `abaBBBAB`)

which differs from the group above, < a, b | a^3, a b a b^3 a^-1 b^-1 >, in one
sign.  Knuth-Bendix on G itself does not finish (stopped at 6.1e9 rules).  The
proof goes through an auxiliary element.  Write

    z = b a^-1 b^-1 a,   c = a b^-1 a^-1 b^3 a b a^-1,   g = a^-1 b^-1 a^-1 b^3,   t = z^171.

1. G has a quotient G3 of order 86184 (add the length-22 relator
   R22 = `aBaBaBBAbbaBabABaBABAB`; coset enumeration), in which z has order 171.
   The kernel K of G -> G3 is perfect.
2. c z c^-1 = z^-8 in G, and c^3 = 1, so z^513 = 1.  Hence t^3 = 1.
3. g commutes with t, and S = <z, g> has index 28 in G (coset enumeration in G,
   771 cosets).  K lies in S and contains t, so all conjugates of t commute:
   the normal closure of t is abelian.
4. G with the relator z^171 added has order 86184 (Knuth-Bendix completion:
   about 1.8e8 rules, then collapse to a confluent system of 32,563 rules).
   So K is the normal closure of t.
5. K is abelian and perfect, so K = 1 and |G| = 86184.

Steps 1-3 are small computations (GAP, ACE, KBMAG).  Step 4 was done with
`kbx/kbx.cpp`, a parallel Knuth-Bendix program written for this problem.  It is
not a general-purpose or production-quality tool: it handles only two-generator
group presentations with one fixed shortlex ordering, and has been tested only
on the groups described here.  For general use see KBMAG or MAF.  The
computation was done with the letter `a` standing for our a^-1 (kbx orders the
letters a < A < b < B, so the two choices are different runs):

    g++ -O3 -march=native -std=c++17 -pthread -o kbx kbx/kbx.cpp
    ./kbx -threads 18 -batch 128 -maxgb 400 aaa abAbbbaB $(python3 -c "print('baBA'*171)")

(34 GB and about 25 minutes on 18 cores; prints `confluent: 32563 rules, order 86184`).
With the relators as written above (`aaa abaBBBAB` and `bABa` repeated 171
times) the run is longer: 242.1M rules before the collapse, 32,338 final rules.

Step 4 has been reproduced by five kbx runs (two versions of the code, two
generator orderings), and confirmed independently of kbx: `proof/` contains an
explicit derivation of R22 from the three relators of G + z^171, as a list of
2,461,528 relators, each obtained from two earlier ones by one small step.  A
40-line Python script checks it (`proof/README.md`), and so does a checker
whose soundness is proved in Lean 4.  With R22 added, coset enumeration gives
order 86184 at once, and z^171 = 1 holds there.

So H(9,4) = C19 x PSL(2,8), of order 9576.

The small computations of steps 1, 3 and 5 (order of G3, order of z, index of
S in G and of its image in G3, the kernel K and its abelianisation, computed
in the presented group G) are rerun by

    gap -q hard/G4_standard.g < /dev/null      (about a minute; output in G4_standard.out)

The last step of the proof (the sum over 31 words that gives t = 1) is checked
by a short script with all its data typed in as printed in the paper:

    python3 hard/last_step.py                  (well under a second)

It covers that step only; what it takes from the other steps is listed at the
top of the file.

The facts in the paper's section on the structure of G (its normal subgroups,
the largest element order, S as a normaliser, the action on 28 cosets) are
computed, taking the theorem for granted, by

    gap -q hard/G4_structure.g < /dev/null     (a few seconds; output in G4_structure.out)

## The quotients of order 171 and 333

    gap -q hard/abelian_quotients.g < /dev/null   (output in abelian_quotients.out)

checks the section "Why 19 and 37" of the paper: making three conjugates of
one element commute gives quotients of order exactly 9*19 and 9*37, and both
are realised by explicit affine maps of Z/19 and Z/37.

## Machine-checked proof

`../lean/` contains a Lean 4 proof (core library only) that R22 holds in every
group with elements a, b satisfying `aaa` and `abaBBBAB`; it runs on the files
in `proof/`.  See `../lean/README.md`.  It does not rely on kbx, GAP, or on
steps 2 and 5 above.  With R22 added, coset enumeration gives order 86184.
