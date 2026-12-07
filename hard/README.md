# The two hard presentations of length 11

Both are split extensions of a Gilbert-Howie group
H(9,m) = < x_0..x_8 | x_i x_{i+m} = x_{i+1} > by the shift of order 9.
Coset enumeration does not finish on either.

## `aaa,ababbbAB`: order 333

This is H(9,7) : C9.  Knuth-Bendix completion finishes if the tidying interval
is large:

    gap -q hard/G7.g < /dev/null      (about 14 minutes; prints "order: 333")

So H(9,7) is cyclic of order 37.  (First found in 2024,
https://mathoverflow.net/a/477760.)

## `aaa,abaBABBB`: order 86184

Equivalent to G = < a, b | a^3, a b a^-1 b^3 a b^-1 > = H(9,4) : C9.
Knuth-Bendix on G itself does not finish (stopped at 6.1e9 rules).  The proof
goes through an auxiliary element.  Write

    z = b a b^-1 a^-1,   c = a^-1 b^-1 a b^3 a^-1 b a,   g = a b^-1 a b^3,   t = z^171.

1. G has a quotient G3 of order 86184 (add the length-22 relator
   `ABABABBabbABAbaBABaBaB`; coset enumeration), in which z has order 171.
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
`kbx/kbx.cpp`, a parallel Knuth-Bendix program written for this problem:

    g++ -O3 -march=native -std=c++17 -pthread -o kbx kbx/kbx.cpp
    ./kbx -threads 18 -batch 128 -maxgb 400 aaa abAbbbaB $(python3 -c "print('baBA'*171)")

(34 GB and about 25 minutes on 18 cores; prints `confluent: 32563 rules, order 86184`).

Status of step 4 (2026-12-06): reproduced by five kbx runs (two versions of the
code, two generator orderings), and confirmed independently of kbx: an explicit
derivation of the length-22 relator `ABABABBabbABAbaBABaBaB` from the three
relators of G + z^171 (3,848,693 lemmas, 11,759,350 rewrite steps) is accepted
by a checker whose soundness is proved in Lean 4.  With that relator added,
coset enumeration gives order 86184 at once, and z^171 = 1 holds there.

So H(9,4) = C19 x PSL(2,8), of order 9576.

## Machine-checked proof

`../lean/` contains a Lean 4 proof (core library only) that the length-22
relator `ABABABBabbABAbaBABaBaB` holds in every group with elements a, b
satisfying `aaa` and `abAbbbaB`, together with the certificates it runs on;
see `../lean/README.md`.  It does not rely on kbx, GAP, or on steps 2 and 5
above.  With that relator added, coset enumeration gives order 86184.

