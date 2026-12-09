# Lean-checked proof that R22 = 1 in G = < a, b | a^3, a b a b^-3 a^-1 b^-1 >

Lean 4.36, core library only (no Mathlib).  `lake build` makes two programs.

## Theorem (`KBCheck/Full.lean`)

    theorem fullCheck_sound (D) (ms0) (ms1 ms2) (comb)
        (h : fullCheck D ms0 ms1 ms2 comb = true) :
        ∀ (G : Type) [Grp G] (a b : G),
          eval a b relA = 1 → eval a b relB = 1 → eval a b R22 = 1

`relA` = a^3, `relB` = a b a b⁻³ a⁻¹ b⁻¹, `R22` = aBaBaBBAbbaBabABaBABAB
(letters 0,1,2,3 = a, a⁻¹, b, b⁻¹).  Axioms: propext, Classical.choice, Quot.sound.

`fullCheck` is a computation on the five data files in `../hard/proof`;
running it and seeing it return `true` is the proof:

    ./verify.sh          # builds, unpacks the two .bz2 files, runs fullcheck: about 2 minutes, 6 GB

Trusted: the Lean kernel (for the theorem), the Lean compiler (for the run),
and the statement itself.  The file parser is not verified and need not be:
whatever it reads, `fullCheck = true` implies the conclusion.

The two large inputs are the relator lists that `../hard/proof/check.py` also
checks: the Python script and the Lean theorem read the same files.

## The argument that is formalised

Let t = z^171, z = b a⁻¹ b⁻¹ a, in any group with a, b satisfying the relators.

1. `Basic.lean`: chain checker.  A certificate is a list of lemmas l = r, each
   with a chain of rewrite steps using earlier lemmas, relators and free
   insertion/deletion.  (`check_sound`.)  Used for `schreier.cert` only.
2. `Coset.lean`: a table with 28 rows, words r_i and a next function.
   `schreier.cert` proves, from the two relators alone, that every word
   r_i c r_j⁻¹ (j = next(i,c)) commutes with t, and that z^513 = 1.  Hence
   every conjugate of t by a word is one of t_i = r_i⁻¹ t r_i, the t_i commute
   with each other, and t_i^3 = 1.  (No quotient groups or subgroups are
   needed; the table is just data and need not be known to be a coset table.)
3. `Track.lean`: lists of indices standing for products of the t_i: sorting,
   inverting, conjugating by a word.
4. `Rel.lean`: the checker for relator lists.  A line claims that C follows
   from A and B with a word U.  The checker computes a word g (nothing is
   proved about how) and tests that  g C g⁻¹  and  A U B U⁻¹  have the same
   free reduction; then C = g⁻¹ (A U B U⁻¹) g.  Every relator W carries a list
   L with W = (product of t_i, i in L) in the group *without* the relator
   z^171, and the list of C is computed from those of A and B.
5. `Full.lean`: list 1 (a^3, relB, z^171 ⊢ R22), with z^171 carrying [0], gives
   R22 = φ(ρ), a product of t_i.  List 2 (a^3, relB, R22 ⊢ z^171), with R22
   carrying ρ, gives t = φ(ν).  So φ(e_0 + 2ν) = t^3 = 1, and so is every
   conjugate.  `words.txt` lists 31 words u with  Σ (e_0 + 2ν)·u = e_0  modulo
   3: hence t = 1, all t_i = 1, and R22 = φ(ρ) = 1.

This replaces "K is perfect" in the usual proof by one explicit relation in
the 28-dimensional permutation module over F_3 that happens to generate it.

## Where the data come from (none of it is trusted)

The computations were done with the letter `a` standing for a⁻¹ (relator
`abAbbbaB`), and converted at the end.

* `../hard/kbx/kbx.cpp` (v17): Knuth-Bendix with provenance (`-prov`), then a
  second identical pass that writes the elementary steps of the needed rules
  (`-cone`, `-chain`); `provtrim.cpp`; `chainer.cpp` builds chain certificates;
  `mkcert.sh` runs the pipeline for a small goal.
* `tools/mkgoals.py` (the 28 words), `mtc.g`/`mtc.py` (the words r_i c r_j⁻¹ as
  words in z, g from GAP's modified Todd-Coxeter), `mkcertG.py` (assembles the
  certificate for the table).
* `tools/mkrel.py`, `trim.py`: chain certificate -> relator list, keeping only
  what the goal needs.  `tools/convert.py`: exchange a and a⁻¹ and put the
  given relators in the form `aaa`, `abaBBBAB`.
* `tools/mkcomb.py`: finds the 31 words from the table and ν (run `fullcheck`
  with a wrong word list to see ν; write it as 28 digits in `nug.txt`).

Not formalised: |G/<<R22>>| = 86184 (ordinary coset enumeration).
`kbcheck cert` checks a single chain certificate with `check_sound`.
