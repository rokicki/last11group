# Lean-checked proof that R22 = 1 in G = < a, b | a^3, a b a^-1 b^3 a b^-1 >

Lean 4.36, core library only (no Mathlib).  `lake build` makes two programs.

## Theorem (`KBCheck/Full.lean`)

    theorem fullCheck_sound (D) (ms0 ms1 ms2) (comb)
        (h : fullCheck D ms0 ms1 ms2 comb = true) :
        ∀ (G : Type) [Grp G] (a b : G),
          eval a b relA = 1 → eval a b relB = 1 → eval a b R22 = 1

`relA` = a^3, `relB` = a b a⁻¹ b^3 a b⁻¹, `R22` = ABABABBabbABAbaBABaBaB
(letters 0,1,2,3 = a, a⁻¹, b, b⁻¹).  Axioms: propext, Classical.choice, Quot.sound.

`fullCheck` is a computation on five data files; running it and seeing it
return `true` is the proof:

    ./verify.sh          # builds, unpacks data/*.bz2, runs fullcheck: about 2 minutes, 8 GB

Trusted: the Lean kernel (for the theorem), the Lean compiler (for the run),
and the statement itself.  The file parser is not verified and need not be:
whatever it reads, `fullCheck = true` implies the conclusion.

## The argument that is formalised

Let t = z^171, z = b a b⁻¹ a⁻¹, in any group with a, b satisfying the relators.

1. `Basic.lean`: chain checker.  A certificate is a list of lemmas l = r, each
   with a chain of rewrite steps using earlier lemmas, relators and free
   insertion/deletion.  (`check_sound`.)
2. `Coset.lean`: a table with 28 "cosets", representatives r_i and a next
   function.  Certificate G proves, from the two relators alone, that every
   Schreier word r_i c r_j⁻¹ commutes with t, and that z^513 = 1.  Hence every
   conjugate of t by a word is one of t_i = r_i⁻¹ t r_i, the t_i commute with
   each other, and t_i^3 = 1.  (No quotient groups or subgroups are needed;
   the table is just data and need not be known to be a coset table.)
3. `Track.lean`: a second checker for derivations that use z^171 = 1 as a
   relator.  It keeps, for every lemma, the list of indices i such that
   l = (product of t_i) r holds *without* that relator.
4. `Full.lean`: certificate 1 (G + z^171 ⊢ R22) gives R22 = φ(ρ), a product of
   t_i.  Certificate 2 (G + R22 ⊢ z^171), run with R22 carrying ρ, gives
   t = φ(ν).  So φ(e_0 + 2ν) = t^3 = 1, and so is every conjugate.  The file
   `comb` lists 31 words u with  Σ (e_0 + 2ν)·u = e_0  modulo 3: hence t = 1,
   all t_i = 1, and R22 = φ(ρ) = 1.

This replaces "K is perfect" in the paper proof by one explicit relation in the
28-dimensional permutation module over F_3 that happens to generate it.

## Where the data come from (none of it is trusted)

* `../hard/kbx/kbx.cpp` (v17): Knuth-Bendix with provenance (`-prov`), then a
  second identical pass that writes the elementary steps of the needed rules
  (`-cone`, `-chain`); `provtrim.cpp`; `chainer.cpp` builds the chains;
  `mkcert.sh` runs the pipeline for a small goal.
* `tools/`: `mkgoals.py` (transversal), `mtc.g`/`mtc.py` (Schreier words as
  words in z, g from GAP's modified Todd-Coxeter), `mkcertG.py` (assembles
  certificate G), `track.cpp` + `mkcomb.py` (finds `comb`).
* `data/`: the coset table, the 31 words, and the three certificates (bzip2):
  G (14,185 lemmas), G + z^171 |- R22 (3,848,693 lemmas, 11,759,350 steps,
  405 MB unpacked), G + R22 |- z^171 (23,256 lemmas).

Not formalised: |G/<<R22>>| = 86184 (ordinary coset enumeration).
`kbcheck cert` checks a single certificate with `check_sound`.
