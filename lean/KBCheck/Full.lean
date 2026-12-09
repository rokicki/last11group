/-
The main theorem: in every group with elements a, b such that
    a^3 = 1   and   a b a b⁻³ a⁻¹ b⁻¹ = 1
the relator R22 holds.  The proof is a computation (`fullCheck`) on a
certificate, two relator lists, a coset table and a short list of words, plus
the theorem below that says what a successful computation means.
-/
import KBCheck.Rel
namespace KBCheck
open Grp
attribute [local simp] Grp.mul_assoc Grp.one_mul Grp.mul_one Grp.inv_mul Grp.mul_inv
  Grp.inv_mul_cancel_left Grp.mul_inv_cancel_left Grp.inv_inv Grp.inv_one Grp.mul_inv_rev

/-- a^3 -/
def relA : Word := [0, 0, 0]
/-- a b a b⁻³ a⁻¹ b⁻¹ -/
def relB : Word := [0, 2, 0, 3, 3, 3, 1, 3]
/-- a B a B a B B A b b a B a b A B a B A B A B -/
def R22 : Word := [0, 3, 0, 3, 0, 3, 3, 1, 2, 2, 0, 3, 0, 2, 1, 3, 0, 3, 1, 3, 1, 3]

/-- The same two relators in the form used by the certificate for the coset
table: a⁻³ and a⁻¹ b a b³ a⁻¹ b⁻¹ (the inverse of `relB`, conjugated by a). -/
def relA' : Word := [1, 1, 1]
def relB' : Word := [1, 2, 0, 2, 2, 2, 1, 3]

theorem relA'_of {G : Type} [Grp G] {a b : G} (h : eval a b relA = 1) : eval a b relA' = 1 := by
  have e : relA' = invW relA := by decide
  rw [e, eval_invW, h]; simp

theorem relB'_of {G : Type} [Grp G] {a b : G} (h : eval a b relB = 1) : eval a b relB' = 1 := by
  have e : relB' ++ [1] = [1] ++ invW relB := by decide
  have h2 := congrArg (eval a b) e
  rw [eval_append, eval_append, eval_invW, h] at h2
  exact Grp.mul_right_cancel (x := eval a b [1]) (by simpa using h2)

def hasGoal (tbl : Table) (w : Word) : Bool := tbl.toList.contains (w, [])

def tableOK (D : CosetData) (tbl : Table) : Bool :=
  (D.rep 0 == []) && decide (0 < D.n) &&
  ((List.range D.n).all fun i => (List.range 4).all fun c =>
      decide (D.nx i c < D.n) && hasGoal tbl (commW (schreier D i c))) &&
  ((List.range D.n).all fun k => D.trace 0 (invW (D.rep k) ++ (tW ++ D.rep k)) == 0) &&
  hasGoal tbl (tW ++ (tW ++ tW))

theorem hasGoal_sound {G : Type} [Grp G] {a b : G} {tbl : Table} (hv : Valid a b tbl) {w : Word}
    (h : hasGoal tbl w = true) : eval a b w = 1 := by
  simp only [hasGoal, List.contains_iff_mem] at h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  rw [Array.getElem?_toList] at hi
  have := hv i w [] hi
  simpa [eval] using this

theorem nx_mod (D : CosetData) (i c : Nat) : D.nx i (c % 4) = D.nx i c := by
  simp [CosetData.nx]

theorem schreier_mod (D : CosetData) (i c : Nat) : schreier D i (c % 4) = schreier D i c := by
  simp [schreier, nx_mod]

theorem tableOK_facts {G : Type} [Grp G] {a b : G} {D : CosetData} {tbl : Table}
    (hv : Valid a b tbl) (h : tableOK D tbl = true) : Facts a b D := by
  simp only [tableOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h0, hn⟩, hc⟩, hl⟩, hz⟩ := h
  have c4 : ∀ c : Nat, c % 4 < 4 := fun c => Nat.mod_lt _ (by decide)
  exact {
    rep0 := h0
    npos := hn
    nx_lt := fun i c hi => by
      have := (hc i hi (c % 4) (c4 c)).1
      rwa [nx_mod] at this
    comm := fun i c hi => by
      have := hasGoal_sound hv (hc i hi (c % 4) (c4 c)).2
      rwa [schreier_mod] at this
    loop := hl
    cube := hasGoal_sound hv hz }

/-- The complete check. -/
def fullCheck (D : CosetData) (ms0 : List Lemma) (ms1 ms2 : List RLine) (comb : List Word) : Bool :=
  match process (initTable [relA', relB']) ms0 with
  | none => false
  | some tbl0 =>
    tableOK D tbl0 &&
    match processR D [(relA, []), (relB, []), (tW, [0])].toArray ms1 with
    | none => false
    | some tbl1 =>
      match lastVec3 tbl1 R22 with
      | none => false
      | some rho =>
        match processR D [(relA, []), (relB, []), (R22, rho)].toArray ms2 with
        | none => false
        | some tbl2 =>
          match lastVec3 tbl2 tW with
          | none => false
          | some nu => norm (comb.flatMap fun u => (0 :: (nu ++ nu)).map (D.mv u)) == [0]

theorem psi_flatMap_one {G : Type} [Grp G] {a b : G} {D : CosetData} (F : Facts a b D)
    (v : List Nat) (hv : psi a b D v = 1) (comb : List Word) :
    psi a b D (comb.flatMap fun u => v.map (D.mv u)) = 1 := by
  induction comb with
  | nil => simp [psi]
  | cons u comb ih =>
    simp only [List.flatMap_cons, psi_append, ih, F.psi_map, hv]
    simp

theorem psi_one_of_t {G : Type} [Grp G] {a b : G} {D : CosetData} (ht : eval a b tW = 1)
    (L : List Nat) : psi a b D L = 1 := by
  induction L with
  | nil => simp [psi]
  | cons i L ih => simp [psi, ih, tcm, tc, ht]

/-- **Main theorem.**  If `fullCheck` succeeds then R22 = 1 in every group with
elements a, b satisfying the two relators. -/
theorem fullCheck_sound (D : CosetData) (ms0 : List Lemma) (ms1 ms2 : List RLine) (comb : List Word)
    (h : fullCheck D ms0 ms1 ms2 comb = true) :
    ∀ (G : Type) [Grp G] (a b : G), eval a b relA = 1 → eval a b relB = 1 → eval a b R22 = 1 := by
  intro G _ a b hA hB
  unfold fullCheck at h
  split at h
  · cases h
  · rename_i tbl0 h0
    rw [Bool.and_eq_true] at h
    obtain ⟨hok, h⟩ := h
    have hv0 : Valid a b tbl0 := process_sound a b
      (valid_init a b [relA', relB'] (by
        intro r hr
        simp at hr
        rcases hr with hr | hr <;> subst hr
        · exact relA'_of hA
        · exact relB'_of hB)) h0
    have F : Facts a b D := tableOK_facts hv0 hok
    have ht0 : psi a b D [0] = eval a b tW := by
      simp [psi, tcm, Nat.zero_mod, F.tc_zero]
    split at h
    · cases h
    · rename_i tbl1 h1
      split at h
      · cases h
      · rename_i rho hrho
        have hv1 : Valid3 a b D tbl1 := processR_sound F (valid3_init _ (by
          intro p hp
          simp at hp
          rcases hp with hp | hp | hp <;> subst hp
          · simpa [psi] using hA
          · simpa [psi] using hB
          · exact ht0.symm)) h1
        have eR : eval a b R22 = psi a b D rho := lastVec3_sound hv1 hrho
        split at h
        · cases h
        · rename_i tbl2 h2
          split at h
          · cases h
          · rename_i nu hnu
            have hv2 : Valid3 a b D tbl2 := processR_sound F (valid3_init _ (by
              intro p hp
              simp at hp
              rcases hp with hp | hp | hp <;> subst hp
              · simpa [psi] using hA
              · simpa [psi] using hB
              · exact eR)) h2
            have et : eval a b tW = psi a b D nu := lastVec3_sound hv2 hnu
            -- t * (t * t) = 1
            have hcube : psi a b D (0 :: (nu ++ nu)) = 1 := by
              have hc := F.cube
              simp only [eval_append] at hc
              have : psi a b D (0 :: (nu ++ nu)) = psi a b D [0] * (psi a b D nu * psi a b D nu) := by
                simp [psi, psi_append]
              rw [this, ht0, ← et, hc]
            have hone := psi_flatMap_one F _ hcube comb
            rw [← F.psi_norm] at hone
            have hn : norm (comb.flatMap fun u => (0 :: (nu ++ nu)).map (D.mv u)) = [0] := by
              simpa using h
            rw [hn, ht0] at hone
            rw [eR]
            exact psi_one_of_t hone rho

end KBCheck
