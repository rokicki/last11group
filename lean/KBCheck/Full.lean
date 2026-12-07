/-
The main theorem: in every group with elements a, b such that
    a^3 = 1   and   a b a⁻¹ b^3 a b⁻¹ = 1
the relator R22 holds.  The proof is a computation (`fullCheck`) on three
certificates, a coset table and a short list of words, plus the theorem below
that says what a successful computation means.
-/
import KBCheck.Track
namespace KBCheck
open Grp
attribute [local simp] Grp.mul_assoc Grp.one_mul Grp.mul_one Grp.inv_mul Grp.mul_inv
  Grp.inv_mul_cancel_left Grp.mul_inv_cancel_left Grp.inv_inv Grp.inv_one Grp.mul_inv_rev

/-- a^3 -/
def relA : Word := [0, 0, 0]
/-- a b a⁻¹ b^3 a b⁻¹ -/
def relB : Word := [0, 2, 1, 2, 2, 2, 0, 3]
/-- A B A B A B B a b b A B A b a B A B a B a B -/
def R22 : Word := [1, 3, 1, 3, 1, 3, 3, 0, 2, 2, 1, 3, 1, 2, 0, 3, 1, 3, 0, 3, 0, 3]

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

def lastVec (tbl : Table2) (goal : Word) : Option (List Nat) :=
  match tbl.back? with
  | some (l, r, L) => if l = goal ∧ r = [] then some L else none
  | none => none

def init2 (rels : List (Word × List Nat)) : Table2 :=
  (rels.map fun p => (p.1, ([] : Word), p.2)).toArray

theorem valid2_init {G : Type} [Grp G] {a b : G} {D : CosetData} (rels : List (Word × List Nat))
    (h : ∀ p ∈ rels, eval a b p.1 = psi a b D p.2) : Valid2 a b D (init2 rels) := by
  intro i l r L hi
  simp only [init2, List.getElem?_toArray, List.getElem?_map] at hi
  cases hr : rels[i]? with
  | none => simp [hr] at hi
  | some x =>
    simp [hr] at hi
    obtain ⟨h1, h2, h3⟩ := hi
    subst h1; subst h2; subst h3
    have := h x (List.mem_of_getElem? hr)
    simpa [eval] using this

theorem lastVec_sound {G : Type} [Grp G] {a b : G} {D : CosetData} {tbl : Table2}
    (hv : Valid2 a b D tbl) {goal : Word} {L : List Nat} (h : lastVec tbl goal = some L) :
    eval a b goal = psi a b D L := by
  unfold lastVec at h
  split at h
  · rename_i l r L' hb
    split at h
    · rename_i hc
      injection h with h
      subst h
      obtain ⟨h1, h2⟩ := hc
      subst h1; subst h2
      have := hv (tbl.size - 1) l [] L' (by simpa [Array.back?] using hb)
      simpa [eval] using this
    · cases h
  · cases h

/-- The complete check. -/
def fullCheck (D : CosetData) (ms0 ms1 ms2 : List Lemma) (comb : List Word) : Bool :=
  match process (initTable [relA, relB]) ms0 with
  | none => false
  | some tbl0 =>
    tableOK D tbl0 &&
    match process2 D (init2 [(relA, []), (relB, []), (tW, [0])]) ms1 with
    | none => false
    | some tbl1 =>
      match lastVec tbl1 R22 with
      | none => false
      | some rho =>
        match process2 D (init2 [(relA, []), (relB, []), (R22, rho)]) ms2 with
        | none => false
        | some tbl2 =>
          match lastVec tbl2 tW with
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
theorem fullCheck_sound (D : CosetData) (ms0 ms1 ms2 : List Lemma) (comb : List Word)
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
      (valid_init a b [relA, relB] (by
        intro r hr
        simp at hr
        rcases hr with hr | hr <;> subst hr <;> assumption)) h0
    have F : Facts a b D := tableOK_facts hv0 hok
    have ht0 : psi a b D [0] = eval a b tW := by
      simp [psi, tcm, Nat.zero_mod, F.tc_zero]
    split at h
    · cases h
    · rename_i tbl1 h1
      split at h
      · cases h
      · rename_i rho hrho
        have hv1 : Valid2 a b D tbl1 := process2_sound F (valid2_init _ (by
          intro p hp
          simp at hp
          rcases hp with hp | hp | hp <;> subst hp
          · simpa [psi] using hA
          · simpa [psi] using hB
          · exact ht0.symm)) h1
        have eR : eval a b R22 = psi a b D rho := lastVec_sound hv1 hrho
        split at h
        · cases h
        · rename_i tbl2 h2
          split at h
          · cases h
          · rename_i nu hnu
            have hv2 : Valid2 a b D tbl2 := process2_sound F (valid2_init _ (by
              intro p hp
              simp at hp
              rcases hp with hp | hp | hp <;> subst hp
              · simpa [psi] using hA
              · simpa [psi] using hB
              · exact eR)) h2
            have et : eval a b tW = psi a b D nu := lastVec_sound hv2 hnu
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
