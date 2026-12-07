/-
A checker for derivations modulo z^171 that keeps track of the conjugates of
t = z^171 used: every lemma  l = r  comes with a list L of indices such that
    l = t_{L_1} t_{L_2} ... r     in the group without the relator z^171.
-/
import KBCheck.Coset
namespace KBCheck
open Grp
attribute [local simp] Grp.mul_assoc Grp.one_mul Grp.mul_one Grp.inv_mul Grp.mul_inv
  Grp.inv_mul_cancel_left Grp.mul_inv_cancel_left Grp.inv_inv Grp.inv_one Grp.mul_inv_rev

/-- Insert an index into a list, cancelling three equal neighbours. -/
def ins3 (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: S =>
    if i = j then
      match S with
      | k :: S' => if k = i then S' else i :: j :: S
      | [] => i :: j :: S
    else if i < j then i :: j :: S
    else j :: ins3 i S

def norm (L : List Nat) : List Nat := L.foldr ins3 []

/-- The list for the inverse element (t_i⁻¹ = t_i t_i). -/
def invList (L : List Nat) : List Nat := L.reverse.flatMap fun i => [i, i]

namespace CosetData
/-- Where index `i` goes under conjugation by the word `u`. -/
def mv (D : CosetData) (u : Word) (i : Nat) : Nat := D.trace (i % D.n) u
end CosetData

section
variable {G : Type} [Grp G] (a b : G) (D : CosetData)

/-- t_i with the index read modulo the number of cosets. -/
def tcm (i : Nat) : G := tc a b D (i % D.n)

def psi : List Nat → G
  | [] => 1
  | i :: L => tcm a b D i * psi L

variable {a b D}

theorem psi_append (L M : List Nat) : psi a b D (L ++ M) = psi a b D L * psi a b D M := by
  induction L with
  | nil => simp [psi]
  | cons i L ih => simp [psi, ih]

theorem Facts.tcm_comm (F : Facts a b D) (i j : Nat) :
    tcm a b D i * tcm a b D j = tcm a b D j * tcm a b D i :=
  F.tc_comm _ _ (Nat.mod_lt _ F.npos)

theorem Facts.tcm_cube (F : Facts a b D) (i : Nat) :
    tcm a b D i * (tcm a b D i * tcm a b D i) = 1 := F.tc_cube _

theorem Facts.tcm_inv (F : Facts a b D) (i : Nat) :
    (tcm a b D i)⁻¹ = tcm a b D i * tcm a b D i :=
  inv_eq_of_mul_eq_one (F.tcm_cube i)

theorem Facts.psi_ins3 (F : Facts a b D) (i : Nat) (S : List Nat) :
    psi a b D (ins3 i S) = tcm a b D i * psi a b D S := by
  induction S with
  | nil => simp [ins3, psi]
  | cons j S ih =>
    unfold ins3
    split
    · rename_i hij
      subst hij
      cases S with
      | nil => simp [psi]
      | cons k S' =>
        simp only
        split
        · rename_i hk
          subst hk
          have := F.tcm_cube k
          calc psi a b D S' = (tcm a b D k * (tcm a b D k * tcm a b D k)) * psi a b D S' := by
                rw [this]; simp
            _ = _ := by simp [psi]
        · simp [psi]
    · split
      · simp [psi]
      · simp only [psi, ih]
        calc tcm a b D j * (tcm a b D i * psi a b D S)
            = (tcm a b D j * tcm a b D i) * psi a b D S := by simp
          _ = (tcm a b D i * tcm a b D j) * psi a b D S := by rw [F.tcm_comm]
          _ = _ := by simp

theorem Facts.psi_norm (F : Facts a b D) (L : List Nat) : psi a b D (norm L) = psi a b D L := by
  induction L with
  | nil => simp [norm]
  | cons i L ih =>
    have : norm (i :: L) = ins3 i (norm L) := by simp [norm]
    rw [this, F.psi_ins3, ih]; simp [psi]

theorem invList_cons (i : Nat) (L : List Nat) : invList (i :: L) = invList L ++ [i, i] := by
  simp [invList]

theorem Facts.psi_invList (F : Facts a b D) (L : List Nat) :
    psi a b D (invList L) = (psi a b D L)⁻¹ := by
  induction L with
  | nil => simp [invList, psi]
  | cons i L ih =>
    rw [invList_cons, psi_append, ih]
    simp [psi, F.tcm_inv]

theorem Facts.tcm_conj (F : Facts a b D) (u : Word) (i : Nat) :
    (eval a b u)⁻¹ * (tcm a b D i * eval a b u) = tcm a b D (D.mv u i) := by
  have h := F.conj u (i % D.n) (Nat.mod_lt _ F.npos)
  have hl := F.trace_lt u (i % D.n) (Nat.mod_lt _ F.npos)
  simp only [tcm, CosetData.mv, Nat.mod_eq_of_lt hl]
  exact h

theorem Facts.psi_map (F : Facts a b D) (u : Word) (L : List Nat) :
    psi a b D (L.map (D.mv u)) = (eval a b u)⁻¹ * (psi a b D L * eval a b u) := by
  induction L with
  | nil => simp [psi]
  | cons i L ih =>
    simp only [List.map_cons, psi, ih, ← F.tcm_conj u i]
    simp

end

theorem replaceAt_spec {w w' l r : Word} {pos : Nat} (h : replaceAt w pos l r = some w') :
    ∃ y, w = w.take pos ++ (l ++ y) ∧ w' = w.take pos ++ (r ++ y) := by
  unfold replaceAt at h
  split at h
  · rename_i hm
    injection h with h
    refine ⟨(w.drop pos).drop l.length, ?_, h.symm⟩
    have e1 : w = w.take pos ++ ((w.drop pos).take l.length ++ (w.drop pos).drop l.length) := by
      rw [List.take_append_drop, List.take_append_drop]
    rw [hm] at e1
    exact e1
  · cases h

abbrev Table2 := Array (Word × Word × List Nat)

def applyStep2 (D : CosetData) (tbl : Table2) (w : Word) (acc : List Nat) :
    Step → Option (Word × List Nat)
  | .rw idx rev pos =>
    match tbl[idx]? with
    | some (l, r, L) =>
      if rev then
        match replaceAt w pos r l with
        | some w' => some (w', acc ++ (invList L).map (D.mv (invW (w.take pos))))
        | none => none
      else
        match replaceAt w pos l r with
        | some w' => some (w', acc ++ L.map (D.mv (invW (w.take pos))))
        | none => none
    | none => none
  | .del pos c =>
    match replaceAt w pos [c, invL c] [] with
    | some w' => some (w', acc)
    | none => none
  | .ins pos c =>
    match replaceAt w pos [] [c, invL c] with
    | some w' => some (w', acc)
    | none => none

section
variable {G : Type} [Grp G] (a b : G) (D : CosetData)

def Valid2 (tbl : Table2) : Prop :=
  ∀ (i : Nat) (l r : Word) (L : List Nat), tbl[i]? = some (l, r, L) →
    eval a b l = psi a b D L * eval a b r

variable {a b D}

theorem applyStep2_sound (F : Facts a b D) {tbl : Table2} (hv : Valid2 a b D tbl)
    {w w' : Word} {acc acc' : List Nat} {s : Step}
    (h : applyStep2 D tbl w acc s = some (w', acc')) (g : G)
    (hg : g = psi a b D acc * eval a b w) : g = psi a b D acc' * eval a b w' := by
  cases s with
  | rw idx rev pos =>
    simp only [applyStep2] at h
    split at h
    · rename_i l r L hl
      have e := hv idx l r L hl
      split at h
      · split at h
        · rename_i w1 hr
          injection h with h; injection h with h1 h2
          subst h1; subst h2
          obtain ⟨y, e1, e2⟩ := replaceAt_spec hr
          rw [psi_append, F.psi_map, F.psi_invList, eval_invW, hg]
          conv => lhs; rw [e1]
          conv => rhs; rw [e2]
          simp [eval_append, e]
        · cases h
      · split at h
        · rename_i w1 hr
          injection h with h; injection h with h1 h2
          subst h1; subst h2
          obtain ⟨y, e1, e2⟩ := replaceAt_spec hr
          rw [psi_append, F.psi_map, eval_invW, hg]
          conv => lhs; rw [e1]
          conv => rhs; rw [e2]
          simp [eval_append, e]
        · cases h
    · cases h
  | del pos c =>
    simp only [applyStep2] at h
    split at h
    · rename_i w1 hr
      injection h with h; injection h with h1 h2
      subst h1; subst h2
      have := replaceAt_sound a b (l := [c, invL c]) (r := []) (by simp [eval, evalL_pair]) hr
      rw [hg, this]
    · cases h
  | ins pos c =>
    simp only [applyStep2] at h
    split at h
    · rename_i w1 hr
      injection h with h; injection h with h1 h2
      subst h1; subst h2
      have := replaceAt_sound a b (l := []) (r := [c, invL c]) (by simp [eval, evalL_pair]) hr
      rw [hg, this]
    · cases h

end

def runChain2 (D : CosetData) (tbl : Table2) : Word → List Nat → List Step → Option (Word × List Nat)
  | w, acc, [] => some (w, acc)
  | w, acc, s :: ss =>
    match applyStep2 D tbl w acc s with
    | some (w', acc') => runChain2 D tbl w' (if acc'.length > 128 then norm acc' else acc') ss
    | none => none

def process2 (D : CosetData) (tbl : Table2) : List Lemma → Option Table2
  | [] => some tbl
  | m :: ms =>
    match runChain2 D tbl m.lhs [] m.steps with
    | some (w, acc) =>
      if w = m.rhs then process2 D (tbl.push (m.lhs, m.rhs, norm acc)) ms else none
    | none => none

section
variable {G : Type} [Grp G] {a b : G} {D : CosetData}

theorem runChain2_sound (F : Facts a b D) {tbl : Table2} (hv : Valid2 a b D tbl) :
    ∀ {ss : List Step} {w w' : Word} {acc acc' : List Nat},
      runChain2 D tbl w acc ss = some (w', acc') → ∀ g : G,
      g = psi a b D acc * eval a b w → g = psi a b D acc' * eval a b w' := by
  intro ss
  induction ss with
  | nil =>
    intro w w' acc acc' h g hg
    simp only [runChain2] at h
    injection h with h; injection h with h1 h2
    subst h1; subst h2; exact hg
  | cons s ss ih =>
    intro w w' acc acc' h g hg
    simp only [runChain2] at h
    split at h
    · rename_i w1 acc1 h1
      have e := applyStep2_sound F hv h1 g hg
      refine ih h g ?_
      split
      · rw [F.psi_norm]; exact e
      · exact e
    · cases h

theorem valid2_push {tbl : Table2} (hv : Valid2 a b D tbl) {l r : Word} {L : List Nat}
    (h : eval a b l = psi a b D L * eval a b r) : Valid2 a b D (tbl.push (l, r, L)) := by
  intro i l' r' L' hi
  rw [Array.getElem?_push] at hi
  split at hi
  · injection hi with hi
    injection hi with h1 hi
    injection hi with h2 h3
    subst h1; subst h2; subst h3; exact h
  · exact hv i l' r' L' hi

theorem process2_sound (F : Facts a b D) :
    ∀ {ms : List Lemma} {tbl tbl' : Table2}, Valid2 a b D tbl → process2 D tbl ms = some tbl' →
      Valid2 a b D tbl' := by
  intro ms
  induction ms with
  | nil => intro tbl tbl' hv h; simp [process2] at h; rw [← h]; exact hv
  | cons m ms ih =>
    intro tbl tbl' hv h
    simp only [process2] at h
    split at h
    · rename_i w acc hc
      split at h
      · rename_i hw
        subst hw
        refine ih (valid2_push hv ?_) h
        have := runChain2_sound F hv hc (eval a b m.lhs) (by simp [psi])
        rw [F.psi_norm]; exact this
      · cases h
    · cases h

end
end KBCheck
