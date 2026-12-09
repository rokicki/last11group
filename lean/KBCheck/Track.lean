/-
Lists of conjugates of t = z^171.  A list L of indices stands for the product
t_{L_1} t_{L_2} ...; because the t_i commute and have order 3, lists can be
sorted and reduced, inverted, and conjugated by words.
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

end KBCheck
