/-
Elementary group identities and inverse words.
-/
import KBCheck.Basic
namespace KBCheck
namespace Grp
variable {G : Type} [Grp G]

theorem inv_mul_cancel_left (x y : G) : x⁻¹ * (x * y) = y := by
  rw [← mul_assoc, inv_mul, one_mul]
theorem mul_inv_cancel_left (x y : G) : x * (x⁻¹ * y) = y := by
  rw [← mul_assoc, mul_inv, one_mul]
theorem mul_left_cancel {x y z : G} (h : x * y = x * z) : y = z := by
  have := congrArg (fun w => x⁻¹ * w) h
  simpa [inv_mul_cancel_left] using this
theorem mul_right_cancel {x y z : G} (h : y * x = z * x) : y = z := by
  have := congrArg (fun w => w * x⁻¹) h
  simpa [mul_assoc, mul_inv, mul_one] using this
theorem inv_eq_of_mul_eq_one {x y : G} (h : x * y = 1) : x⁻¹ = y := by
  have := congrArg (fun w => x⁻¹ * w) h
  simpa [inv_mul_cancel_left, mul_one] using this.symm
theorem inv_inv (x : G) : x⁻¹⁻¹ = x := inv_eq_of_mul_eq_one (inv_mul x)
theorem inv_one : (1 : G)⁻¹ = 1 := inv_eq_of_mul_eq_one (one_mul 1)
theorem mul_inv_rev (x y : G) : (x * y)⁻¹ = y⁻¹ * x⁻¹ := by
  apply inv_eq_of_mul_eq_one
  simp [mul_assoc, mul_inv_cancel_left, mul_inv]
end Grp

open Grp
attribute [local simp] Grp.mul_assoc Grp.one_mul Grp.mul_one Grp.inv_mul Grp.mul_inv
  Grp.inv_mul_cancel_left Grp.mul_inv_cancel_left Grp.inv_inv Grp.inv_one Grp.mul_inv_rev

/-- The inverse word. -/
def invW (w : Word) : Word := (w.reverse).map invL

section
variable {G : Type} [Grp G] (a b : G)

theorem evalL_invL (c : Nat) : evalL a b (invL c) = (evalL a b c)⁻¹ :=
  (inv_eq_of_mul_eq_one (evalL_pair a b c)).symm

theorem eval_invW (w : Word) : eval a b (invW w) = (eval a b w)⁻¹ := by
  induction w with
  | nil => simp [invW, eval]
  | cons c w ih =>
    have : invW (c :: w) = invW w ++ [invL c] := by simp [invW]
    rw [this, eval_append, ih]
    simp [eval, evalL_invL]

theorem eval_singleton (c : Nat) : eval a b [c] = evalL a b c := by simp [eval]

theorem evalL_mod (c : Nat) : evalL a b (c % 4) = evalL a b c := by
  simp [evalL]
end
end KBCheck
