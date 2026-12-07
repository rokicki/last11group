/-
The conjugates of t = z^171.

Given a table (coset representatives r_i and a transition function) such that
every word  r_i c r_j⁻¹  (j = next(i,c)) commutes with t, the conjugates of t
by words are the finitely many elements  t_i = r_i⁻¹ t r_i ;  if moreover the
words  r_k⁻¹ t r_k  trace a closed path from 0, the t_i commute with each other.
-/
import KBCheck.Group
namespace KBCheck
open Grp
attribute [local simp] Grp.mul_assoc Grp.one_mul Grp.mul_one Grp.inv_mul Grp.mul_inv
  Grp.inv_mul_cancel_left Grp.mul_inv_cancel_left Grp.inv_inv Grp.inv_one Grp.mul_inv_rev

structure CosetData where
  reps : Array Word
  nxt : Array (Array Nat)

namespace CosetData
variable (D : CosetData)
def n : Nat := D.reps.size
def rep (i : Nat) : Word := D.reps.getD i []
def nx (i c : Nat) : Nat := (D.nxt.getD i #[]).getD (c % 4) 0
def trace : Nat → Word → Nat
  | i, [] => i
  | i, c :: u => trace (D.nx i c) u
theorem trace_append (i : Nat) (u v : Word) : D.trace i (u ++ v) = D.trace (D.trace i u) v := by
  induction u generalizing i with
  | nil => rfl
  | cons c u ih => simp [trace, ih]
end CosetData

/-- z^171 as a word, z = b a b⁻¹ a⁻¹. -/
def tW : Word := (List.replicate 171 [2, 0, 3, 1]).flatten

def schreier (D : CosetData) (i c : Nat) : Word :=
  D.rep i ++ ([c % 4] ++ invW (D.rep (D.nx i c)))

/-- The word  y t y⁻¹ t⁻¹. -/
def commW (y : Word) : Word := y ++ (tW ++ (invW y ++ invW tW))

section
variable {G : Type} [Grp G] (a b : G) (D : CosetData)

/-- What the certificates for G establish about the table. -/
structure Facts : Prop where
  rep0 : D.rep 0 = []
  npos : 0 < D.n
  nx_lt : ∀ i c, i < D.n → D.nx i c < D.n
  comm : ∀ i c, i < D.n → eval a b (commW (schreier D i c)) = 1
  loop : ∀ k, k < D.n → D.trace 0 (invW (D.rep k) ++ (tW ++ D.rep k)) = 0
  cube : eval a b (tW ++ (tW ++ tW)) = 1

/-- t_i = r_i⁻¹ t r_i -/
def tc (i : Nat) : G := (eval a b (D.rep i))⁻¹ * (eval a b tW * eval a b (D.rep i))

variable {a b D}

theorem comm_of_commW {y : Word} (h : eval a b (commW y) = 1) :
    eval a b y * eval a b tW = eval a b tW * eval a b y := by
  simp only [commW, eval_append, eval_invW] at h
  have h2 := congrArg (fun w => w * (eval a b tW * eval a b y)) h
  simpa using h2

theorem Facts.trace_lt (F : Facts a b D) : ∀ (u : Word) (i : Nat), i < D.n → D.trace i u < D.n := by
  intro u
  induction u with
  | nil => intro i h; exact h
  | cons c u ih => intro i h; exact ih _ (F.nx_lt i c h)

theorem Facts.dec (F : Facts a b D) : ∀ (u : Word) (i : Nat), i < D.n →
    ∃ s : G, s * eval a b tW = eval a b tW * s ∧
      eval a b (D.rep i) * eval a b u = s * eval a b (D.rep (D.trace i u)) := by
  intro u
  induction u with
  | nil => intro i _; exact ⟨1, by simp, by simp [eval, CosetData.trace]⟩
  | cons c u ih =>
    intro i hi
    obtain ⟨s, hs, he⟩ := ih (D.nx i c) (F.nx_lt i c hi)
    have hy := comm_of_commW (F.comm i c hi)
    have ey : eval a b (D.rep i) * evalL a b c =
        eval a b (schreier D i c) * eval a b (D.rep (D.nx i c)) := by
      simp [schreier, eval_append, eval, eval_invW, evalL_mod]
    refine ⟨eval a b (schreier D i c) * s, ?_, ?_⟩
    · calc eval a b (schreier D i c) * s * eval a b tW
          = eval a b (schreier D i c) * (s * eval a b tW) := by simp
        _ = eval a b (schreier D i c) * (eval a b tW * s) := by rw [hs]
        _ = (eval a b (schreier D i c) * eval a b tW) * s := by simp
        _ = (eval a b tW * eval a b (schreier D i c)) * s := by rw [hy]
        _ = eval a b tW * (eval a b (schreier D i c) * s) := by simp
    · calc eval a b (D.rep i) * eval a b (c :: u)
          = (eval a b (D.rep i) * evalL a b c) * eval a b u := by simp [eval]
        _ = eval a b (schreier D i c) * (eval a b (D.rep (D.nx i c)) * eval a b u) := by
            rw [ey]; simp
        _ = eval a b (schreier D i c) * s * eval a b (D.rep (D.trace i (c :: u))) := by
            rw [he]; simp [CosetData.trace]

theorem conj_of_comm {s t r : G} (h : s * t = t * s) : (s * r)⁻¹ * (t * (s * r)) = r⁻¹ * (t * r) := by
  have : s⁻¹ * (t * s) = t := by rw [← h]; simp
  calc (s * r)⁻¹ * (t * (s * r)) = r⁻¹ * ((s⁻¹ * (t * s)) * r) := by simp
    _ = r⁻¹ * (t * r) := by rw [this]

/-- Conjugating t_i by a word gives t_j, j the end of the path. -/
theorem Facts.conj (F : Facts a b D) (u : Word) (i : Nat) (hi : i < D.n) :
    (eval a b u)⁻¹ * (tc a b D i * eval a b u) = tc a b D (D.trace i u) := by
  obtain ⟨s, hs, he⟩ := F.dec u i hi
  have := conj_of_comm (r := eval a b (D.rep (D.trace i u))) hs
  rw [← he] at this
  rw [tc, tc, ← this]
  simp

theorem Facts.tc_zero (F : Facts a b D) : tc a b D 0 = eval a b tW := by
  simp [tc, F.rep0, eval]

theorem Facts.tc_comm_t (F : Facts a b D) (k : Nat) (hk : k < D.n) :
    tc a b D k * eval a b tW = eval a b tW * tc a b D k := by
  obtain ⟨s, hs, he⟩ := F.dec (invW (D.rep k) ++ (tW ++ D.rep k)) 0 F.npos
  rw [F.loop k hk, F.rep0] at he
  have : tc a b D k = s := by
    simpa [tc, eval, eval_append, eval_invW] using he
  rw [this]; exact hs

theorem Facts.tc_comm (F : Facts a b D) (i j : Nat) (hj : j < D.n) :
    tc a b D i * tc a b D j = tc a b D j * tc a b D i := by
  have h := F.conj (invW (D.rep i)) j hj
  have hk := F.tc_comm_t (D.trace j (invW (D.rep i))) (F.trace_lt _ _ hj)
  rw [← h] at hk
  rw [eval_invW] at hk
  simp only [Grp.inv_inv] at hk
  -- hk : r (t_j r⁻¹) t = t (r (t_j r⁻¹))
  have e1 : tc a b D i * tc a b D j =
      (eval a b (D.rep i))⁻¹ * ((eval a b tW * (eval a b (D.rep i) * (tc a b D j * (eval a b (D.rep i))⁻¹))) * eval a b (D.rep i)) := by
    simp [tc]
  have e2 : tc a b D j * tc a b D i =
      (eval a b (D.rep i))⁻¹ * (((eval a b (D.rep i) * (tc a b D j * (eval a b (D.rep i))⁻¹)) * eval a b tW) * eval a b (D.rep i)) := by
    simp [tc]
  rw [e1, e2, hk]

theorem Facts.tc_cube (F : Facts a b D) (i : Nat) :
    tc a b D i * (tc a b D i * tc a b D i) = 1 := by
  have h := F.cube
  simp only [eval_append] at h
  have : tc a b D i * (tc a b D i * tc a b D i) =
      (eval a b (D.rep i))⁻¹ * ((eval a b tW * (eval a b tW * eval a b tW)) * eval a b (D.rep i)) := by
    simp [tc]
  rw [this, h]; simp

end
end KBCheck
