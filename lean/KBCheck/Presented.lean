/-
The group  < a, b | a^3, a b a b⁻³ a⁻¹ b⁻¹ >  as a type, and its order.

Two words are identified when they are equal in every group with elements
a, b satisfying the two relators.  The classes form a group `PG4`, generated
by the classes of a and b, in which the relators hold, and every group with
two elements satisfying the relators receives a homomorphism from it
(`PG4.lift`).  That is the group defined by the presentation.

`card_PG4`: if the two checks succeed, there is a bijection between
`Fin 86184` and `PG4`.
-/
import KBCheck.Order
namespace KBCheck
open Grp

/-- Equal in every group satisfying the two relators. -/
def Rel4 (u v : Word) : Prop :=
  ∀ (G : Type) [Grp G] (a b : G), eval a b relA = 1 → eval a b relB = 1 →
    eval a b u = eval a b v

instance setoid4 : Setoid Word where
  r := Rel4
  iseqv := ⟨fun _ _ _ _ _ _ _ => rfl,
    fun h G _ a b hA hB => (h G a b hA hB).symm,
    fun h1 h2 G _ a b hA hB => (h1 G a b hA hB).trans (h2 G a b hA hB)⟩

/-- The group defined by the presentation. -/
def PG4 : Type := Quotient setoid4

namespace PG4

def mk (w : Word) : PG4 := Quotient.mk setoid4 w

theorem sound {u v : Word} (h : Rel4 u v) : mk u = mk v := Quotient.sound h
theorem exact {u v : Word} (h : mk u = mk v) : Rel4 u v := Quotient.exact h

def mul (x y : PG4) : PG4 :=
  Quotient.liftOn₂ x y (fun u v => mk (u ++ v)) (by
    intro u v u' v' hu hv
    apply sound
    intro G _ a b hA hB
    rw [eval_append, eval_append, hu G a b hA hB, hv G a b hA hB])

def inv (x : PG4) : PG4 :=
  Quotient.liftOn x (fun u => mk (invW u)) (by
    intro u u' hu
    apply sound
    intro G _ a b hA hB
    rw [eval_invW, eval_invW, hu G a b hA hB])

instance : Grp PG4 where
  mul := mul
  one := mk []
  inv := inv
  mul_assoc := by
    intro x y z
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    induction z using Quotient.inductionOn
    apply sound
    intro G _ a b _ _
    simp [eval_append, Grp.mul_assoc]
  one_mul := by
    intro x
    induction x using Quotient.inductionOn
    apply sound
    intro G _ a b _ _
    simp
  mul_one := by
    intro x
    induction x using Quotient.inductionOn
    apply sound
    intro G _ a b _ _
    simp
  inv_mul := by
    intro x
    induction x using Quotient.inductionOn
    apply sound
    intro G _ a b _ _
    simp [eval_append, eval_invW, eval, Grp.inv_mul]
  mul_inv := by
    intro x
    induction x using Quotient.inductionOn
    apply sound
    intro G _ a b _ _
    simp [eval_append, eval_invW, eval, Grp.mul_inv]

theorem mk_mul (u v : Word) : mk u * mk v = mk (u ++ v) := rfl
theorem mk_inv (u : Word) : (mk u)⁻¹ = mk (invW u) := rfl
theorem mk_one : (1 : PG4) = mk [] := rfl

/-- The generators. -/
def ga : PG4 := mk [0]
def gb : PG4 := mk [2]

theorem evalL_mk (c : Nat) : evalL ga gb c = mk [c] := by
  have h : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
  rcases h with h | h | h | h
  · simp only [evalL, h, ga]
    apply sound; intro G _ a b _ _; simp [eval, evalL, h]
  · simp only [evalL, h, ga, mk_inv]
    apply sound; intro G _ a b _ _; simp [eval, evalL, h, invW, invL]
  · simp only [evalL, h, gb]
    apply sound; intro G _ a b _ _; simp [eval, evalL, h]
  · simp only [evalL, h, gb, mk_inv]
    apply sound; intro G _ a b _ _; simp [eval, evalL, h, invW, invL]

/-- A word in the generators of `PG4` is the class of that word. -/
theorem eval_mk (w : Word) : eval ga gb w = mk w := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [eval, evalL_mk, ih, mk_mul]; rfl

theorem relA_holds : eval ga gb relA = 1 := by
  rw [eval_mk, mk_one]; apply sound; intro G _ a b hA _; rw [hA]; rfl

theorem relB_holds : eval ga gb relB = 1 := by
  rw [eval_mk, mk_one]; apply sound; intro G _ a b _ hB; rw [hB]; rfl

/-- The universal property: a group with two elements satisfying the relators
receives a map from `PG4` taking the class of a word to its value. -/
def lift {G : Type} [Grp G] (a b : G) (hA : eval a b relA = 1) (hB : eval a b relB = 1)
    (x : PG4) : G :=
  Quotient.liftOn x (fun u => eval a b u) (fun _ _ h => h G a b hA hB)

theorem lift_mk {G : Type} [Grp G] (a b : G) (hA : eval a b relA = 1) (hB : eval a b relB = 1)
    (w : Word) : lift a b hA hB (mk w) = eval a b w := rfl

theorem lift_mul {G : Type} [Grp G] (a b : G) (hA : eval a b relA = 1) (hB : eval a b relB = 1)
    (x y : PG4) : lift a b hA hB (x * y) = lift a b hA hB x * lift a b hA hB y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact eval_append a b _ _

end PG4

theorem dec_inRange (x : Nat) (h : x < 86184) : inRange (dec x) := by
  simp only [inRange, dec]
  omega

theorem dec_enc (s : St) (h : inRange s) : dec (enc s) = s := by
  obtain ⟨i, j, k⟩ := s
  simp only [inRange] at h
  simp only [dec, enc]
  have h1 : ((i * 18 + j) * 28 + k) / 504 = i := by omega
  have h2 : ((i * 18 + j) * 28 + k) / 28 % 18 = j := by omega
  have h3 : ((i * 18 + j) * 28 + k) % 28 = k := by omega
  rw [h1, h2, h3]

theorem enc_lt (s : St) (h : inRange s) : enc s < 86184 := by
  obtain ⟨i, j, k⟩ := s
  simp only [inRange] at h
  simp only [enc]
  omega

theorem dec_inj {x y : Nat} (h : dec x = dec y) : x = y := by
  simp only [dec, Prod.mk.injEq] at h
  omega

/-- **The group  < a, b | a^3, a b a b⁻³ a⁻¹ b⁻¹ >  has exactly 86184 elements.**
If `fullCheck` and `orderCheck` succeed, the map taking x < 86184 to the class
of the normal form with code x is a bijection onto `PG4`. -/
theorem card_PG4 (D : CosetData) (ms0 : List Lemma) (ms1 ms2 : List RLine) (comb : List Word)
    (O : OData) (ms : List Lemma)
    (hfull : fullCheck D ms0 ms1 ms2 comb = true) (hord : orderCheck O ms = true) :
    ∃ f : Fin 86184 → PG4, (∀ x y, f x = f y → x = y) ∧ (∀ g : PG4, ∃ x, f x = g) := by
  obtain ⟨hup, G, inst, a, b, hA, hB, hlow⟩ := order_86184 D ms0 ms1 ms2 comb O ms hfull hord
  refine ⟨fun x => PG4.mk (nfW O (dec x.val)), ?_, ?_⟩
  · intro x y h
    have h2 := PG4.exact h G a b hA hB
    have h3 := hlow _ _ (dec_inRange _ x.isLt) (dec_inRange _ y.isLt) h2
    exact Fin.ext (dec_inj h3)
  · intro g
    induction g using Quotient.inductionOn with
    | _ w =>
      obtain ⟨s, hs, he⟩ := hup PG4 PG4.ga PG4.gb PG4.relA_holds PG4.relB_holds w
      refine ⟨⟨enc s, enc_lt s hs⟩, ?_⟩
      show PG4.mk (nfW O (dec (enc s))) = PG4.mk w
      rw [dec_enc s hs, ← PG4.eval_mk, ← PG4.eval_mk w, he]

end KBCheck
