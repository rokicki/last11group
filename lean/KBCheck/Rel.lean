/-
A checker for relator lists.

Each line claims that a word C is a consequence of two earlier relators A, B
(each possibly inverted) and a word U:   C is  A U B U⁻¹  after free
cancellation, read cyclically.  The checker finds a word g with
    g C g⁻¹ = A U B U⁻¹   (as freely reduced words)
and accepts if that equation of words holds.  As in `Track.lean`, every
relator W carries a list L with  W = t_{L_1} t_{L_2} ...  in the group, so that
derivations which use z^171 as a relator can be replayed without it.
-/
import KBCheck.Track
namespace KBCheck
open Grp
attribute [local simp] Grp.mul_assoc Grp.one_mul Grp.mul_one Grp.inv_mul Grp.mul_inv
  Grp.inv_mul_cancel_left Grp.mul_inv_cancel_left Grp.inv_inv Grp.inv_one Grp.mul_inv_rev

/-- Free reduction; the first argument is the reduced prefix, reversed. -/
def frAux : Word → Word → Word
  | st, [] => st.reverse
  | [], c :: w => frAux [c] w
  | d :: st, c :: w => if c = invL d then frAux st w else frAux (c :: d :: st) w

def fr (w : Word) : Word := frAux [] w

theorem frAux_sound {G : Type} [Grp G] (a b : G) :
    ∀ (w st : Word), eval a b (frAux st w) = eval a b st.reverse * eval a b w := by
  intro w
  induction w with
  | nil => intro st; simp [frAux, eval]
  | cons c w ih =>
    intro st
    cases st with
    | nil => simp [frAux, ih, eval]
    | cons d st =>
      simp only [frAux]
      split
      · rename_i h
        subst h
        rw [ih]
        simp [eval_append, eval, evalL_invL]
      · rw [ih]
        simp [eval_append, eval]

theorem fr_sound {G : Type} [Grp G] (a b : G) (w : Word) : eval a b (fr w) = eval a b w := by
  simp [fr, frAux_sound, eval]

/-! The search for the conjugating word.  Nothing is proved about it: whatever
it returns is tested by the checker. -/

/-- How many letters cancel between the two ends of `x`. -/
def stripCount (x : Array Nat) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i =>
    if i + 1 + i < x.size ∧ x[i]! = invL x[x.size - 1 - i]! then stripCount x f (i + 1) else i

/-- The first `k` such that `c` is a prefix of `l` with `k` letters dropped. -/
def findRot (c : Word) : Nat → Word → Nat → Nat
  | 0, _, k => k
  | f + 1, l, k => if c.isPrefixOf l then k else findRot c f l.tail (k + 1)

def findConj (x c : Word) : Word :=
  let s := stripCount x.toArray x.length 0
  let p := (x.drop s).take (x.length - 2 * s)
  let k := findRot c p.length (p ++ p) 0
  x.take s ++ p.take k

/-- One line of a relator list. `sa`, `sb`: use the inverse of the parent. -/
structure RLine where
  word : Word
  sa : Bool
  ia : Nat
  sb : Bool
  ib : Nat
  u : Word

abbrev Table3 := Array (Word × List Nat)

def getRel (tbl : Table3) (s : Bool) (i : Nat) : Option (Word × List Nat) :=
  match tbl[i]? with
  | some (W, L) => if s then some (invW W, invList L) else some (W, L)
  | none => none

def stepRel (D : CosetData) (tbl : Table3) (ln : RLine) : Option (List Nat) :=
  match getRel tbl ln.sa ln.ia with
  | none => none
  | some (A, LA) =>
    match getRel tbl ln.sb ln.ib with
    | none => none
    | some (B, LB) =>
      if fr (findConj (fr (A ++ (ln.u ++ (B ++ invW ln.u)))) ln.word ++
              (ln.word ++ invW (findConj (fr (A ++ (ln.u ++ (B ++ invW ln.u)))) ln.word)))
          = fr (A ++ (ln.u ++ (B ++ invW ln.u))) then
        some (norm ((LA ++ LB.map (D.mv (invW ln.u))).map
          (D.mv (findConj (fr (A ++ (ln.u ++ (B ++ invW ln.u)))) ln.word))))
      else none

def processR (D : CosetData) (tbl : Table3) : List RLine → Option Table3
  | [] => some tbl
  | ln :: ms =>
    match stepRel D tbl ln with
    | some L => processR D (tbl.push (ln.word, L)) ms
    | none => none

section
variable {G : Type} [Grp G] (a b : G) (D : CosetData)

/-- Every relator in the table equals the product of conjugates of t it carries. -/
def Valid3 (tbl : Table3) : Prop :=
  ∀ (i : Nat) (W : Word) (L : List Nat), tbl[i]? = some (W, L) → eval a b W = psi a b D L

variable {a b D}

theorem getRel_sound (F : Facts a b D) {tbl : Table3} (hv : Valid3 a b D tbl)
    {s : Bool} {i : Nat} {W : Word} {L : List Nat} (h : getRel tbl s i = some (W, L)) :
    eval a b W = psi a b D L := by
  unfold getRel at h
  split at h
  · rename_i W0 L0 h0
    have e := hv i W0 L0 h0
    split at h
    · injection h with h; injection h with h1 h2
      subst h1; subst h2
      rw [eval_invW, F.psi_invList, e]
    · injection h with h; injection h with h1 h2
      subst h1; subst h2
      exact e
  · cases h

theorem conj_eq {g c x : G} (h : g * (c * g⁻¹) = x) : c = g⁻¹ * (x * g) := by
  rw [← h]; simp

theorem stepRel_sound (F : Facts a b D) {tbl : Table3} (hv : Valid3 a b D tbl)
    {ln : RLine} {L : List Nat} (h : stepRel D tbl ln = some L) :
    eval a b ln.word = psi a b D L := by
  unfold stepRel at h
  split at h
  · cases h
  · rename_i A LA hA
    split at h
    · cases h
    · rename_i B LB hB
      split at h
      · rename_i hc
        injection h with h
        subst h
        have eA := getRel_sound F hv hA
        have eB := getRel_sound F hv hB
        have e := congrArg (eval a b) hc
        rw [fr_sound, fr_sound] at e
        simp only [eval_append, eval_invW] at e
        rw [F.psi_norm, F.psi_map, psi_append, F.psi_map, eval_invW, ← eA, ← eB]
        rw [conj_eq e]
        simp
      · cases h

theorem valid3_push {tbl : Table3} (hv : Valid3 a b D tbl) {W : Word} {L : List Nat}
    (h : eval a b W = psi a b D L) : Valid3 a b D (tbl.push (W, L)) := by
  intro i W' L' hi
  rw [Array.getElem?_push] at hi
  split at hi
  · injection hi with hi
    injection hi with h1 h2
    subst h1; subst h2; exact h
  · exact hv i W' L' hi

theorem processR_sound (F : Facts a b D) :
    ∀ {ms : List RLine} {tbl tbl' : Table3}, Valid3 a b D tbl → processR D tbl ms = some tbl' →
      Valid3 a b D tbl' := by
  intro ms
  induction ms with
  | nil => intro tbl tbl' hv h; simp [processR] at h; rw [← h]; exact hv
  | cons ln ms ih =>
    intro tbl tbl' hv h
    simp only [processR] at h
    split at h
    · rename_i L hc
      exact ih (valid3_push hv (stepRel_sound F hv hc)) h
    · cases h

theorem valid3_init (rels : List (Word × List Nat))
    (h : ∀ p ∈ rels, eval a b p.1 = psi a b D p.2) : Valid3 a b D rels.toArray := by
  intro i W L hi
  simp only [List.getElem?_toArray] at hi
  have := h (W, L) (List.mem_of_getElem? hi)
  simpa using this

def lastVec3 (tbl : Table3) (goal : Word) : Option (List Nat) :=
  match tbl.back? with
  | some (W, L) => if W = goal then some L else none
  | none => none

theorem lastVec3_sound {tbl : Table3} (hv : Valid3 a b D tbl) {goal : Word} {L : List Nat}
    (h : lastVec3 tbl goal = some L) : eval a b goal = psi a b D L := by
  unfold lastVec3 at h
  split at h
  · rename_i W L' hb
    split at h
    · rename_i hc
      injection h with h
      subst h; subst hc
      exact hv (tbl.size - 1) W L' (by simpa [Array.back?] using hb)
    · cases h
  · cases h

end
end KBCheck
