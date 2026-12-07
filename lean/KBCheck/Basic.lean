/-
A checker for derivations in a two-generator group presentation, with a proof
that an accepted derivation is valid in every group.

Letters: 0 = a, 1 = a⁻¹, 2 = b, 3 = b⁻¹.  A word is a list of letters.
A derivation is a list of lemmas.  Each lemma claims `lhs = rhs` and carries a
chain of steps that rewrites `lhs` into `rhs`.  A step either replaces an
occurrence of one side of an earlier lemma (or relator) by the other side, or
deletes / inserts a pair `c c⁻¹`.
No library beyond Lean core is used.
-/
namespace KBCheck

/-- A group, with exactly the axioms the proof needs. -/
class Grp (G : Type) extends Mul G, One G, Inv G where
  mul_assoc : ∀ x y z : G, x * y * z = x * (y * z)
  one_mul : ∀ x : G, 1 * x = x
  mul_one : ∀ x : G, x * 1 = x
  inv_mul : ∀ x : G, x⁻¹ * x = 1
  mul_inv : ∀ x : G, x * x⁻¹ = 1

abbrev Word := List Nat

section Eval
variable {G : Type} [Grp G] (a b : G)

/-- The group element of a letter (letters are read modulo 4). -/
def evalL (c : Nat) : G :=
  match c % 4 with
  | 0 => a
  | 1 => a⁻¹
  | 2 => b
  | _ => b⁻¹

/-- The group element of a word. -/
def eval : Word → G
  | [] => 1
  | c :: w => evalL a b c * eval w

theorem eval_append (u v : Word) : eval a b (u ++ v) = eval a b u * eval a b v := by
  induction u with
  | nil => simp [eval, Grp.one_mul]
  | cons c u ih => simp [eval, ih, Grp.mul_assoc]

end Eval

/-- The inverse letter. -/
def invL (c : Nat) : Nat := if c % 2 = 0 then c + 1 else c - 1

theorem evalL_pair {G : Type} [Grp G] (a b : G) (c : Nat) :
    evalL a b c * evalL a b (invL c) = 1 := by
  have h : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
  unfold invL
  split
  · rcases h with h | h | h | h
    · have h2 : (c + 1) % 4 = 1 := by omega
      simp [evalL, h, h2, Grp.mul_inv]
    · omega
    · have h2 : (c + 1) % 4 = 3 := by omega
      simp [evalL, h, h2, Grp.mul_inv]
    · omega
  · rcases h with h | h | h | h
    · omega
    · have h2 : (c - 1) % 4 = 0 := by omega
      simp [evalL, h, h2, Grp.inv_mul]
    · omega
    · have h2 : (c - 1) % 4 = 2 := by omega
      simp [evalL, h, h2, Grp.inv_mul]

theorem eval_pair {G : Type} [Grp G] (a b : G) (c : Nat) (_h : c < 4) :
    eval a b [c, invL c] = 1 := by
  simp [eval, Grp.mul_one, evalL_pair]

/-- Replace the occurrence of `l` at position `pos` of `w` by `r`. -/
def replaceAt (w : Word) (pos : Nat) (l r : Word) : Option Word :=
  if (w.drop pos).take l.length = l then
    some (w.take pos ++ (r ++ (w.drop pos).drop l.length))
  else none

theorem replaceAt_sound {G : Type} [Grp G] (a b : G) {w w' l r : Word} {pos : Nat}
    (hlr : eval a b l = eval a b r) (h : replaceAt w pos l r = some w') :
    eval a b w = eval a b w' := by
  unfold replaceAt at h
  split at h
  · rename_i hm
    injection h with h
    subst h
    have e1 : w = w.take pos ++ ((w.drop pos).take l.length ++ (w.drop pos).drop l.length) := by
      rw [List.take_append_drop, List.take_append_drop]
    rw [hm] at e1
    conv => lhs; rw [e1]
    simp [eval_append, hlr]
  · cases h

inductive Step where
  /-- use lemma `idx` at `pos`; `rev` = replace its right side by its left side -/
  | rw (idx : Nat) (rev : Bool) (pos : Nat)
  /-- delete `c c⁻¹` at `pos` -/
  | del (pos : Nat) (c : Nat)
  /-- insert `c c⁻¹` at `pos` -/
  | ins (pos : Nat) (c : Nat)

abbrev Table := Array (Word × Word)

def applyStep (tbl : Table) (w : Word) : Step → Option Word
  | .rw idx rev pos =>
    match tbl[idx]? with
    | some (l, r) => if rev then replaceAt w pos r l else replaceAt w pos l r
    | none => none
  | .del pos c => if c < 4 then replaceAt w pos [c, invL c] [] else none
  | .ins pos c => if c < 4 then replaceAt w pos [] [c, invL c] else none

/-- Every entry of the table is a true equation. -/
def Valid {G : Type} [Grp G] (a b : G) (tbl : Table) : Prop :=
  ∀ (i : Nat) (l r : Word), tbl[i]? = some (l, r) → eval a b l = eval a b r

theorem applyStep_sound {G : Type} [Grp G] (a b : G) {tbl : Table} (hv : Valid a b tbl)
    {w w' : Word} {s : Step} (h : applyStep tbl w s = some w') : eval a b w = eval a b w' := by
  cases s with
  | rw idx rev pos =>
    simp only [applyStep] at h
    split at h
    · rename_i l r hl
      have e := hv idx l r hl
      split at h
      · exact replaceAt_sound a b e.symm h
      · exact replaceAt_sound a b e h
    · cases h
  | del pos c =>
    simp only [applyStep] at h
    split at h
    · rename_i hc
      exact replaceAt_sound a b (by rw [eval_pair a b c hc]; rfl) h
    · cases h
  | ins pos c =>
    simp only [applyStep] at h
    split at h
    · rename_i hc
      exact replaceAt_sound a b (by rw [eval_pair a b c hc]; rfl) h
    · cases h

/-- Run a chain of steps. -/
def runChain (tbl : Table) : Word → List Step → Option Word
  | w, [] => some w
  | w, s :: ss =>
    match applyStep tbl w s with
    | some w' => runChain tbl w' ss
    | none => none

theorem runChain_sound {G : Type} [Grp G] (a b : G) {tbl : Table} (hv : Valid a b tbl) :
    ∀ {ss : List Step} {w w' : Word}, runChain tbl w ss = some w' → eval a b w = eval a b w' := by
  intro ss
  induction ss with
  | nil => intro w w' h; simp [runChain] at h; rw [h]
  | cons s ss ih =>
    intro w w' h
    simp only [runChain] at h
    split at h
    · rename_i w1 h1
      exact (applyStep_sound a b hv h1).trans (ih h)
    · cases h

structure Lemma where
  lhs : Word
  rhs : Word
  steps : List Step

theorem valid_push {G : Type} [Grp G] (a b : G) {tbl : Table} (hv : Valid a b tbl)
    {l r : Word} (h : eval a b l = eval a b r) : Valid a b (tbl.push (l, r)) := by
  intro i l' r' hi
  rw [Array.getElem?_push] at hi
  split at hi
  · injection hi with hi
    injection hi with h1 h2
    subst h1; subst h2; exact h
  · exact hv i l' r' hi

/-- Check the lemmas in order, adding each to the table. -/
def process (tbl : Table) : List Lemma → Option Table
  | [] => some tbl
  | m :: ms =>
    if runChain tbl m.lhs m.steps = some m.rhs then process (tbl.push (m.lhs, m.rhs)) ms
    else none

theorem process_sound {G : Type} [Grp G] (a b : G) :
    ∀ {ms : List Lemma} {tbl tbl' : Table}, Valid a b tbl → process tbl ms = some tbl' →
      Valid a b tbl' := by
  intro ms
  induction ms with
  | nil => intro tbl tbl' hv h; simp [process] at h; rw [← h]; exact hv
  | cons m ms ih =>
    intro tbl tbl' hv h
    simp only [process] at h
    split at h
    · rename_i hc
      exact ih (valid_push a b hv (runChain_sound a b hv hc)) h
    · cases h

/-- The table that holds just the relators, each as `r = 1`. -/
def initTable (rels : List Word) : Table := (rels.map fun r => (r, ([] : Word))).toArray

theorem valid_init {G : Type} [Grp G] (a b : G) (rels : List Word)
    (h : ∀ r ∈ rels, eval a b r = 1) : Valid a b (initTable rels) := by
  intro i l r hi
  simp only [initTable, List.getElem?_toArray, List.getElem?_map] at hi
  cases hr : rels[i]? with
  | none => simp [hr] at hi
  | some x =>
    simp [hr] at hi
    obtain ⟨h1, h2⟩ := hi
    subst h1; subst h2
    have := h x (List.mem_of_getElem? hr)
    simpa [eval] using this

/-- The whole check: all lemmas are accepted and the last one says `goal = 1`. -/
def check (rels : List Word) (ms : List Lemma) (goal : Word) : Bool :=
  match process (initTable rels) ms with
  | some tbl => tbl.back? == some (goal, [])
  | none => false

/-- **Soundness.**  If the check succeeds then `goal = 1` in every group generated
by two elements that satisfy the relators. -/
theorem check_sound (rels : List Word) (ms : List Lemma) (goal : Word)
    (h : check rels ms goal = true) :
    ∀ (G : Type) [Grp G] (a b : G), (∀ r ∈ rels, eval a b r = 1) → eval a b goal = 1 := by
  intro G _ a b hr
  unfold check at h
  split at h
  · rename_i tbl hp
    have hv := process_sound a b (valid_init a b rels hr) hp
    have hb : tbl.back? = some (goal, []) := by simpa using h
    have := hv (tbl.size - 1) goal [] (by simpa [Array.back?] using hb)
    simpa [eval] using this
  · cases h

end KBCheck
