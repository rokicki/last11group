/-
The order of the group.

With z = b a⁻¹ b⁻¹ a and g = a⁻¹ b⁻¹ a⁻¹ b³, and r_0, ..., r_27 the words of the
coset table, every element of a group satisfying the three relators
a^3, a b a b⁻³ a⁻¹ b⁻¹, R22 is of the form

      z^i g^j r_k        (i < 171, j < 18, k < 28),

and there is a group satisfying them in which these 171 * 18 * 28 = 86184
elements are different.  The first statement needs  z^171 = 1,  g^18 = 1,
g z g⁻¹ = z^158  and, for every k and letter c,  r_k c = z^e g^f r_k'  ; these
are read off a certificate.  The second is shown by letting the letters act on
the 86184 triples.
-/
import KBCheck.Full
namespace KBCheck
open Grp
attribute [local simp] Grp.mul_assoc Grp.one_mul Grp.mul_one Grp.inv_mul Grp.mul_inv
  Grp.inv_mul_cancel_left Grp.mul_inv_cancel_left Grp.inv_inv Grp.inv_one Grp.mul_inv_rev

/-! ### Powers -/
section Pow
variable {G : Type} [Grp G]

def npow (x : G) : Nat → G
  | 0 => 1
  | n + 1 => x * npow x n

theorem npow_add (x : G) (m n : Nat) : npow x (m + n) = npow x m * npow x n := by
  induction m with
  | zero => simp [npow]
  | succ m ih => rw [Nat.succ_add]; simp [npow, ih]

theorem npow_succ' (x : G) (n : Nat) : npow x (n + 1) = npow x n * x := by
  have := npow_add x n 1
  simpa [npow] using this

theorem npow_mul_one (x : G) (n : Nat) (h : npow x n = 1) (q : Nat) : npow x (n * q) = 1 := by
  induction q with
  | zero => simp [npow]
  | succ q ih => rw [Nat.mul_succ, npow_add, ih, h]; simp

theorem npow_mod (x : G) (n : Nat) (h : npow x n = 1) (k : Nat) :
    npow x (k % n) = npow x k := by
  have e : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
  have : npow x k = npow x (n * (k / n)) * npow x (k % n) := by
    rw [← npow_add, ← e]
  rw [this, npow_mul_one x n h]; simp

theorem npow_inv (x : G) (n : Nat) : npow x⁻¹ n = (npow x n)⁻¹ := by
  induction n with
  | zero => simp [npow]
  | succ n ih => rw [npow_succ' x n]; simp [npow, ih]

/-- If g z = z^m g then g z^e = z^(m e) g. -/
theorem conj1 {g z : G} {m : Nat} (h : g * z = npow z m * g) (e : Nat) :
    g * npow z e = npow z (m * e) * g := by
  induction e with
  | zero => simp [npow]
  | succ e ih =>
    have e1 : m * (e + 1) = m + m * e := by rw [Nat.mul_succ, Nat.add_comm]
    calc g * npow z (e + 1) = (g * z) * npow z e := by simp [npow]
      _ = npow z m * (g * npow z e) := by rw [h]; simp
      _ = npow z m * (npow z (m * e) * g) := by rw [ih]
      _ = npow z (m * (e + 1)) * g := by rw [e1, npow_add]; simp

/-- If g z = z^m g then g^j z^e = z^(e m^j) g^j. -/
theorem conjp {g z : G} {m : Nat} (h : g * z = npow z m * g) (j e : Nat) :
    npow g j * npow z e = npow z (e * m ^ j) * npow g j := by
  induction j with
  | zero => simp [npow]
  | succ j ih =>
    have e1 : m * (e * m ^ j) = e * m ^ (j + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm m, Nat.mul_assoc]
    calc npow g (j + 1) * npow z e = g * (npow g j * npow z e) := by simp [npow]
      _ = g * (npow z (e * m ^ j) * npow g j) := by rw [ih]
      _ = (g * npow z (e * m ^ j)) * npow g j := by simp
      _ = (npow z (m * (e * m ^ j)) * g) * npow g j := by rw [conj1 h]
      _ = npow z (e * m ^ (j + 1)) * npow g (j + 1) := by rw [e1]; simp [npow]

end Pow

/-! ### Words for powers -/

def repW (w : Word) : Nat → Word
  | 0 => []
  | n + 1 => w ++ repW w n

theorem flatten_replicate (w : Word) (n : Nat) : (List.replicate n w).flatten = repW w n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, repW, ih]

/-- w^e, written with the shorter of w^e and (w⁻¹)^(n-e). -/
def sgW (w : Word) (n e : Nat) : Word :=
  if 2 * e ≤ n then repW w e else repW (invW w) (n - e)

section
variable {G : Type} [Grp G] (a b : G)

theorem eval_repW (w : Word) (n : Nat) : eval a b (repW w n) = npow (eval a b w) n := by
  induction n with
  | zero => simp [repW, eval, npow]
  | succ n ih => simp [repW, eval_append, npow, ih]

theorem eval_sgW (w : Word) (n e : Nat) (h : npow (eval a b w) n = 1) (he : e ≤ n) :
    eval a b (sgW w n e) = npow (eval a b w) e := by
  unfold sgW
  split
  · exact eval_repW a b w e
  · rw [eval_repW, eval_invW, npow_inv]
    apply inv_eq_of_mul_eq_one
    rw [← npow_add]
    have : n - e + e = n := by omega
    rw [this, h]
end

/-! ### The data and what the certificate says about them -/

def zW : Word := [2, 1, 3, 0]
def gW : Word := [1, 3, 1, 2, 2, 2]

structure OData where
  D : CosetData
  ex : Array (Array (Nat × Nat))

namespace OData
variable (O : OData)
def e (k c : Nat) : Nat := ((O.ex.getD k #[]).getD (c % 4) (0, 0)).1 % 171
def f (k c : Nat) : Nat := ((O.ex.getD k #[]).getD (c % 4) (0, 0)).2 % 18
theorem e_lt (k c : Nat) : O.e k c < 171 := Nat.mod_lt _ (by decide)
theorem f_lt (k c : Nat) : O.f k c < 18 := Nat.mod_lt _ (by decide)
theorem e_mod (k c : Nat) : O.e k (c % 4) = O.e k c := by simp [e]
theorem f_mod (k c : Nat) : O.f k (c % 4) = O.f k c := by simp [f]
end OData

/-- The word  r_k c r_k'⁻¹ g^(-f) z^(-e). -/
def sWord (O : OData) (k c : Nat) : Word :=
  O.D.rep k ++ ([c % 4] ++ (invW (O.D.rep (O.D.nx k c)) ++
    (invW (sgW gW 18 (O.f k c)) ++ invW (sgW zW 171 (O.e k c)))))

/-- The word  g z g⁻¹ z^(-158). -/
def gzW : Word := gW ++ (zW ++ (invW gW ++ invW (sgW zW 171 158)))

def isOne (tbl : Table) (w : Word) : Bool := fr w == [] || hasGoal tbl w

theorem isOne_sound {G : Type} [Grp G] {a b : G} {tbl : Table} (hv : Valid a b tbl) {w : Word}
    (h : isOne tbl w = true) : eval a b w = 1 := by
  simp only [isOne, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rw [← fr_sound, h]; rfl
  · exact hasGoal_sound hv h

def oTableOK (O : OData) (tbl : Table) : Bool :=
  (O.D.rep 0 == []) &&
  ((List.range 28).all fun k => (List.range 4).all fun c =>
      decide (O.D.nx k c < 28) && isOne tbl (sWord O k c)) &&
  isOne tbl tW && isOne tbl (repW gW 18) && isOne tbl gzW

section
variable {G : Type} [Grp G] (a b : G) (O : OData)

structure OFacts : Prop where
  rep0 : O.D.rep 0 = []
  nx_lt : ∀ k c, k < 28 → O.D.nx k c < 28
  z171 : npow (eval a b zW) 171 = 1
  g18 : npow (eval a b gW) 18 = 1
  gz : eval a b gW * eval a b zW = npow (eval a b zW) 158 * eval a b gW
  sch : ∀ k c, k < 28 → eval a b (O.D.rep k) * evalL a b c =
    npow (eval a b zW) (O.e k c) * (npow (eval a b gW) (O.f k c) * eval a b (O.D.rep (O.D.nx k c)))

variable {a b O}

theorem solve4 {x c y q p : G} (h : x * (c * (y⁻¹ * (q⁻¹ * p⁻¹))) = 1) : x * c = p * (q * y) := by
  have h2 := congrArg (fun w => w * (p * (q * y))) h
  simpa using h2

theorem solve3 {x c p : G} (h : x * (c * (x⁻¹ * p⁻¹)) = 1) : x * c = p * x := by
  have h2 := congrArg (fun w => w * (p * x)) h
  simpa using h2

theorem oTableOK_facts {tbl : Table} (hv : Valid a b tbl) (h : oTableOK O tbl = true) :
    OFacts a b O := by
  simp only [oTableOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h0, hs⟩, hz⟩, hg⟩, hgz⟩ := h
  have c4 : ∀ c : Nat, c % 4 < 4 := fun c => Nat.mod_lt _ (by decide)
  have z171 : npow (eval a b zW) 171 = 1 := by
    have := isOne_sound hv hz
    rw [tW, flatten_replicate, eval_repW] at this
    exact this
  have g18 : npow (eval a b gW) 18 = 1 := by
    have := isOne_sound hv hg
    rwa [eval_repW] at this
  exact {
    rep0 := h0
    nx_lt := fun k c hk => by
      have := (hs k hk (c % 4) (c4 c)).1
      rwa [nx_mod] at this
    z171 := z171
    g18 := g18
    gz := by
      have := isOne_sound hv hgz
      simp only [gzW, eval_append, eval_invW] at this
      rw [eval_sgW a b zW 171 158 z171 (by decide)] at this
      exact solve3 this
    sch := fun k c hk => by
      have := isOne_sound hv (hs k hk (c % 4) (c4 c)).2
      simp only [sWord, eval_append, eval_invW, Nat.mod_mod, nx_mod, OData.e_mod, OData.f_mod] at this
      rw [eval_sgW a b zW 171 _ z171 (Nat.le_of_lt (O.e_lt k c)),
        eval_sgW a b gW 18 _ g18 (Nat.le_of_lt (O.f_lt k c))] at this
      rw [eval_singleton, evalL_mod] at this
      exact solve4 this }
end

/-! ### The normal form -/

abbrev St := Nat × Nat × Nat

def stp (O : OData) (s : St) (c : Nat) : St :=
  ((s.1 + O.e s.2.2 c * 158 ^ s.2.1) % 171, (s.2.1 + O.f s.2.2 c) % 18, O.D.nx s.2.2 c)

def runS (O : OData) : St → Word → St
  | s, [] => s
  | s, c :: w => runS O (stp O s c) w

def nfW (O : OData) (s : St) : Word := repW zW s.1 ++ (repW gW s.2.1 ++ O.D.rep s.2.2)

def inRange (s : St) : Prop := s.1 < 171 ∧ s.2.1 < 18 ∧ s.2.2 < 28

section
variable {G : Type} [Grp G] (a b : G) (O : OData)

def val (s : St) : G :=
  npow (eval a b zW) s.1 * (npow (eval a b gW) s.2.1 * eval a b (O.D.rep s.2.2))

theorem eval_nfW (s : St) : eval a b (nfW O s) = val a b O s := by
  simp [nfW, val, eval_append, eval_repW]

variable {a b O}

theorem stp_inRange (F : OFacts a b O) (s : St) (c : Nat) (h : s.2.2 < 28) :
    inRange (stp O s c) :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), F.nx_lt _ _ h⟩

theorem stp_sound (F : OFacts a b O) (s : St) (c : Nat) (h : s.2.2 < 28) :
    val a b O s * evalL a b c = val a b O (stp O s c) := by
  obtain ⟨i, j, k⟩ := s
  simp only at h
  have hc := conjp F.gz j (O.e k c)
  calc val a b O (i, j, k) * evalL a b c
      = npow (eval a b zW) i * (npow (eval a b gW) j * (eval a b (O.D.rep k) * evalL a b c)) := by
        simp [val]
    _ = npow (eval a b zW) i * ((npow (eval a b gW) j * npow (eval a b zW) (O.e k c)) *
          (npow (eval a b gW) (O.f k c) * eval a b (O.D.rep (O.D.nx k c)))) := by
        rw [F.sch k c h]; simp
    _ = npow (eval a b zW) (i + O.e k c * 158 ^ j) *
          (npow (eval a b gW) (j + O.f k c) * eval a b (O.D.rep (O.D.nx k c))) := by
        rw [hc, npow_add, npow_add]; simp
    _ = val a b O (stp O (i, j, k) c) := by
        simp only [val, stp]
        rw [npow_mod _ 171 F.z171, npow_mod _ 18 F.g18]

theorem runS_sound (F : OFacts a b O) : ∀ (w : Word) (s : St), s.2.2 < 28 →
    val a b O s * eval a b w = val a b O (runS O s w) ∧ (inRange s → inRange (runS O s w)) := by
  intro w
  induction w with
  | nil => intro s _; exact ⟨by simp [eval, runS], fun h => h⟩
  | cons c w ih =>
    intro s h
    have hr := stp_inRange F s c h
    obtain ⟨h1, h2⟩ := ih (stp O s c) hr.2.2
    refine ⟨?_, fun _ => h2 hr⟩
    calc val a b O s * eval a b (c :: w) = (val a b O s * evalL a b c) * eval a b w := by
          simp [eval]
      _ = val a b O (runS O s (c :: w)) := by rw [stp_sound F s c h, h1]; rfl

/-- Every element is one of the 86184 normal forms. -/
theorem upper (F : OFacts a b O) (w : Word) :
    ∃ s : St, inRange s ∧ eval a b w = eval a b (nfW O s) := by
  have h0 : ((0, 0, 0) : St).2.2 < 28 := by decide
  obtain ⟨h1, h2⟩ := runS_sound F w (0, 0, 0) h0
  refine ⟨runS O (0, 0, 0) w, h2 ⟨by decide, by decide, by decide⟩, ?_⟩
  rw [eval_nfW, ← h1]
  simp [val, npow, F.rep0, eval]
end

/-! ### A group in which the normal forms are different -/

def enc (s : St) : Nat := (s.1 * 18 + s.2.1) * 28 + s.2.2
def dec (x : Nat) : St := (x / 504, (x / 28) % 18, x % 28)
def NN : Nat := 86184

def gstep (O : OData) (x c : Nat) : Nat := if x < NN then enc (stp O (dec x) c) else x

def grun (O : OData) : Nat → Word → Nat
  | x, [] => x
  | x, c :: w => grun O (gstep O x c) w

def permOK (O : OData) : Bool :=
  (List.range NN).all fun x =>
    ((List.range 4).all fun c => gstep O (gstep O x c) (invL c) == x) &&
    grun O x relA == x && grun O x relB == x

def nfOK (O : OData) : Bool :=
  (List.range 171).all fun i => (List.range 18).all fun j => (List.range 28).all fun k =>
    grun O 0 (nfW O (i, j, k)) == enc (i, j, k)

structure Perm where
  f : Nat → Nat
  g : Nat → Nat
  gf : ∀ x, g (f x) = x
  fg : ∀ x, f (g x) = x

theorem Perm.ext' (p q : Perm) (h : ∀ x, p.f x = q.f x) : p = q := by
  have hf : p.f = q.f := funext h
  have hg : p.g = q.g := by
    funext y
    calc p.g y = p.g (q.f (q.g y)) := by rw [q.fg]
      _ = p.g (p.f (q.g y)) := by rw [hf]
      _ = q.g y := p.gf _
  cases p; cases q
  simp only at hf hg
  subst hf; subst hg
  rfl

instance : Grp Perm where
  mul p q := ⟨fun x => q.f (p.f x), fun x => p.g (q.g x),
    fun x => by simp [q.gf, p.gf], fun x => by simp [p.fg, q.fg]⟩
  one := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩
  inv p := ⟨p.g, p.f, p.fg, p.gf⟩
  mul_assoc := fun _ _ _ => Perm.ext' _ _ fun _ => rfl
  one_mul := fun _ => Perm.ext' _ _ fun _ => rfl
  mul_one := fun _ => Perm.ext' _ _ fun _ => rfl
  inv_mul := fun p => Perm.ext' _ _ fun x => p.fg x
  mul_inv := fun p => Perm.ext' _ _ fun x => p.gf x

theorem Perm.mul_f (p q : Perm) (x : Nat) : (p * q).f x = q.f (p.f x) := rfl
theorem Perm.one_f (x : Nat) : (1 : Perm).f x = x := rfl
theorem Perm.inv_f (p : Perm) (x : Nat) : (p⁻¹).f x = p.g x := rfl

theorem gstep_mod (O : OData) (x c : Nat) : gstep O x (c % 4) = gstep O x c := by
  simp [gstep, stp, OData.e_mod, OData.f_mod, nx_mod]

section
variable {O : OData}

theorem gstep_inv (h : permOK O = true) (x c : Nat) (hc : c < 4) :
    gstep O (gstep O x c) (invL c) = x := by
  by_cases hx : x < NN
  · simp only [permOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    exact (h x hx).1.1 c hc
  · simp [gstep, hx]

def pA (h : permOK O = true) : Perm :=
  ⟨fun x => gstep O x 0, fun x => gstep O x 1,
    fun x => gstep_inv h x 0 (by decide), fun x => gstep_inv h x 1 (by decide)⟩

def pB (h : permOK O = true) : Perm :=
  ⟨fun x => gstep O x 2, fun x => gstep O x 3,
    fun x => gstep_inv h x 2 (by decide), fun x => gstep_inv h x 3 (by decide)⟩

theorem evalL_f (h : permOK O = true) (c x : Nat) :
    (evalL (pA h) (pB h) c).f x = gstep O x c := by
  rw [← gstep_mod]
  have h4 : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4 <;> simp [evalL, h4, pA, pB, Perm.inv_f]

theorem eval_f (h : permOK O = true) : ∀ (w : Word) (x : Nat),
    (eval (pA h) (pB h) w).f x = grun O x w := by
  intro w
  induction w with
  | nil => intro x; rfl
  | cons c w ih => intro x; simp [eval, Perm.mul_f, evalL_f, ih, grun]

theorem grun_out (O : OData) : ∀ (w : Word) (x : Nat), ¬ x < NN → grun O x w = x := by
  intro w
  induction w with
  | nil => intro x _; rfl
  | cons c w ih =>
    intro x hx
    have : gstep O x c = x := by simp [gstep, hx]
    simp [grun, this, ih x hx]

theorem rel_one (h : permOK O = true) (r : Word) (hr : ∀ x, x < NN → grun O x r = x) :
    eval (pA h) (pB h) r = 1 := by
  apply Perm.ext'
  intro x
  rw [eval_f, Perm.one_f]
  by_cases hx : x < NN
  · exact hr x hx
  · exact grun_out O r x hx

theorem enc_inj {s s' : St} (h : inRange s) (h' : inRange s') (e : enc s = enc s') : s = s' := by
  obtain ⟨i, j, k⟩ := s
  obtain ⟨i', j', k'⟩ := s'
  simp only [inRange] at h h'
  simp only [enc] at e
  have : i = i' ∧ j = j' ∧ k = k' := by omega
  obtain ⟨rfl, rfl, rfl⟩ := this
  rfl

/-- There is a group satisfying the two relators in which the normal forms are
different. -/
theorem lower (h : permOK O = true) (hn : nfOK O = true) :
    eval (pA h) (pB h) relA = 1 ∧ eval (pA h) (pB h) relB = 1 ∧
    ∀ s s' : St, inRange s → inRange s' →
      eval (pA h) (pB h) (nfW O s) = eval (pA h) (pB h) (nfW O s') → s = s' := by
  have h' := h
  simp only [permOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h'
  refine ⟨rel_one h relA fun x hx => (h' x hx).1.2, rel_one h relB fun x hx => (h' x hx).2, ?_⟩
  intro s s' hs hs' e
  simp only [nfOK, List.all_eq_true, List.mem_range, beq_iff_eq] at hn
  have v : ∀ t : St, inRange t → (eval (pA h) (pB h) (nfW O t)).f 0 = enc t := by
    intro t ht
    obtain ⟨i, j, k⟩ := t
    rw [eval_f]
    exact hn i ht.1 j ht.2.1 k ht.2.2
  apply enc_inj hs hs'
  rw [← v s hs, ← v s' hs', e]
end

/-! ### The theorem -/

/-- The check: the certificate proves the relations the normal form needs, and
the letters act on the 86184 triples as they should. -/
def orderCheck (O : OData) (ms : List Lemma) : Bool :=
  match process (initTable [relA, relB, R22]) ms with
  | none => false
  | some tbl => oTableOK O tbl && permOK O && nfOK O

/-- **The order of the group.**  If `fullCheck` and `orderCheck` succeed, then
(1) in every group with elements a, b such that a^3 = 1 and
a b a b⁻³ a⁻¹ b⁻¹ = 1, every word in a, b equals one of the words
z^i g^j r_k with i < 171, j < 18, k < 28; and (2) there is such a group in
which these 86184 words are different elements.  So the group defined by
the two relators has exactly 86184 elements. -/
theorem order_86184 (D : CosetData) (ms0 : List Lemma) (ms1 ms2 : List RLine) (comb : List Word)
    (O : OData) (ms : List Lemma)
    (hfull : fullCheck D ms0 ms1 ms2 comb = true) (hord : orderCheck O ms = true) :
    (∀ (G : Type) [Grp G] (a b : G), eval a b relA = 1 → eval a b relB = 1 →
      ∀ w : Word, ∃ s : St, inRange s ∧ eval a b w = eval a b (nfW O s)) ∧
    (∃ (G : Type) (_ : Grp G) (a b : G), eval a b relA = 1 ∧ eval a b relB = 1 ∧
      ∀ s s' : St, inRange s → inRange s' →
        eval a b (nfW O s) = eval a b (nfW O s') → s = s') := by
  unfold orderCheck at hord
  split at hord
  · cases hord
  · rename_i tbl hp
    simp only [Bool.and_eq_true] at hord
    obtain ⟨⟨hok, hperm⟩, hnf⟩ := hord
    constructor
    · intro G _ a b hA hB w
      have hR := fullCheck_sound D ms0 ms1 ms2 comb hfull G a b hA hB
      have hv : Valid a b tbl := process_sound a b
        (valid_init a b [relA, relB, R22] (by
          intro r hr
          simp at hr
          rcases hr with hr | hr | hr <;> subst hr
          · exact hA
          · exact hB
          · exact hR)) hp
      exact upper (oTableOK_facts hv hok) w
    · exact ⟨Perm, inferInstance, pA hperm, pB hperm, lower hperm hnf⟩

end KBCheck
