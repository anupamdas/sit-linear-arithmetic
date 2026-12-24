import SIT.Semantics
import SIT.Numeral

/-!
# The standard initial segment

In every nonempty model of the finite arithmetic base the successive
iterates of zero form a copy of the natural numbers.  Its elements have
no extra predecessors.  Only induction in Lean is used here.
-/

namespace SIT.Semantics

variable {D : Type}

/-- A standard copy with the graph relations and all its initial segments. -/
structure Standard (M : Str D) where
  models : M.Models Arithmetic.base
  emb : Nat → D
  inj : ∀ {n m : Nat}, emb n = emb m → n = m
  zero : ∀ a, M.zero a ↔ a = emb 0
  succ : ∀ n a, M.succ (emb n) a ↔ a = emb (n + 1)
  add : ∀ n m a, M.add (emb n) (emb m) a ↔ a = emb (n + m)
  mul : ∀ n m a, M.mul (emb n) (emb m) a ↔ a = emb (n * m)
  le : ∀ n m, M.le (emb n) (emb m) ↔ n ≤ m
  small : ∀ a n, M.le a (emb n) → ∃ m, m ≤ n ∧ a = emb m

variable {M : Str D}

theorem Standard.core_iff (s : Standard M) (σ : Val D) (n : Nat) :
    M.sat σ (Numeral.core n) ↔ σ 0 = s.emb n := by
  induction n generalizing σ with
  | zero => exact s.zero (σ 0)
  | succ n ih =>
    simp [Numeral.core, Str.sat_ex, Str.sat_conj, Form.eq, Str.sat,
      Str.atomic, set, ih, s.succ]

theorem Standard.num_iff (s : Standard M) (σ : Val D) (x n : Nat) :
    M.sat σ (Numeral.num x n) ↔ σ x = s.emb n := by
  by_cases hx : x = 0
  · subst x; simpa [Numeral.num] using s.core_iff σ n
  · simp [Numeral.num, hx, Str.sat_ex, Str.sat_conj, Form.eq, Str.sat,
      Str.atomic, set, s.core_iff, eq_comm]


/-! ## Extracting the required laws from the finite list -/

private theorem openLaw (h : M.Models Arithmetic.base) (a : Fm)
    (mem : Arithmetic.close a ∈ Arithmetic.base) (σ : Val D) : M.sat σ a := by
  have aux (xs : List Nat) : M.sat σ (xs.foldr Form.all a) → M.sat σ a := by
    induction xs with
    | nil => exact fun h => h
    | cons x xs ih =>
      intro h'
      have he : set σ x (σ x) = σ := by
        funext k
        by_cases hk : k = x
        · subst k; simp
        · simp [hk]
      apply ih
      simpa only [he] using h' (σ x)
  exact aux (List.range 7) (h _ mem σ)

private structure Laws (M : Str D) : Prop where
  zEx : ∃ z, M.zero z
  zUniq : ∀ {z z'}, M.zero z → M.zero z' → z = z'
  sEx : ∀ a, ∃ b, M.succ a b
  sUniq : ∀ {a b c}, M.succ a b → M.succ a c → b = c
  aUniq : ∀ {a b c d}, M.add a b c → M.add a b d → c = d
  mUniq : ∀ {a b c d}, M.mul a b c → M.mul a b d → c = d
  az : ∀ {z}, M.zero z → ∀ a, M.add a z a
  mz : ∀ {z}, M.zero z → ∀ a, M.mul a z z
  mo : ∀ {z u}, M.zero z → M.succ z u → ∀ a, M.mul a u a
  aso : ∀ {z u a b}, M.zero z → M.succ z u → M.succ a b → M.add a u b
  assoc : ∀ {a b c d e f}, M.add a b d → M.add d c e → M.add b c f → M.add a f e
  distr : ∀ {a b c d e f g},
    M.add b c d → M.mul a b e → M.mul a c f → M.add e f g → M.mul a d g
  nonsucc : ∀ {a z}, M.zero z → ¬ M.succ a z
  inj : ∀ {a b c}, M.succ a c → M.succ b c → a = b
  least : ∀ {z}, M.zero z → ∀ a, M.le z a
  antisymm : ∀ {a b}, M.le a b → M.le b a → a = b
  addLe : ∀ {a b c}, M.add a b c → M.le a c
  disc : ∀ {a b c}, M.succ a b → ¬ M.le c a → M.le b c

private def row (a b c d e f g : D) : Val D
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => g

open Form (imp iff ex neg)
private def E (x y : Nat) : Fm := .atom (.eq x y)
private def Z (x : Nat) : Fm := .atom (.zero x)
private def S (x y : Nat) : Fm := .atom (.succ x y)
private def A (x y z : Nat) : Fm := .atom (.add x y z)
private def B (x y z : Nat) : Fm := .atom (.mul x y z)
private def L (x y : Nat) : Fm := .atom (.le x y)

private theorem laws [Nonempty D] (h : M.Models Arithmetic.base) : Laws M where
  zEx := by
    have hz := openLaw h (ex 0 (Z 0)) (by decide) (fun _ => Classical.ofNonempty)
    simpa [Str.sat_ex, Z, Str.sat, Str.atomic] using hz
  zUniq {a b} := openLaw h (imp (Z 0) (imp (Z 1) (E 0 1)))
    (by decide) (row a b a a a a a)
  sEx a := by
    have hs := openLaw h (ex 1 (S 0 1)) (by decide) (fun _ => a)
    simpa [Str.sat_ex, S, Str.sat, Str.atomic, set] using hs
  sUniq {a b c} := openLaw h (imp (S 0 1) (imp (S 0 2) (E 1 2)))
    (by decide) (row a b c a a a a)
  aUniq {a b c d} := openLaw h (imp (A 0 1 2) (imp (A 0 1 3) (E 2 3)))
    (by decide) (row a b c d a a a)
  mUniq {a b c d} := openLaw h (imp (B 0 1 2) (imp (B 0 1 3) (E 2 3)))
    (by decide) (row a b c d a a a)
  az {z} hz a := openLaw h (imp (Z 0) (A 1 0 1)) (by decide) (row z a z z z z z) hz
  mz {z} hz a := openLaw h (imp (Z 0) (B 1 0 0)) (by decide) (row z a z z z z z) hz
  mo {z u} hz hu a := openLaw h (imp (Z 0) (imp (S 0 1) (B 2 1 2)))
    (by decide) (row z u a z z z z) hz hu
  aso {z u a b} hz hu := (openLaw h (imp (Z 0) (imp (S 0 1) (iff (S 2 3) (A 2 1 3))))
    (by decide) (row z u a b z z z) hz hu).mp
  assoc {a b c d e f} := openLaw h
    (imp (A 0 1 3) (imp (A 3 2 4) (imp (A 1 2 5) (A 0 5 4))))
    (by decide) (row a b c d e f a)
  distr {a b c d e f g} := openLaw h
    (imp (A 1 2 3) (imp (B 0 1 4) (imp (B 0 2 5) (imp (A 4 5 6) (B 0 3 6)))))
    (by decide) (row a b c d e f g)
  nonsucc {a z} := openLaw h (imp (Z 0) (neg (S 1 0))) (by decide) (row z a z z z z z)
  inj {a b c} := openLaw h (imp (S 0 2) (imp (S 1 2) (E 0 1)))
    (by decide) (row a b c a a a a)
  least {z} hz a := openLaw h (imp (Z 0) (L 0 1)) (by decide) (row z a z z z z z) hz
  antisymm {a b} := openLaw h (imp (L 0 1) (imp (L 1 0) (E 0 1)))
    (by decide) (row a b a a a a a)
  addLe {a b c} hab := by
    have he := openLaw h (iff (L 0 1) (ex 2 (A 0 2 1)))
      (by decide) (row a c b a a a a)
    apply he.mpr
    exact (M.sat_ex _ _ _).mpr ⟨b, hab⟩
  disc {a b c} := openLaw h (imp (S 0 1) (imp (neg (L 2 0)) (L 1 2)))
    (by decide) (row a b c a a a a)


/-! ## Iterating successor -/

namespace Laws
variable (r : Laws M)

private noncomputable def image : Nat → D
  | 0 => Classical.choose r.zEx
  | n + 1 => Classical.choose (r.sEx (image n))

private theorem atZero : M.zero (r.image 0) :=
  Classical.choose_spec r.zEx

private theorem next (n : Nat) : M.succ (r.image n) (r.image (n + 1)) :=
  Classical.choose_spec (r.sEx (r.image n))

private theorem image_ne_zero (n : Nat) : r.image (n + 1) ≠ r.image 0 := by
  intro he
  have hs := r.next n
  rw [he] at hs
  exact r.nonsucc r.atZero hs

private theorem image_inj {n m : Nat} (he : r.image n = r.image m) : n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => exact False.elim (r.image_ne_zero m he.symm)
  | succ n ih =>
    cases m with
    | zero => exact False.elim (r.image_ne_zero n he)
    | succ m =>
      have hs := r.next n
      rw [he] at hs
      exact congrArg Nat.succ (ih (r.inj hs (r.next m)))

private theorem add_one (n : Nat) : M.add (r.image n) (r.image 1) (r.image (n + 1)) :=
  r.aso r.atZero (r.next 0) (r.next n)

private theorem image_add (n m : Nat) :
    M.add (r.image n) (r.image m) (r.image (n + m)) := by
  induction m with
  | zero => exact r.az r.atZero _
  | succ m ih =>
    exact r.assoc ih (r.add_one (n + m)) (r.add_one m)

private theorem image_mul (n m : Nat) :
    M.mul (r.image n) (r.image m) (r.image (n * m)) := by
  induction m with
  | zero => exact r.mz r.atZero _
  | succ m ih =>
    rw [Nat.mul_succ]
    exact r.distr (r.add_one m) ih (r.mo r.atZero (r.next 0) (r.image n))
      (r.image_add (n * m) n)

private theorem below (a : D) (n : Nat) (ha : M.le a (r.image n)) :
    ∃ m, m ≤ n ∧ a = r.image m := by
  induction n with
  | zero =>
    exact ⟨0, Nat.le_refl 0, r.antisymm ha (r.least r.atZero a)⟩
  | succ n ih =>
    by_cases h : M.le a (r.image n)
    · obtain ⟨m, hm, he⟩ := ih h
      exact ⟨m, Nat.le_succ_of_le hm, he⟩
    · exact ⟨n + 1, Nat.le_refl _, r.antisymm ha (r.disc (r.next n) h)⟩

private theorem image_le (n m : Nat) : M.le (r.image n) (r.image m) ↔ n ≤ m := by
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := r.below _ m h
    exact (r.image_inj he).symm ▸ hk
  · intro h
    obtain ⟨k, rfl⟩ := Nat.le.dest h
    exact r.addLe (r.image_add n k)

end Laws

/-- Every nonempty model of the finite base contains the standard initial
segment. The definition chooses the zero and successive witnesses
whose uniqueness is guaranteed by the finite axioms. -/
noncomputable def standard [Nonempty D] (h : M.Models Arithmetic.base) : Standard M :=
  let r := laws h
  { models := h
    emb := r.image
    inj := r.image_inj
    zero := fun _ => ⟨fun hz => r.zUniq hz r.atZero, fun he => he.symm ▸ r.atZero⟩
    succ := fun n _ => ⟨fun hs => r.sUniq hs (r.next n), fun he => he.symm ▸ r.next n⟩
    add := fun n m _ =>
      ⟨fun ha => r.aUniq ha (r.image_add n m), fun he => he.symm ▸ r.image_add n m⟩
    mul := fun n m _ =>
      ⟨fun hm => r.mUniq hm (r.image_mul n m), fun he => he.symm ▸ r.image_mul n m⟩
    le := r.image_le
    small := r.below }

theorem Standard.totalOrder (s : Standard M) (a b : D) : M.le a b ∨ M.le b a := by
  by_cases h : M.le a b
  · exact Or.inl h
  · exact Or.inr (openLaw s.models (imp (neg (L 0 1)) (L 1 0))
      (by decide) (row a b a a a a a) h)

theorem Standard.trans (s : Standard M) {a b c : D} (hab : M.le a b) (hbc : M.le b c) :
    M.le a c := openLaw s.models (imp (L 0 1) (imp (L 1 2) (L 0 2)))
      (by decide) (row a b c a a a a) hab hbc

end SIT.Semantics
