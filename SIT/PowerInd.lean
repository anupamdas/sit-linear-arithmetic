import SIT.Powers
import SIT.Induct

/-!
# Bounded induction for two properties of powers of two

The induction variable is 0. Variable 2 ranges over the segment through
that stage, 3 and 4 hold the other factor and the product bound, and 5
holds a product. Variables 6 and 7 are parameters for one and two.
The divisor and quotient use 8 and 9. The auxiliary induction variable 1
is absent from both formulas.
-/

namespace SIT.Semantics.RingOps
open Form

variable {D : Type} {M : Str D} (R : RingOps M)

/-- A segment formula justifies strong induction on the property that
    it expresses. All model induction occurs at this one bounded formula. -/
theorem strong_of_segment (ind : M.Induction) (σ : Val D) (A : Fm)
    (hb : A.bounded = true) (hf : 1 ∉ A.vars)
    {P : D → Prop}
    (seg : ∀ d, M.sat (set σ 0 d) A ↔ ∀ x, M.le x d → P x)
    (step : ∀ x, (∀ u, R.LT u x → P u) → P x) :
    ∀ x, P x := by
  have start (d : D) (hd : M.zero d) : M.sat (set σ 0 d) A := by
    obtain rfl := (R.zero d).mp hd
    apply (seg _).mpr
    intro x hx
    exact step x (fun u hu => ((R.lt_of_lt_of_le hu hx) (R.least u)).elim)
  have advance (d e : D) (he : M.succ d e) (ih : M.sat (set σ 0 d) A) :
      M.sat (set σ 0 e) A := by
    obtain rfl := (R.succ_iff d e).mp he
    apply (seg _).mpr
    intro x hx
    apply step x
    intro u hu
    exact (seg d).mp ih u ((R.lt_succ_iff u d).mp (R.lt_of_lt_of_le hu hx))
  intro x
  exact (seg x).mp (Str.induct ind σ A hb hf start advance x) x (R.refl x)

/-- When the dividend is zero, the quotient zero works for every
    divisor. Otherwise the quotient is itself a divisor. -/
private theorem bounded_dvd (a b : D) :
    R.Dvd a b ↔ ∃ q, M.le q b ∧ R.mulFn a q = b := by
  constructor
  · intro h
    by_cases e : b = R.emb 0
    · subst b
      exact ⟨R.emb 0, R.refl _, R.mul_zero _⟩
    obtain ⟨q,he⟩ := h
    exact ⟨q, R.dvd_le ⟨a, (R.mul_comm q a).trans he⟩ e, he⟩
  · rintro ⟨q,_,he⟩
    exact ⟨q,he⟩

private def divides (a b : Nat) : Fm :=
  neg (bd 9 b (neg (atom (.mul a 9 b))))

private theorem sat_divides (σ : Val D) (a b : Nat) (ha : a ≠ 9) (hb : b ≠ 9) :
    M.sat σ (divides a b) ↔ R.Dvd (σ a) (σ b) := by
  classical
  simp [divides, Str.sat, Str.atomic, set_other ha, set_other hb, R.mul_iff, R.bounded_dvd]

private def power (x : Nat) : Fm :=
  conj (neg (atom (.zero x)))
    (bd 8 x (imp (divides 8 x) (imp (neg (Form.eq 8 6)) (divides 7 8))))

private theorem bounded_pow (x : D) :
    R.Pow x ↔ x ≠ R.emb 0 ∧ ∀ a, M.le a x → R.Dvd a x → a ≠ R.emb 1 → R.Even a := by
  constructor
  · intro h
    exact ⟨h.1, fun a _ ha hn => (h.2 a ha).resolve_left hn⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun a ha => ?_⟩
    by_cases e : a = R.emb 1
    · exact Or.inl e
    · exact Or.inr (h a (R.dvd_le ha hx) ha e)

private theorem sat_power (σ : Val D) (x : Nat) (hx : x < 6)
    (one : σ 6 = R.emb 1) (two : σ 7 = R.emb 2) :
    M.sat σ (power x) ↔ R.Pow (σ x) := by
  rw [power, Str.sat_conj, R.bounded_pow]
  simp (disch := omega) only [Str.sat, Str.atomic, R.sat_divides, R.zero, set_other,
    set_self, Form.eq, one, two, Even, Ne]

private def parameters (y T : D) : Val D
  | 3 => y
  | 4 => T
  | 6 => R.emb 1
  | 7 => R.emb 2
  | _ => R.emb 0

private def productSegment : Fm :=
  bd 2 0 (imp (power 2) (bd 5 4 (imp (atom (.mul 2 3 5)) (power 5))))

private def divisibilitySegment : Fm :=
  bd 2 0 (bd 3 2 (imp (power 2) (imp (power 3) (divides 3 2))))

private theorem product_eval (y T d : D) :
    M.sat (set (R.parameters y T) 0 d) productSegment ↔
      ∀ x, M.le x d → R.Pow x → M.le (R.mulFn x y) T → R.Pow (R.mulFn x y) := by
  have hp (x : D) : M.sat (set (set (R.parameters y T) 0 d) 2 x) (power 2) ↔ R.Pow x :=
    R.sat_power (set (set (R.parameters y T) 0 d) 2 x) 2 (by decide) rfl rfl
  have hq (x z : D) : M.sat (set (set (set (R.parameters y T) 0 d) 2 x) 5 z)
      (power 5) ↔ R.Pow z :=
    R.sat_power (set (set (set (R.parameters y T) 0 d) 2 x) 5 z) 5 (by decide) rfl rfl
  simp (disch := decide) only [productSegment, Str.sat, Str.atomic, R.mul_iff,
    hp, hq, set_self, set_other, parameters]
  constructor
  · exact fun h x hx hp ht => h x hx hp (R.mulFn x y) ht rfl
  · intro h x hx hp u hu he
    subst u
    exact h x hx hp hu

private theorem divisibility_eval (d : D) :
    M.sat (set (R.parameters (R.emb 0) (R.emb 0)) 0 d) divisibilitySegment ↔
      ∀ x, M.le x d → ∀ y, M.le y x → R.Pow x → R.Pow y → R.Dvd y x := by
  let σ := set (R.parameters (R.emb 0) (R.emb 0)) 0 d
  have hp (x y : D) : M.sat (set (set σ 2 x) 3 y) (power 2) ↔ R.Pow x :=
    R.sat_power (set (set σ 2 x) 3 y) 2 (by decide) rfl rfl
  have hq (x y : D) : M.sat (set (set σ 2 x) 3 y) (power 3) ↔ R.Pow y :=
    R.sat_power (set (set σ 2 x) 3 y) 3 (by decide) rfl rfl
  dsimp [σ] at hp hq
  simp (disch := decide) only [divisibilitySegment, Str.sat, hp, hq, R.sat_divides,
    set_self, set_other]

/-- Strong induction on a factor under a fixed bound on products. -/
theorem pow_mul_induct (ind : M.Induction) (y T : D)
    (step : ∀ x, (∀ u, R.LT u x → R.Pow u → M.le (R.mulFn u y) T →
        R.Pow (R.mulFn u y)) →
      R.Pow x → M.le (R.mulFn x y) T → R.Pow (R.mulFn x y)) :
    ∀ x, R.Pow x → M.le (R.mulFn x y) T → R.Pow (R.mulFn x y) :=
  R.strong_of_segment ind (R.parameters y T) productSegment (by decide) (by decide)
    (P := fun x => R.Pow x → M.le (R.mulFn x y) T → R.Pow (R.mulFn x y))
    (R.product_eval y T) step

/-- Strong induction on the larger of two powers. -/
theorem pow_dvd_induct (ind : M.Induction)
    (step : ∀ x, (∀ u, R.LT u x → ∀ y, M.le y u → R.Pow u → R.Pow y → R.Dvd y u) →
       ∀ y, M.le y x → R.Pow x → R.Pow y → R.Dvd y x) :
    ∀ x y, M.le y x → R.Pow x → R.Pow y → R.Dvd y x :=
  R.strong_of_segment ind (R.parameters (R.emb 0) (R.emb 0)) divisibilitySegment
    (by decide) (by decide) (P := fun x => ∀ y, M.le y x → R.Pow x → R.Pow y → R.Dvd y x)
    R.divisibility_eval step

end SIT.Semantics.RingOps
