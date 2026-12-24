import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Gaps for sums of shifted powers

The field can be non-Archimedean. A positive scale H is fixed. An interval is
wide if its length is at least H divided by some positive standard integer.
The predicates with gaps in all such intervals are stable under translations
and finite unions. We use closed intervals throughout.
-/

namespace Rank
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Wide (H a b : K) : Prop :=
  ∃ n : ℕ, H ≤ (n : K) * (b - a)

def Gaps (H : K) (P : K → Prop) : Prop :=
  ∀ a b : K, Wide H a b →
    ∃ x y : K, a ≤ x ∧ y ≤ b ∧ Wide H x y ∧ ∀ z, x ≤ z → z ≤ y → ¬ P z

variable {H a b x y : K} {P Q : K → Prop}

theorem Wide.lt (h : Wide H a b) (hH : 0 < H) : a < b := by
  obtain ⟨n,hn⟩ := h
  by_contra! hba
  exact (not_le.mpr hH) (hn.trans
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr hba)))

theorem Wide.quarter (h : Wide H a b) (hw : b - a ≤ 4 * (y - x)) : Wide H x y := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n * 4, ?_⟩
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  exact hn.trans (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))

omit [IsStrictOrderedRing K] in
theorem Gaps.mono (h : Gaps H P) (f : ∀ z, Q z → P z) : Gaps H Q := by
  intro a b hab
  obtain ⟨x,y,hx,hy,hw,hp⟩ := h a b hab
  exact ⟨x,y,hx,hy,hw,fun z hz hz' hq => hp z hz hz' (f z hq)⟩

omit [IsStrictOrderedRing K] in
theorem Gaps.union (hp : Gaps H P) (hq : Gaps H Q) :
    Gaps H (fun z => P z ∨ Q z) := by
  intro a b hab
  obtain ⟨x,y,hx,hy,hw,hu⟩ := hp a b hab
  obtain ⟨u,v,hu',hv,hw',hk⟩ := hq x y hw
  refine ⟨u,v,hx.trans hu',hv.trans hy,hw',?_⟩
  exact fun z hz hz' => not_or_intro (hu z (hu'.trans hz) (hz'.trans hv)) (hk z hz hz')

omit [IsStrictOrderedRing K] in
theorem Gaps.finite {I : Type*} (s : Finset I) (p : I → K → Prop)
    (h : ∀ i ∈ s, Gaps H (p i)) : Gaps H (fun z => ∃ i ∈ s, p i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact fun a b hw => ⟨a,b,le_rfl,le_rfl,hw,by simp⟩
  | @insert i s _ ih =>
    have g := (h i (by simp)).union (ih fun j hj => h j (by simp [hj]))
    exact g.mono (by simp)

theorem Gaps.translate (hp : Gaps H P) (c : K) :
    Gaps H (fun z => P (z - c)) := by
  intro a b hab
  obtain ⟨x,y,hx,hy,hw,hu⟩ := hp (a - c) (b - c) (by
    simpa only [Wide,sub_sub_sub_cancel_right] using hab)
  refine ⟨x+c,y+c,by linarith,by linarith,?_,?_⟩
  · simpa only [Wide,add_sub_add_right_eq_sub] using hw
  intro z hz hz'
  exact hu _ (by linarith) (by linarith)

/-- Go to the outer quarter at the endpoint farther from zero. -/
theorem Wide.annulus (h : Wide H a b) (hH : 0 < H) :
    ∃ x y u, a ≤ x ∧ y ≤ b ∧ Wide H x y ∧ 0 < u ∧
      ∀ z, x ≤ z → z ≤ y → u ≤ |z| ∧ |z| ≤ 2*u := by
  have hab := h.lt hH
  rcases le_total (-a) b with hl|hl
  · refine ⟨b-(b-a)/4,b,b/2,by linarith,le_rfl,h.quarter (by linarith),by linarith,?_⟩
    intro z hz hz'
    rw [abs_of_nonneg (by linarith : 0 ≤ z)]
    constructor <;> linarith
  · refine ⟨a,a+(b-a)/4,-a/2,le_rfl,by linarith,h.quarter (by linarith),by linarith,?_⟩
    intro z hz hz'
    rw [abs_of_nonpos (by linarith : z ≤ 0)]
    constructor <;> linarith

theorem gaps_zero (hH : 0 < H) : Gaps H (fun z => (0 : K) = z) := by
  intro a b hab
  obtain ⟨x,y,u,hx,hy,hw,hu,hz⟩ := hab.annulus hH
  refine ⟨x,y,hx,hy,hw,?_⟩
  rintro z hz₁ hz₂ rfl
  have := (hz 0 hz₁ hz₂).1
  rw [abs_zero] at this
  exact not_le.mpr hu this

/-- Any positive subgroup with pairwise multiplicative separation at least 2. -/
structure Scale (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  carrier : K → Prop
  pos : ∀ {x}, carrier x → 0 < x
  quot : ∀ {x y}, carrier x → carrier y → carrier (x / y)
  gap : ∀ {x y}, carrier x → carrier y → x < y → 2*x ≤ y

namespace Scale
variable (D : Scale K)

/-- A standard bounded ratio interval meets the scale in a finite set. -/
theorem cover (u : K) (hu : 0 < u) (n : ℕ) :
    ∃ s : Finset K, ∀ d, D.carrier d → u ≤ d → d ≤ (n:K)*u → d ∈ s := by
  classical
  induction n with
  | zero =>
    exact ⟨∅,fun _ _ hd h' => (not_le.mpr hu (hd.trans (by simpa using h'))).elim⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih
    by_cases found : ∃ d, D.carrier d ∧ u ≤ d ∧ (n:K)*u < d ∧ d ≤ ((n:K)+1)*u
    · obtain ⟨d,hd,hdu,hdl,hdr⟩ := found
      refine ⟨insert d s,?_⟩
      intro b hb hbu hbr
      rw [Nat.cast_succ] at hbr
      by_cases hbl : b ≤ (n:K)*u
      · exact Finset.mem_insert_of_mem (hs _ hb hbu hbl)
      refine Finset.mem_insert.mpr (.inl ?_)
      rcases lt_trichotomy b d with h|h|h
      · linarith [D.gap hb hd h]
      · exact h
      · linarith [D.gap hd hb h]
    · refine ⟨s,?_⟩
      intro d hd hu' hd'
      refine hs d hd hu' (le_of_not_gt fun bad => found ⟨d,hd,hu',bad,?_⟩)
      simpa using hd'

end Scale
end Rank
