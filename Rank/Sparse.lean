import Rank.Eliminate

/-!
# Rigidity of separated sparse expansions

We abstract the signed integers of the ambient arithmetic by a predicate
on its ordered fraction field. The grid spacing R is the largest allowed
scale. The coefficient of R can be unbounded. All other coefficients
together, and the rounding error, obey explicit bounds.
-/

namespace Rank

open Finset

structure Spectrum (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  integer : K → Prop
  zero : integer 0
  sub : ∀ {x y}, integer x → integer y → integer (x-y)
  mul : ∀ {x y}, integer x → integer y → integer (x*y)
  discrete : ∀ {x}, integer x → x ≠ 0 → 1 ≤ |x|
  scale : K → Prop
  b : K
  R : K
  Q : K
  bp : 0 < b
  qp : 0 < Q
  low : ∀ {x}, scale x → b ≤ x
  high : ∀ {x}, scale x → x ≤ R
  apart : ∀ {x y}, scale x → scale y → x < y → Q*x ≤ y

namespace Spectrum
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (S : Spectrum K)

def cost (x c : K) : K := if x = S.R then 0 else |c|

def Small (B a : K) := S.integer a ∧ |a| ≤ B

/-- The target can be *any* fixed linear functional of the coefficients. -/
def Row (F : K → K) (B t z : K) : Prop :=
  ∃ (s : Finset K) (a : K → K) (e : K),
    S.b ∈ s ∧ (∀ x ∈ s, S.scale x) ∧ (∀ x, S.integer (a x)) ∧
    (∀ x, x ∉ s → a x = 0) ∧ (∑ x ∈ s, S.cost x (a x)) ≤ B ∧
    |e| * S.Q ≤ B * S.b ∧ (∑ x ∈ s, a x * F x) = t ∧
    (∑ x ∈ s, a x * x) + e = z

variable {B t z : K} {F : K → K}

theorem small_step {a b c d : K} (ha : S.Small B a) (hb : S.Small B b)
    (hc : S.Small B c) (hd : S.Small B d) :
    S.Small (2*B*B) (a*c-b*d) := by
  have hp := (abs_nonneg _).trans ha.2
  refine ⟨S.sub (S.mul ha.1 hc.1) (S.mul hb.1 hd.1), (abs_sub _ _).trans ?_⟩
  rw [abs_mul,abs_mul,two_mul,add_mul]
  exact add_le_add (mul_le_mul ha.2 hc.2 (abs_nonneg _) hp)
    (mul_le_mul hb.2 hd.2 (abs_nonneg _) hp)

private theorem cost_step (x a b c d : K) :
    S.cost x (a*c-b*d) ≤ |a| * S.cost x c + |b| * S.cost x d := by
  unfold cost
  split
  · simp
  · rw [←abs_mul,←abs_mul]
    exact abs_sub _ _

private theorem extend_cost {s s' : Finset K} {f : K → K} (hs : s ⊆ s')
    (hf : ∀ x, x ∉ s → f x = 0) :
    (∑ x ∈ s, S.cost x (f x)) = ∑ x ∈ s', S.cost x (f x) := by
  exact sum_subset hs fun x _ hx => by simp [cost,hf x hx]

omit [IsStrictOrderedRing K] [LinearOrder K] in
private theorem extend_val (F : K → K) {s s' : Finset K} {f : K → K} (hs : s ⊆ s')
    (hf : ∀ x, x ∉ s → f x = 0) :
    (∑ x ∈ s, f x * F x) = ∑ x ∈ s', f x * F x :=
  sum_subset hs fun x _ hx => by rw [hf x hx,zero_mul]

theorem row_step {a b u w : K} (ha : S.Small B a) (hb : S.Small B b)
    (ht : S.Row F B t z) (hu : S.Row F B u w) :
    S.Row F (2*B*B) (a*t-b*u) (a*z-b*w) := by
  obtain ⟨s,f,e,hb1,hs,hf,fs,cf,ce,rfl,rfl⟩ := ht
  obtain ⟨s',g,e',_,hs',hg,gs,cg,ce',rfl,rfl⟩ := hu
  have h1 : s ⊆ s ∪ s' := subset_union_left
  have h2 : s' ⊆ s ∪ s' := subset_union_right
  have hp := (abs_nonneg _).trans ha.2
  refine ⟨s ∪ s',fun x => a*f x-b*g x,a*e-b*e',h1 hb1,?_,
    fun x => S.sub (S.mul ha.1 (hf x)) (S.mul hb.1 (hg x)),?_,?_,?_,?_,?_⟩
  · exact fun x hx => (mem_union.mp hx).elim (hs x) (hs' x)
  · intro x hx
    change a * f x - b * g x = 0
    rw [fs x (fun h => hx (h1 h)), gs x (fun h => hx (h2 h))]
    ring
  · rw [S.extend_cost h1 fs] at cf
    rw [S.extend_cost h2 gs] at cg
    apply (sum_le_sum (fun x _ => S.cost_step x a b (f x) (g x))).trans
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, two_mul, add_mul]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left cf (abs_nonneg a)).trans (mul_le_mul_of_nonneg_right ha.2 hp))
      ((mul_le_mul_of_nonneg_left cg (abs_nonneg b)).trans (mul_le_mul_of_nonneg_right hb.2 hp))
  · apply (mul_le_mul_of_nonneg_right (abs_sub _ _) S.qp.le).trans
    rw [abs_mul, abs_mul, add_mul, mul_assoc |a|, mul_assoc |b|, mul_assoc (2*B), two_mul,add_mul]
    have nn := mul_nonneg hp S.bp.le
    exact add_le_add
      ((mul_le_mul_of_nonneg_left ce (abs_nonneg a)).trans (mul_le_mul_of_nonneg_right ha.2 nn))
      ((mul_le_mul_of_nonneg_left ce' (abs_nonneg b)).trans (mul_le_mul_of_nonneg_right hb.2 nn))
  · simp only [extend_val F h1 fs,extend_val F h2 gs, sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  · have e1 := extend_val (fun x => x) h1 fs
    have e2 := extend_val (fun x => x) h2 gs
    simp only [e1,e2,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
    ring

private theorem dominance {s : Finset K} {a : K → K} {x e : K}
    (hp : 0 ≤ B) (hB : 2*B < S.Q) (hx : S.scale x)
    (hs : ∀ y ∈ s, S.scale y ∧ y < x)
    (hc : (∑ y ∈ s, S.cost y (a y)) ≤ B) (he : |e| * S.Q ≤ B*S.b) :
    |(∑ y ∈ s, a y * y) + e| < x := by
  have xp := S.bp.trans_le (S.low hx)
  have h : |∑ y ∈ s, a y * y| * S.Q ≤ B * x := by
    apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) S.qp.le).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hc xp.le)
    rw [sum_mul,sum_mul]
    apply sum_le_sum
    intro y hy
    obtain ⟨sy,lt⟩ := hs y hy
    have yr := lt.trans_le (S.high hx)
    rw [cost,if_neg yr.ne,abs_mul,abs_of_pos (S.bp.trans_le (S.low sy)),mul_assoc,
      mul_comm y S.Q]
    exact mul_le_mul_of_nonneg_left (S.apart sy hx lt) (abs_nonneg _)
  apply lt_of_mul_lt_mul_right _ S.qp.le
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_add_le _ _) S.qp.le)
  rw [add_mul]
  apply lt_of_le_of_lt (add_le_add h (he.trans (mul_le_mul_of_nonneg_left (S.low hx) hp)))
  rw [←add_mul,←two_mul,mul_comm x]
  exact mul_lt_mul_of_pos_right hB xp

theorem rigid (hp : 0 ≤ B) (hB : 2*B < S.Q) (ht : S.Row F B t 0) : t = 0 := by
  obtain ⟨s,a,e,hb,hs,ha,hzero,hc,he,rfl,eq⟩ := ht
  clear hb hzero
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp ne]
    let x := s.max' ne
    have hx : x ∈ s := s.max'_mem ne
    have cc : (∑ y ∈ s.erase x, S.cost y (a y)) ≤ B :=
      (sum_le_sum_of_subset_of_nonneg (erase_subset x s)
        (fun y _ _ => by unfold cost; split; exact le_rfl; exact abs_nonneg _)).trans hc
    have hh := S.dominance hp hB (hs x hx)
      (fun y hy => ⟨hs y (mem_of_mem_erase hy),s.lt_max'_of_mem_erase_max' ne hy⟩) cc he
    rw [← add_sum_erase _ _ hx,add_assoc] at eq
    have ax : a x = 0 := by
      by_contra bad
      have ge := mul_le_mul_of_nonneg_right (S.discrete (ha x) bad)
        (S.bp.trans_le (S.low (hs x hx))).le
      have ge' : x ≤ |a x * x| := by
        rw [abs_mul, abs_of_pos (S.bp.trans_le (S.low (hs x hx)))]
        simpa only [one_mul] using ge
      have hneg := eq_neg_of_add_eq_zero_left eq
      rw [hneg,abs_neg] at ge'
      exact not_le.mpr hh ge'
    rw [ax,zero_mul,zero_add] at eq
    rw [← add_sum_erase _ _ hx,ax,zero_mul,zero_add]
    exact ih _ (erase_ssubset hx) (fun y hy => hs y (mem_of_mem_erase hy)) cc eq

end Spectrum
end Rank
