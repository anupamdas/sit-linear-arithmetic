import Rank.SliceLines

/-!
# A finite dyadic average

One printed occurrence of length x is charged the current threshold
at each scale below x. Its total charge is at most 2*x, including
when x is nonstandard. The extra charge for one slot is accounted for
once per scale. Both sums range over standard finite sets.
-/

namespace Rank.Print.Slice

open Rank.Engine Rank.Warp
noncomputable section
variable {m : Engine} {h : m.Upper} {s t : m.X} {K : ℕ}

def scale (t : m.X) (j : ℕ) := t * 2^j

theorem scales (t : m.X) (n : ℕ) :
    ∑ j ∈ Finset.range n, scale t j ≤ scale t n := by
  induction n with
  | zero => rw [Finset.sum_range_zero]; exact nn _
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (add_le_add_right ih _).trans_eq (by unfold scale; rw [pow_succ]; ring)

theorem charges (t x : m.X) (n : ℕ) :
    (∑ j ∈ Finset.range n, if scale t j < x then scale t j else 0) ≤ 2*x := by
  induction n with
  | zero => rw [Finset.sum_range_zero]; exact nn _
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases e : scale t n < x
    · rw [if_pos e,two_mul]
      have h : (∑ j ∈ Finset.range n, if scale t j < x then scale t j else 0) ≤
          ∑ j ∈ Finset.range n, scale t j := by
        apply Finset.sum_le_sum
        intro j _
        split
        · exact le_rfl
        exact nn _
      exact add_le_add (h.trans ((scales t n).trans e.le)) e.le
    rwa [if_neg e,add_zero]

def above (F : Finset (Entry h)) (t : m.X) :=
  F.filter (fun p => t < size p.2)

/-- The extra slot is charged even when there are no long lines. -/
theorem budget (F : Finset (Entry h)) (n : ℕ) (u : scale t n ≤ s)
    (bound : (∑ p ∈ F, size p.2) ≤ (K:m.X)*s) :
    (∑ j ∈ Finset.range n,
      (((above F (scale t j)).card:m.X)+1)*scale t j) ≤ (2*(K:m.X)+1)*s := by
  have one (j : ℕ) :
      (((above F (scale t j)).card:m.X)+1)*scale t j =
        (∑ p ∈ F, if scale t j < size p.2 then scale t j else 0) + scale t j := by
    rw [add_mul,one_mul,← nsmul_eq_mul,← Finset.sum_const,above,Finset.sum_filter]
  simp_rw [one]
  rw [Finset.sum_add_distrib,Finset.sum_comm,add_mul,one_mul,mul_assoc]
  refine add_le_add ?_ ((scales t n).trans u)
  have f := Finset.sum_le_sum (s := F) (fun p _ => charges t (size p.2) n)
  rw [← Finset.mul_sum] at f
  exact f.trans (mul_le_mul_of_nonneg_left bound (nn _))

theorem choose (F : Finset (Entry h)) (L n : ℕ) (p : 0 < n)
    (k : (2*K+1)*L ≤ n) (u : scale t n ≤ s)
    (bound : (∑ p ∈ F, size p.2) ≤ (K:m.X)*s) :
    ∃ j < n, (((above F (scale t j)).card:m.X)+1)*(L:m.X)*scale t j ≤ s := by
  by_contra fail
  have e : ∀ j ∈ Finset.range n, s <
      (((above F (scale t j)).card:m.X)+1)*scale t j*(L:m.X) := by
    intro j hj
    rw [mul_right_comm]
    exact lt_of_not_ge (fun g => fail ⟨j,Finset.mem_range.mp hj,g⟩)
  have l := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr p.ne') e
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.sum_mul] at l
  have a := mul_le_mul_of_nonneg_right (budget F n u bound) (nn (L:m.X))
  rw [mul_right_comm] at a
  have b : (2*(K:m.X)+1)*L ≤ (n:m.X) := by exact_mod_cast k
  exact (not_le_of_gt l) (a.trans (mul_le_mul_of_nonneg_right b (nn s)))

end
end Rank.Print.Slice
