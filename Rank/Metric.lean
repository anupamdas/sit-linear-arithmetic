import Rank.Binary

/-!
# Distance to the closest binary boundary

A change at position i in a binary numeral forces distance at least
2^i from a multiple of 2^(i+2). Conversely the latter condition requires
one of the two digits to be set. All arguments allow nonstandard i.
-/

namespace Rank.Binary

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (A : Binary K) {x y i j u t : K}

/-- The upper multiple wins at an exact tie. -/
def nearest (x i : K) := A.fl (x/A.P i + 1/2)
def trunc (x i : K) := A.nearest x i * A.P i
def dist (x i : K) := |x - A.trunc x i|
def visible (x i : K) := A.P i ≤ A.dist x (i+2)
def active (x i : K) := A.Z i ∧ 0 ≤ i ∧ (i = 0 ∨ A.visible x i)

theorem nearest_int (x i : K) : A.Z (A.nearest x i) := A.floor_int _

theorem close (x i : K) :
    A.trunc x i - A.P i/2 ≤ x ∧ x < A.trunc x i + A.P i/2 := by
  have lo := A.floor_le (x/A.P i + 1/2)
  have hi := A.floor_gt (x/A.P i + 1/2)
  have h := A.ppos i
  have u : A.nearest x i - 1/2 ≤ x/A.P i := by unfold nearest; linarith
  have v : x/A.P i < A.nearest x i + 1/2 := by unfold nearest; linarith
  rw [le_div_iff₀ h] at u
  rw [div_lt_iff₀ h] at v
  unfold trunc
  constructor <;> linarith

theorem cap (x i : K) : A.dist x i ≤ A.P i/2 := by
  obtain ⟨a,b⟩ := A.close x i
  unfold dist
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem fixes (h : A.Z u) (i : K) : A.trunc (u*A.P i) i = u*A.P i := by
  unfold trunc nearest
  rw [mul_div_cancel_right₀ _ (A.ppos i).ne', A.floor_eq h (by linarith) (by linarith)]

theorem initial (h : A.Z x) : A.trunc x 0 = x := by
  simpa only [A.pzero,mul_one] using A.fixes h 0

theorem dpow (h : A.Z u) (i : K) : A.dist (u*A.P i) i = 0 := by
  rw [dist,A.fixes h,sub_self,abs_zero]

theorem nearest_best (x i : K) (h : A.Z u) : A.dist x i ≤ |x-u*A.P i| := by
  rcases eq_or_ne u (A.nearest x i) with rfl|ne
  · exact le_rfl
  have f := A.discrete (A.sub h (A.nearest_int x i)) (sub_ne_zero.mpr ne)
  have g : A.P i ≤ |u*A.P i-A.trunc x i| := by
    rw [trunc,← sub_mul,abs_mul,abs_of_pos (A.ppos i)]
    exact le_mul_of_one_le_left (A.ppos i).le f
  have a := abs_sub_le (u*A.P i) x (A.trunc x i)
  rw [abs_sub_comm _ x] at a
  have b := A.cap x i
  unfold dist at b ⊢
  linarith

theorem sum_dist (x y i : K) : A.dist (x+y) i ≤ A.dist x i + A.dist y i := by
  apply le_trans (A.nearest_best _ _ (A.add (A.nearest_int x i) (A.nearest_int y i)))
  rw [add_mul,add_sub_add_comm]
  exact abs_add_le .. 

theorem diff_dist (x y i : K) : A.dist (x-y) i ≤ A.dist x i + A.dist y i := by
  apply le_trans (A.nearest_best _ _ (A.sub (A.nearest_int x i) (A.nearest_int y i)))
  rw [sub_mul,sub_sub_sub_comm]
  exact abs_sub .. 

theorem zero_dist (x i : K) : A.dist x i ≤ |x| := by
  simpa only [zero_mul,sub_zero] using A.nearest_best x i A.zero

theorem unit_slack (x y i : K) (h : |x-y| ≤ 1) : A.dist x i ≤ A.dist y i + 1 := by
  have := A.sum_dist y (x-y) i
  rw [add_sub_cancel] at this
  exact this.trans (add_le_add le_rfl ((A.zero_dist _ _).trans h))

theorem fixed_by (h : A.Z u) (l : |x-u*A.P i| < A.P i/2) : A.trunc x i = u*A.P i := by
  by_contra hn
  have ne : u ≠ A.nearest x i := fun e => hn (by rw [e]; rfl)
  have f := A.discrete (A.sub h (A.nearest_int x i)) (sub_ne_zero.mpr ne)
  have g : A.P i ≤ |u*A.P i-A.trunc x i| := by
    rw [trunc,← sub_mul,abs_mul,abs_of_pos (A.ppos i)]
    exact le_mul_of_one_le_left (A.ppos i).le f
  have a := abs_sub_le (u*A.P i) x (A.trunc x i)
  rw [abs_sub_comm _ x] at a
  have b := A.cap x i
  unfold dist at b
  linarith

theorem invisible (hi : A.Z i) (h : ¬ A.visible x i) :
    A.trunc x (i+1) = A.trunc x (i+2) := by
  have p := A.psucc hi
  have q : A.trunc x (i+2) = (2 * A.nearest x (i+2))*A.P (i+1) := by
    rw [trunc,A.pjump hi,p]
    ring
  apply Eq.trans _ q.symm
  apply A.fixed_by (A.mul A.two (A.nearest_int x (i+2)))
  have d : A.dist x (i+2) < A.P i := lt_of_not_ge h
  rw [←q,p]
  unfold dist at d
  linarith

end Rank.Binary
