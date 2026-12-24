import Rank.Quiet

/-!
# Localization of carries in a product

Write X_j for the closest multiple of 2^j to x. Its successive
differences are small multiples of 2^j. A nonzero difference requires
an active position of x at j-1, allowing position 0 at the start.
In a gap in the sum of the two sets of active positions, each increment
of (x-X_j)y is close to a multiple of the target modulus.
-/

namespace Rank.Binary

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (A : Binary K) {x y i j k t r : K}

theorem delta (x : K) (hj : A.Z j) :
    ∃ z, A.Z z ∧ |z| ≤ 2 ∧ A.trunc x j - A.trunc x (j+1) = z * A.P j := by
  let z := A.nearest x j - 2*A.nearest x (j+1)
  have e : A.trunc x j - A.trunc x (j+1) = z * A.P j := by
    unfold trunc z
    rw [A.psucc hj]
    ring
  refine ⟨z,A.sub (A.nearest_int _ _) (A.mul A.two (A.nearest_int _ _)),?_,e⟩
  have h := abs_sub_le (A.trunc x j) x (A.trunc x (j+1))
  rw [e,abs_mul,abs_of_pos (A.ppos j),abs_sub_comm _ x] at h
  have a := A.cap x j
  have b := A.cap x (j+1)
  rw [A.psucc hj] at b
  unfold dist at a b
  apply le_of_mul_le_mul_right _ (A.ppos j)
  linarith [A.ppos j]

theorem delta_active (hj : A.Z j) (lj : 0 ≤ j)
    (e : A.trunc x j ≠ A.trunc x (j+1)) :
    ∃ r, A.active x r ∧ j-1 ≤ r ∧ r ≤ j := by
  rcases lj.eq_or_lt with a|a
  · exact ⟨0,A.origin _,by linarith,lj⟩
  have m := A.step A.zero hj a
  have s := A.sub hj A.one
  refine ⟨j-1,⟨s,by linarith,.inr ?_⟩,le_rfl,by linarith⟩
  by_contra bad
  have d := A.invisible s bad
  rw [sub_add_cancel,show j-1+2=j+1 by ring] at d
  exact e d

theorem prod_dist (hj : A.Z j) (ht : A.Z t) (k : K) (h : A.Z r) (hr : |r| ≤ 2)
    (q : A.dist y (t-j) ≤ A.P (k-j)) (hk : A.Z k) :
    A.dist (r * A.P j * y) t ≤ 2*A.P k := by
  apply le_trans (A.nearest_best _ _ (A.mul h (A.nearest_int y (t-j))))
  have eq : r*A.P j*y - r*A.nearest y (t-j)*A.P t =
      r * A.P j * (y-A.trunc y (t-j)) := by
    rw [trunc,A.psub ht hj]
    field_simp [(A.ppos j).ne']
    ring
  rw [eq,abs_mul,abs_mul,abs_of_pos (A.ppos j)]
  have w := mul_le_mul_of_nonneg_right hr (A.ppos j).le
  apply le_trans (mul_le_mul w q (abs_nonneg _) (by linarith [A.ppos j]))
  rw [A.psub hk hj,mul_comm (2:K),mul_assoc,mul_left_comm]
  rw [mul_div_cancel₀ _ (A.ppos j).ne']

def gap (x y k t : K) : Prop :=
  ∀ r s, A.active x r → A.active y s → r+s < k-1 ∨ t ≤ r+s

theorem prod_step (hj : A.Z j) (ht : A.Z t) (hk : A.Z k)
    (lj : 0 ≤ j) (jt : j < t) (kt : k+1 ≤ t)
    (g : A.gap x y k t) :
    A.dist ((A.trunc x j - A.trunc x (j+1))*y) t ≤ 2*A.P k := by
  by_cases d : A.trunc x j = A.trunc x (j+1)
  · rw [d,sub_self,zero_mul]
    apply le_trans (A.zero_dist ..)
    rw [abs_zero]
    linarith [A.ppos k]
  obtain ⟨r,hx,a,b⟩ := A.delta_active hj lj d
  have u : j ≤ k := by
    rcases g r 0 hx (A.origin _) with h|h <;> linarith
  have q : A.dist y (t-j) ≤ A.P (k-j) := by
    apply A.quiet (A.sub hk hj) (A.sub ht hj) (by linarith) (by linarith)
    intro s hs ls st hit
    rcases g r s hx ⟨hs,by linarith,.inr hit⟩ with h|h <;> linarith
  obtain ⟨z,hz,az,he⟩ := A.delta x hj
  rw [he]
  exact A.prod_dist hj ht k hz az q hk

theorem telescope (hx : A.Z x) (hy : A.Z y) (ht : A.Z t) (hk : A.Z k)
    (lt : 0 ≤ t) (kt : k+1 ≤ t) (g : A.gap x y k t) :
    A.dist (x*y) t ≤ t * (2*A.P k) := by
  have z : Expression A.fl A.P (fun j => A.dist ((x-A.trunc x j)*y) t) :=
    A.exp_dist (((Expression.val x).sub (A.exp_trunc (.val x) .var)).mul (.val y)) (.val t)
  have w : Expression A.fl A.P (fun j => j * (2*A.P k)) :=
    Expression.var.mul (.val _)
  have law : A.dist ((x-A.trunc x t)*y) t ≤ t * (2*A.P k) := by
    apply A.induction z w A.zero ht le_rfl lt
    · rw [A.initial hx,sub_self,zero_mul,zero_mul]
      simpa only [abs_zero] using A.zero_dist 0 t
    intro j hj lj jt ih
    have dp := A.prod_step hj ht hk lj jt kt g
    have sa := A.sum_dist ((x-A.trunc x j)*y) ((A.trunc x j-A.trunc x (j+1))*y) t
    rw [← add_mul,sub_add_sub_cancel] at sa
    rw [add_mul,one_mul]
    exact sa.trans (add_le_add ih dp)
  have ult : A.dist (A.trunc x t*y) t = 0 := by
    rw [trunc,mul_right_comm]
    exact A.dpow (A.mul (A.nearest_int ..) hy) t
  have final := A.sum_dist ((x-A.trunc x t)*y) (A.trunc x t*y) t
  rw [← add_mul,sub_add_cancel,ult,add_zero] at final
  exact final.trans law

theorem locate_mul (hx : A.Z x) (hy : A.Z y) (h : A.active (x*y) i)
    (hk : A.Z k) (lk : 2 ≤ k) (fit : (i+2)*2 < A.P k) :
    ∃ r s, A.active x r ∧ A.active y s ∧ |r+s-i| ≤ k+1 := by
  obtain ⟨hi,li,v⟩ := h
  rcases v with rfl|v
  · exact ⟨0,0,A.origin _,A.origin _,by rw [add_zero,sub_zero,abs_zero]; linarith⟩
  by_contra none
  have g : A.gap x y (i-k) (i+2) := by
    intro r s hr hs
    by_contra bad
    have a := le_of_not_gt (fun u => bad (Or.inl u))
    have b := lt_of_not_ge (fun u => bad (Or.inr u))
    exact none ⟨r,s,hr,hs,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have e := A.telescope hx hy (A.add hi A.two) (A.sub hi hk) (by linarith) (by linarith) g
  have q := mul_lt_mul_of_pos_right fit (A.ppos (i-k))
  rw [mul_assoc,←A.padd hk (A.sub hi hk),add_sub_cancel] at q
  exact (not_lt.mpr (le_trans v e)) q

end Rank.Binary
