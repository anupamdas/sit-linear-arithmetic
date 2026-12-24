import Rank.Windows

/-!
# Choosing binary scales and bin widths

Larger than every standard integer is an external hypothesis on a
single length. The remaining growth estimates use only powers of two,
integer parts and the restricted comparison induction in the ambient
field.
-/

namespace Rank

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {a b x : K}

def Unlimited (x : K) := ∀ m : ℕ, (m:K) < x

namespace Unlimited

omit [IsStrictOrderedRing K] in
theorem pos (h : Unlimited x) : 0 < x := by simpa only [Nat.cast_zero] using h 0

omit [IsStrictOrderedRing K] in
theorem big (h : Unlimited x) : 1 < x := by simpa only [Nat.cast_one] using h 1

omit [IsStrictOrderedRing K] in
theorem mono (h : Unlimited x) (e : x ≤ a) : Unlimited a :=
  fun m => (h m).trans_le e

theorem down (h : Unlimited x) (e : Modest a x) : Unlimited a := by
  obtain ⟨m,w⟩ := e
  intro n
  by_contra hn
  have l := mul_le_mul_of_nonneg_left (le_of_not_gt hn) (Nat.cast_nonneg m)
  have v := h (m*n)
  rw [Nat.cast_mul] at v
  linarith

end Unlimited

namespace Binary
variable (A)

theorem square (hx : A.Z x) (e : 4 ≤ x) : x*x ≤ A.P x := by
  have four : A.Z 4 := by simpa only [Nat.cast_ofNat] using A.cast 4
  apply A.induction (.mul .var .var) (.exp .var) four hx (by norm_num) e
  · have u : A.P 4 = 16 := by
      have v := A.pjump A.two
      rw [A.ptwo] at v
      norm_num at v
      exact v
    rw [u]
    norm_num
  intro i hi l _ ih
  have q := mul_nonneg (show 0 ≤ i-4 by linarith) (show 0 ≤ i by linarith)
  rw [A.psucc hi]
  linarith

theorem zmul (n : ℕ) (h : A.Z x) : A.Z ((n:K)*x) := A.mul (A.cast _) h

theorem multiple (n : ℕ) (h : A.Z x) : A.P ((n:K)*x) = (A.P x)^n := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,A.pzero,pow_zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,A.padd (A.zmul n h) h,ih,pow_succ]

theorem dominates (h : A.Z x) (lg : Unlimited x) (m : Modest x a) (j : ℕ) :
    (j:K)*a < A.P x := by
  obtain ⟨k,e⟩ := m
  have u := lg (j*k)
  rw [Nat.cast_mul] at u
  have v := mul_lt_mul_of_pos_right u lg.pos
  rw [mul_assoc] at v
  have h4 := lg 4
  rw [Nat.cast_ofNat] at h4
  exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)) v).trans_le
    (A.square h h4.le)

theorem dy_big (h : A.Z x) (lg : Unlimited G.L) (m : Modest x G.L) :
    Big G (A.P x) := by
  have gx := lg.down m
  have lb := A.pge h gx.pos.le
  refine ⟨⟨x,h,rfl⟩,lb,fun j => (A.dominates h gx m j).le,?_⟩
  rintro y ⟨n,e⟩
  obtain ⟨k,l⟩ := m
  have u : (n:K) ≤ A.P x := (gx n).le.trans
    (by simpa only [Nat.cast_one,one_mul] using (A.dominates h gx (Modest.base _) 1).le)
  have q : G.n ≤ (A.P x)^k := by
    rw [← A.multiple _ h]
    exact G.limit.le.trans (A.pmono G.lZ (A.zmul _ h) l)
  have z := mul_le_mul u q (zero_le_one.trans G.one_n) (A.ppos _).le
  rw [mul_comm (A.P x),←pow_succ] at z
  exact ⟨k+1,e.trans z⟩

theorem interval_width (h : Unlimited x) (n : ℕ) (e : 0 < n) :
    ∃ t, A.Z t ∧ Unlimited t ∧ (n:K)*t ≤ x ∧ Modest t x := by
  let t := A.fl (x/(n:K))
  have p : 0 < (n:K) := Nat.cast_pos.mpr e
  have l : t * (n:K) ≤ x := (le_div_iff₀ p).mp (A.floor_le _)
  have u : x < (t+1)*(n:K) := (div_lt_iff₀ p).mp (A.floor_gt _)
  have gt : Unlimited t := by
    intro k
    have y := h ((k+1)*n)
    rw [Nat.cast_mul,Nat.cast_succ] at y
    have fe : (k:K)+1 < t+1 := lt_of_mul_lt_mul_right (y.trans u) p.le
    linarith
  refine ⟨t,A.floor_int _,gt,by rwa [mul_comm],2*n,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith [mul_lt_mul_of_pos_right gt.big p]

end Binary
end Rank
