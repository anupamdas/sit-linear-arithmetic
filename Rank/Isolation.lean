import Rank.Widths

/-!
# Obtaining the quantitative hypotheses of the gap theorem

A common exponent v comparable from below to the input logarithm is
enough for the separation of the scales. The bin widths and the complete
spectrum used for linear elimination are then constructed.
-/

namespace Rank
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {H v c : K}

structure Isolation (G : Grid A) (H : K) where
  huge : Unlimited G.L
  tiny : Tiny H G.L
  v : K
  vz : A.Z v
  growth : Modest v G.L
  large : Finset K
  root : G.R ∈ large
  top : ∀ x ∈ large, x ≤ G.R
  wide : ∀ x ∈ large, 2 * H * A.P v ≤ x
  apart : ∀ x ∈ large, ∀ y ∈ large, x < y → A.P v * x ≤ y
  split : ∀ x, G.key x → x ∈ large ∨ (0 ≤ x ∧ A.P v * x ≤ H)

namespace Isolation
variable (u : Isolation G H)

include u in
theorem hp : 0 < H := by simpa only [Nat.cast_zero,zero_mul] using u.tiny 0

theorem tiny_key (lc : 0 ≤ c) (w : A.P u.v * c ≤ H) : Tiny H (G.L*c) := by
  intro m
  rw [abs_of_nonneg (mul_nonneg (zero_le_one.trans G.nl) lc),←mul_assoc]
  rcases lc.eq_or_lt with h|h
  · rw [←h,mul_zero]
    exact u.hp
  exact (mul_lt_mul_of_pos_right (A.dominates u.vz (u.huge.down u.growth)
    u.growth m) h).trans_le w

theorem budget (m d : ℕ) :
    ∃ B, Big G B ∧ (2*((m+1:ℕ):K)*B)^(2^d) < A.P u.v := by
  let k := 2^d
  have pk : 0 < k := Nat.two_pow_pos _
  obtain ⟨t,ht,lt,e,h⟩ := A.interval_width (u.huge.down u.growth) (2*k) (by omega)
  have b := A.dy_big ht u.huge (u.growth.trans h)
  refine ⟨_,b,?_⟩
  have a : 2*((m+1:ℕ):K) < A.P t := by
    have r := lt (2*(m+1))
    rw [Nat.cast_mul,Nat.cast_ofNat] at r
    exact r.trans (by simpa only [Nat.cast_one,one_mul] using A.dominates ht lt (Modest.base _) 1)
  have q : (2*((m+1:ℕ):K)*A.P t)^k < (A.P t*A.P t)^k :=
    pow_lt_pow_left₀ (mul_lt_mul_of_pos_right a (A.ppos _)) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (A.ppos t).le) pk.ne'
  refine lt_of_lt_of_le q ?_
  rw [←pow_two,←pow_mul,←A.multiple _ ht]
  exact A.pmono (A.zmul _ ht) u.vz e

noncomputable def least : K := u.large.min' ⟨G.R,u.root⟩
theorem least_mem : u.least ∈ u.large := min'_mem ..

noncomputable def spectrum : Spectrum K where
  integer := A.Z
  zero := A.zero
  sub := A.sub
  mul := A.mul
  discrete := A.discrete
  scale x := x ∈ u.large
  b := u.least
  R := G.R
  Q := A.P u.v
  bp := lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) u.hp) (A.ppos _))
    (u.wide _ u.least_mem)
  qp := A.ppos _
  low := fun hx => min'_le _ _ hx
  high := fun hx => u.top _ hx
  apart := fun hx hy h => u.apart _ hx _ hy h

noncomputable def window : Window G H where
  S := u.spectrum
  base := u.least_mem
  top := rfl
  line := u.root
  ints := rfl
  hp := u.hp
  tiny := u.tiny
  keys c h := (u.split c h).imp_right (fun ⟨l,r⟩ => u.tiny_key l r)
  separation := u.wide _ u.least_mem
  budget := u.budget

end Isolation
end Rank
