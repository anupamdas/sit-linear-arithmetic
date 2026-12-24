import SIT.FragNat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Storage bound for a binary closure iterated through three length functions. -/

namespace Rank.Gap.Check.Shelf
open SIT

abbrev width := FragBuss.standard.len
def depth (s : ℕ) := width (width (width s)) + 4

theorem len_le (n : ℕ) : width n ≤ n :=
  (FragBuss.standard_length_cut ..).mpr Nat.lt_two_pow_self

theorem power_le (n : ℕ) : 2^width n ≤ 2*n+1 := by
  cases h : width n with
  | zero => simp
  | succ k =>
    have e : 2^k ≤ n := le_of_not_gt (fun b => by
      have l := (FragBuss.standard_length_cut n k).mpr b
      change width n ≤ k at l
      omega)
    rw [pow_succ 2]
    omega

private theorem square_le (n : ℕ) (h : 20 ≤ n) : 64*n^2 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ 2]
    nlinarith [Nat.mul_le_mul h h]

theorem width_big {s : ℕ} (h : 2^20 ≤ s) : 20 ≤ width s := by
  have t := (FragBuss.standard_length_cut s (width s)).mp le_rfl
  by_contra b
  exact (not_lt.mpr ((Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_ge b)).trans h)) t

theorem rows {s : ℕ} (h : 2^20 ≤ s) : (8 + 2*width s)*2^depth s ≤ 8*s := by
  have l := width_big h
  have a : 2^depth s ≤ 48*width s := by
    rw [depth,pow_add]
    have b := power_le (width (width s))
    have c := len_le (width s)
    omega
  have f : 8 + 2*width s ≤ 3*width s := by omega
  have d := square_le _ l
  have e := power_le s
  nlinarith only [Nat.mul_le_mul f a,d,e,h]

theorem depth_le (s : ℕ) : depth s ≤ s+4 :=
  Nat.add_le_add_right ((len_le _).trans ((len_le _).trans (len_le _))) _

theorem count_le {s r : ℕ} (h : 2^20 ≤ s) (a : r ≤ 2^(8*s)) :
    (depth s + 1)*r + (2^(8*s)+1) ≤ 2^(8*s)*2^(8*s)+1 := by
  have f : depth s + 2 ≤ 2^(8*s) := by
    have d := depth_le s
    have p : 8*s < 2^(8*s) := Nat.lt_two_pow_self
    omega
  have e := Nat.mul_le_mul_left (depth s + 1) a
  nlinarith only [e,Nat.mul_le_mul_right (2^(8*s)) f]

end Rank.Gap.Check.Shelf
