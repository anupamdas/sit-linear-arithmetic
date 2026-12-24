import Blocks.Growth

/-!
# Bit capacity of the lookup array

The end offset includes the entire final counter, not just its starting
address. The estimates also bound the small list of all intermediate keys.
-/

namespace Blocks.Rank
open Blocks.Search

def piece (e : Nat) := max 1 (bits e - 5)
def cw (h : Nat) := bits (3*h+1) + 1
def addr (h c j : Nat) := cw h * pair c j
def upto (h : Nat) := 12*(2^h-1)

variable {e h n j : Nat} {p : List Digit}

theorem bits_le (n : Nat) : bits n ≤ n+1 :=
  Nat.succ_le_succ (Nat.log2_le_self _)

theorem piece_pos (e : Nat) : 1 ≤ piece e := Nat.le_max_left _ _

theorem piece_on (h : 1 < piece e) : bits e = piece e+5 := by
  unfold piece at *
  omega

theorem piece_lo (h : 1 < piece e) : 16*2^piece e ≤ e := by
  have a := piece_on h
  have ne : e ≠ 0 := by intro he; have := bits_le e; omega
  have b := bits_lo ne
  rw [a,show piece e+5-1 = 4+piece e by omega,Nat.pow_add] at b
  exact b

theorem piece_hi (e : Nat) : e < 32*2^piece e := by
  have h : bits e ≤ 5+piece e := by unfold piece; omega
  have v := Nat.lt_of_lt_of_le (bits_up e) (Nat.pow_le_pow_right (by decide) h)
  rw [Nat.pow_add] at v
  exact v

theorem key_field (p : List Digit) : key p < 2^(6*2^p.length) := by
  have h := Nat.one_le_two_pow (n := p.length)
  have u := (key_estimate p).2
  exact Nat.lt_of_lt_of_le (show key p < 2^(1+5*2^p.length) by omega)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem upto_zero : upto 0 = 0 := rfl
theorem upto_step (j : Nat) : upto (j+1) = upto j + 6*2^(j+1) := by
  rw [upto,upto,Nat.pow_succ']
  have := Nat.one_le_two_pow (n := j)
  omega

theorem upto_lt (h : 1 < piece e) : upto (piece e) < e := by
  have := piece_lo h
  unfold upto
  have := Nat.one_le_two_pow (n := piece e)
  omega

theorem cw_le (h : Nat) : cw h ≤ 2^(2*2^h) := by
  have := Nat.lt_two_pow_self (n := h)
  have x : cw h ≤ 4*2^h := by
    unfold cw
    have := bits_le (3*h+1)
    omega
  rw [show 4 = 2^2 by rfl,← Nat.pow_add] at x
  exact Nat.le_trans x (Nat.pow_le_pow_right (by decide) (by omega))

theorem field_end (p : List Digit) (hj : j ≤ p.length) :
    addr p.length (key p) j + cw p.length ≤
      2^(2 + 12*2^p.length) := by
  have u := Nat.le_trans (Nat.mul_le_mul_left 152 hj) (key_linear p)
  have off : pair (key p) j+1 ≤ (key p+33)^2 := pair_offset _ _ u
  have up := Nat.le_trans off (Nat.pow_le_pow_left (key_estimate p).2 2)
  rw [addr,← Nat.mul_succ]
  apply Nat.le_trans (Nat.mul_le_mul (cw_le _) up)
  rw [← Nat.pow_mul,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem cap (h : 1 < piece (bits n)) (hp : p.length = piece (bits n))
    (hj : j ≤ p.length) :
    addr p.length (key p) j + cw p.length ≤ n := by
  have he := piece_lo h
  have hn : n ≠ 0 := by
    intro hn
    have := bits_le n
    have := Nat.one_le_two_pow (n := piece (bits n))
    omega
  apply Nat.le_trans (field_end p hj)
  apply Nat.le_trans _ (bits_lo hn)
  rw [hp]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.one_le_two_pow (n := piece (bits n))
  omega

theorem key_lo (hp : p.length = piece (bits n)) : n < (key p)^16 := by
  have h := piece_pos (bits n)
  have a := key_linear p
  have b := (key_estimate p).1
  rw [Nat.pow_add] at b
  have lb : 2^(3*2^p.length) ≤ key p := by
    have : 2^1 = 2 := rfl
    omega
  apply Nat.lt_of_lt_of_le (bits_up _)
  apply Nat.le_trans _ (Nat.pow_le_pow_left lb 16)
  rw [← Nat.pow_mul,hp]
  apply Nat.pow_le_pow_right (by decide)
  have := piece_hi (bits n)
  omega

theorem key_hi (h : 1 < piece (bits n)) (hp : p.length = piece (bits n)) :
    (key p)^16 ≤ 2^21*n^5 := by
  have he := piece_lo h
  have hn : n ≠ 0 := by
    intro hn
    have := bits_le n
    have := Nat.one_le_two_pow (n := piece (bits n))
    omega
  have u : key p ≤ 2^(1+5*2^p.length) := Nat.le_trans
    (Nat.le_add_right _ 33) (key_estimate p).2
  apply Nat.le_trans (Nat.pow_le_pow_left u 16)
  apply Nat.le_trans _ (Nat.mul_le_mul_left (2^21) (Nat.pow_le_pow_left (bits_lo hn) 5))
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,hp]
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem address_formula (h c j : Nat) :
    addr h c j = cw h * tri c + (cw h*j)*c + cw h*(tri j+j) := by
  rw [addr,pair_formula,Nat.mul_add,Nat.mul_add,Nat.mul_assoc]

theorem address_step (h c j : Nat) :
    addr h c (j+1) = addr h c j + cw h * (c+j+2) := by
  rw [addr,addr,pair_step,show pair c j+c+j+2 = pair c j+(c+j+2) by omega,
    Nat.mul_add]

theorem entries_disjoint {c c' j' : Nat} (hk : c ≠ c' ∨ j ≠ j') :
    addr h c j + cw h ≤ addr h c' j' ∨ addr h c' j' + cw h ≤ addr h c j := by
  have hne : pair c j ≠ pair c' j' := fun h =>
    hk.elim (fun g => g (pair_inj h).1) (fun g => g (pair_inj h).2)
  rw [addr,addr,← Nat.mul_succ,← Nat.mul_succ]
  exact (Nat.lt_or_gt_of_ne hne).imp (Nat.mul_le_mul_left _) (Nat.mul_le_mul_left _)

end Blocks.Rank

