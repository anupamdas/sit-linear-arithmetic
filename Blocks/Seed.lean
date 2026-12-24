import Blocks.Runs

/-!
# Proximity of keys forces a specific initial string

A single numerical comparison with any positive piece forces both
the depth and the first d digits. Here q is the desired resolution
parameter, and the multiplicative tolerance is 2^(2^q).
-/

namespace Blocks.Rank
open Blocks.Search

def tol (q : Nat) := 2^(2^q)
def reserve (d : Nat) := d + (1+5*2^d)

def Near (q x y : Nat) := x+16 < tol q * (y+33) ∧ y+16 < tol q * (x+33)

variable {q i d m n h : Nat} {xs ys : List Digit}

theorem tol_mono (g : m ≤ n) : tol m ≤ tol n :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) g)

theorem Near.symm {x y : Nat} (h : Near q x y) : Near q y x := And.symm h

theorem Near.depth_eq (g : Near q (key xs) (key ys))
    (hx : q ≤ xs.length) (hy : q ≤ ys.length) : xs.length = ys.length := by
  rcases Nat.lt_trichotomy xs.length ys.length with l|e|r
  · exact False.elim (Nat.not_lt_of_le
      (Nat.le_trans (Nat.mul_le_mul_right _ (tol_mono hx)) (depth_gap l)) g.2)
  · exact e
  · exact False.elim (Nat.not_lt_of_le
      (Nat.le_trans (Nat.mul_le_mul_right _ (tol_mono hy)) (depth_gap r)) g.1)

theorem Near.no_less (g : Near q (key xs) (key ys))
    (len : xs.length = ys.length)
    (same : xs.take i = ys.take i)
    (cap : reserve d + q ≤ xs.length) (hi : i < d)
    (hx : i < xs.length) (hy : i < ys.length) : ¬ xs[i] < ys[i] := by
  intro e
  let j := 1+5*2^d
  let k := xs.length-(i+1)-j
  have hq : q ≤ k := by unfold reserve at cap; unfold k j; omega
  have hj : key (xs.take i ++ [xs[i]])+33 ≤ 2^j := by
    apply Nat.le_trans (key_estimate _).2
    apply Nat.pow_le_pow_right (by decide)
    unfold j
    rw [List.length_append,List.length_take_of_le (Nat.le_of_lt hx)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi)) _
  have hu := digit_separation (a := xs.take i) (p := xs.drop (i+1))
    (q := ys.drop (i+1)) (k := k) e hj
    (by rw [List.length_drop,List.length_drop,len])
    (by unfold reserve at cap; unfold k j; rw [List.length_drop]; omega)
  rw [List.getElem_cons_drop hx,List.getElem_cons_drop hy,List.take_append_drop,
    same,List.take_append_drop] at hu
  exact Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_right _ (tol_mono hq)) hu) g.2

theorem Near.prefix (g : Near q (key xs) (key ys))
    (hx : reserve d + q ≤ xs.length) (hy : reserve d + q ≤ ys.length) :
    xs.length = ys.length ∧ xs.take d = ys.take d := by
  have len := g.depth_eq (by omega) (by omega)
  refine ⟨len,?_⟩
  suffices ∀ i, i ≤ d → xs.take i = ys.take i by exact this d (Nat.le_refl d)
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have hh := ih (by omega)
    have a : i < xs.length := by unfold reserve at hx; omega
    have b : i < ys.length := by omega
    have h1 := g.symm.no_less len.symm hh.symm hy hi b a
    have h2 := g.no_less len hh hx hi a b
    have e : xs[i] = ys[i] := Fin.ext (Nat.le_antisymm
      (Nat.le_of_not_gt h1) (Nat.le_of_not_gt h2))
    rw [List.take_add_one,List.take_add_one,List.getElem?_eq_getElem a,
      List.getElem?_eq_getElem b,e,hh]

theorem bits_mono (h : m ≤ n) : bits m ≤ bits n := by
  by_cases e : m = 0
  · subst m; exact Nat.le_trans (bits_le 0) (bits_pos n)
  exact (Nat.log2_lt e).mpr (Nat.lt_of_le_of_lt h (bits_up _))

theorem level (g : 16*2^h ≤ bits n) : h ≤ piece (bits n) := by
  apply Nat.le_of_not_gt
  intro h'
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) h'
  rw [Nat.pow_succ] at hh
  have := piece_hi (bits n)
  omega

def price (h : Nat) := 2^(16*2^h-1)-1

theorem price_pos (h : Nat) : 0 < price h := by
  have p := Nat.one_le_two_pow (n := h)
  have : 1 < 2^(16*2^h-1) :=
    Nat.one_lt_two_pow (by omega)
  unfold price
  omega

theorem pays (g : 1 < piece (bits (m+1))) : price (piece (bits (m+1))) ≤ m := by
  have hh := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.sub_le_sub_right (piece_lo g) 1)) (bits_lo (Nat.succ_ne_zero m))
  unfold price
  omega

end Blocks.Rank

