import Rank.ShelfBounds

/-! A finite enumeration of the closure. Duplicates are retained. -/

namespace Rank.Gap.Check.Shelf
open SIT

def pairs {α β : Type} (f : ℕ → α → β) (xs : List ℕ) (ys : List α) :=
  xs.flatMap (fun x => ys.map (f x))

theorem pairs_mem {α β : Type} {f : ℕ → α → β} {xs : List ℕ} {ys : List α} {z : β} :
    z ∈ pairs f xs ys ↔ ∃ x ∈ xs, ∃ y ∈ ys, f x y = z := by
  simp [pairs]

theorem pairs_length {α β : Type} (f : ℕ → α → β) (xs : List ℕ) (ys : List α) :
    (pairs f xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs h =>
    simp [pairs] at h ⊢
    rw [h,add_mul,one_mul,add_comm]

variable (parts cat : ℕ → ℕ → ℕ) (s : ℕ)

def start := (List.range (s+1)) ++ (List.range (s*s)).map (fun i => 2^i) ++
  pairs parts (List.range (8*s+1)) (List.range (8*s+1))

def level : ℕ → List ℕ
  | 0 => start parts s
  | n+1 => let xs := level n; xs ++ pairs cat xs xs

theorem level_mono {n k : ℕ} (h : n ≤ k) :
    level parts cat s n ⊆ level parts cat s k := by
  induction k,h using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ k _ ih =>
    intro x e
    rw [level]
    exact List.mem_append_left _ (ih e)

theorem level_bound (h : 2^20 ≤ s) (n : ℕ) :
    2*(level parts cat s n).length ≤ 2^((8+2*width s)*2^n) := by
  induction n with
  | zero =>
    simp only [level,start,List.length_append,List.length_range,List.length_map,pairs_length,
      pow_zero,mul_one]
    rw [pow_add,mul_comm 2 (width s),pow_mul]
    have a : s < 2 ^ width s := (FragBuss.standard_length_cut ..).mp le_rfl
    nlinarith [Nat.mul_le_mul a.le a.le]
  | succ n ih =>
    have le : 1 ≤ (level parts cat s n).length :=
      List.length_pos_of_mem (a := 0) (level_mono parts cat s (Nat.zero_le n)
        (by simp [level,start]))
    rw [pow_succ 2 n,← mul_assoc,pow_mul,level,List.length_append,pairs_length]
    nlinarith [Nat.mul_le_mul ih ih,Nat.mul_le_mul le (le_refl (level parts cat s n).length)]

theorem final_bound (h : 2^20 ≤ s) :
    (level parts cat s (depth s)).length ≤ 2^(8*s) := by
  have a := (level_bound parts cat s h (depth s)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (rows h))
  omega

end Rank.Gap.Check.Shelf
