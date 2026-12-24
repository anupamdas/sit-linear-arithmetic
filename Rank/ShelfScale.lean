import Rank.ShelfBounds

/-! Capacity for a catalog and a table with five labels per catalog slice. -/

namespace Rank.Gap.Check.Shelf
open SIT

def cap (b : ℕ) := ((b*b)*(b*b))*((b*b)*(b*b))

theorem enough {s : ℕ} (h : 2^20 ≤ s) :
    let b := 2^(8*s)
    s*s ≤ b ∧ 8*s ≤ b ∧ 8 ≤ b := by
  have g : s < 2^s := Nat.lt_two_pow_self
  have e : 8*s < 2^(8*s) := Nat.lt_two_pow_self
  refine ⟨?_,e.le,by omega⟩
  have p := Nat.mul_le_mul g.le g.le
  rw [← pow_add] at p
  exact p.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

theorem room_catalog {b : ℕ} (a : 8 ≤ b) : b*b+1 ≤ cap b+1 := by
  have q : 1 ≤ b*b := by nlinarith
  have t := Nat.mul_le_mul_left (b*b) q
  rw [mul_one] at t
  exact Nat.add_le_add_right (t.trans (by unfold cap; nlinarith)) _

theorem room_labels {b u r : ℕ} (a : 8 ≤ b) (e : u ≤ b) (f : r ≤ b*b+1) :
    5*(r + r*((u+1)*(u+1))) ≤ cap b+1 := by
  have l : r ≤ 2*(b*b) := by nlinarith
  have q : 1+(u+1)*(u+1) ≤ 5*(b*b) := by
    nlinarith [Nat.mul_le_mul e e]
  have z : 50 ≤ (b*b)*(b*b) := by
    have r : 8*8 ≤ b*b := Nat.mul_le_mul a a
    exact le_trans (by decide : 50 ≤ (8*8)*(8*8)) (Nat.mul_le_mul r r)
  have x := Nat.mul_le_mul l q
  have y := Nat.mul_le_mul_right ((b*b)*(b*b)) z
  unfold cap
  nlinarith only [x,y]

theorem scale (s : ℕ) :
    ∃ t : ℕ, width (width t) ≤ 8*s+1 ∧ width t = 2^(8*s) := by
  let b := 2^(8*s)
  have p : 0 < 2 ^ b := Nat.two_pow_pos _
  have g : width (2^b - 1) = b :=
    ((FragBuss.standard_jump b (2^b-1)).mpr (Nat.sub_add_cancel p)).1
  refine ⟨_,?_,g⟩
  rw [g]
  exact (FragBuss.standard_length_cut ..).mpr (Nat.pow_lt_pow_right (by decide)
    (Nat.lt_succ_self _))

theorem piece_width {x j u : ℕ} (h : width x ≤ j) (g : j ≤ u) : width (x+2^j) ≤ u+20 := by
  have a := (FragBuss.standard_length_cut x j).mp h
  have b : x+2^j < 2^(j+1) := by rw [pow_succ]; omega
  exact (FragBuss.standard_length_cut ..).mpr (lt_of_lt_of_le b
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Rank.Gap.Check.Shelf
