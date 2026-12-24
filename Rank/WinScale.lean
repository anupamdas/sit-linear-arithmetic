import Rank.CheckRefute

/-!
For a fixed certificate, the cost of the final detachment stays below the
diagonal bound. The additional proof can have any standard exponent at the
logarithmic scale. All lengths here are lengths in the source model.
-/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} [Engine.Wide m] {x y z n : m.X}

open Rank.Print Form


theorem win_len (h : Large s) : Large (m.R.len s) := by
  intro i
  have p : twoPow (i:m.X) = ((2^i : ℕ) : m.X) := by
    induction i with
    | zero => rw [Nat.cast_zero,twoPow_zero,pow_zero,Nat.cast_one]
    | succ i e => rw [Nat.cast_succ,twoPow_succ,e,pow_succ',Nat.cast_mul,Nat.cast_ofNat]
  by_contra v
  exact ((le_twoPow ..).mp (le_of_not_gt v)) (by rw [p]; exact (h (2^i)).le)

theorem win_small (h : Large s) (k : ℕ) : m.R.len s * (k:m.X) ≤ s := by
  have u : 4*(k:m.X) < m.R.len s := by simpa using win_len h (4*k)
  have t : 2*(k:m.X)+1 ≤ m.R.len s := by counting [nn (k:m.X),step u]
  obtain ⟨r,z⟩ := diff t
  have c : twoPow (2*(k:m.X)+r) ≤ s := by
    by_contra v
    have q := (le_twoPow ..).mpr (lt_of_not_ge v)
    counting
  rw [twoPow_add] at c
  have e (x : m.X) : x+1 ≤ twoPow x := by
    have y := lle_self (twoPow x)
    rwa [twoPow_len] at y
  have f : m.R.len s ≤ 2*(r+1) := by counting [step u]
  refine (mul_le_mul_of_nonneg_right f (nn _)).trans ?_
  rw [show 2*(r+1)*(k:m.X) = (2*k)*(r+1) from by ring]
  exact (mul_le_mul (le_self_add.trans (e _)) (e _) (nn _) (nn _)).trans c

omit [Engine.Wide m] in
theorem win_scale (h : Large s) (k : ℕ) : Large (s*((k+1:ℕ):m.X)) := by
  intro i
  rw [Nat.cast_succ,mul_add,mul_one]
  exact (h i).trans_le le_add_self

omit [Engine.Wide m] in
theorem win_tiny (h : Tiny (s*(k:m.X)) x) : Tiny s x := by
  obtain ⟨j,l⟩ := h
  exact ⟨k*j,by rw [Nat.cast_mul,← mul_assoc]; exact l⟩

theorem win_budget {u v : T m} (h : Large s) (a : Budget (twoPow (s*(k:m.X))) u)
    (b : Brief (m.R.len s) (im u v)) (t : Formed v) :
    ∃ w, m.R.len (m.R.len w.code) ≤ s*((k+2:ℕ):m.X) ∧ proves w v := by
  obtain ⟨j,p⟩ := b.budget
  have c := (p.mono (twoPow_mono (win_small h j))).mp a t
  obtain ⟨w,z,g⟩ := c
  refine ⟨w,?_,g⟩
  let r := s*(k:m.X)+s
  have a1 : twoPow (s*(k:m.X)) ≤ twoPow r := twoPow_mono le_self_add
  have b1 : twoPow s ≤ twoPow r := twoPow_mono le_add_self
  have e : 1 ≤ twoPow r := pos_iff.mp (twoPow_pos _)
  have j : 6 ≤ s := by simpa using (h 6).le
  rw [word_len,Nat.cast_add,Nat.cast_ofNat,mul_add,le_twoPow]
  have low : 4*size w+1 < twoPow (r+5) := by
    rw [twoPow_add,show (5:m.X)=1+1+1+1+1 from by norm_num,
      twoPow_succ,twoPow_succ,twoPow_succ,twoPow_succ,twoPow_one]
    counting
  exact low.trans_le (twoPow_mono (by unfold r; counting))

end
end Rank.Gap.Check
