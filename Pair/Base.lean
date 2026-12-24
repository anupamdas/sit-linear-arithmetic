import Rank.OldCounts

/-! Pairwise halving with disjoint dyadic rows on two bit tapes. -/
namespace Rank.PairScan
open SIT Engine
noncomputable section
open Classical
variable {m : Engine}

def width (n i : m.X) := m.R.msp n i

def unitBit (m : Engine) (p : Prop) : m.X := if p then 1 else 0

def hi (n u i j : m.X) :=
  ∃ k, k ≤ 2*n ∧ k+j+1=2*width n i ∧ Sharp.Bit m.R u (2*k)

def carry (n u i j : m.X) :=
  0 < j ∧ ∃ k, k ≤ 2*n ∧ k+j=2*width n i ∧ Sharp.Bit m.R u (2*k+1)

def extra (n u i : m.X) :=
  2*width n (i+1) < width n i ∧ hi n u i (2*width n (i+1))

structure Tape (n : m.X) (P : m.X → Prop) (u : m.X) : Prop where
  size : m.R.len u ≤ 4*n
  first : ∀ j, j < n → (hi n u 0 j ↔ P j)
  step : ∀ i, i < m.R.len n → ∀ j, j < width n (i+1) →
    2*unitBit m (hi n u (i+1) j) + unitBit m (carry n u (i+1) (j+1)) =
    unitBit m (hi n u i (2*j)) + unitBit m (hi n u i (2*j+1)) +
    unitBit m (carry n u (i+1) j)

structure Totals (n u : m.X) (K : m.X → m.X) : Prop where
  bound : ∀ i, i ≤ m.R.len n → K i ≤ width n i
  step : ∀ i, i < m.R.len n →
    K i = 2*K (i+1) + unitBit m (carry n u (i+1) (width n (i+1))) + unitBit m (extra n u i)

theorem width_zero (n : m.X) : width n 0 = n := m.basic.msp_zero _
theorem width_le (n i : m.X) : width n i ≤ n := Blocks.Weak.msp_le m.basic ..
theorem width_cases (n i : m.X) :
    width n i = 2*width n (i+1) ∨ width n i = 2*width n (i+1)+1 := by
  unfold width
  rw [show m.R.msp n (i+1) = m.R.half (m.R.msp n i) from m.basic.msp_succ .., two_mul]
  exact ((m.basic.half_iff _ (m.R.msp n i)).mp rfl).imp Eq.symm Eq.symm

end
end Rank.PairScan
