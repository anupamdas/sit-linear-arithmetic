import Pair.TapeRec

/-! Unary result masks for halving. On a given row every position before
the answer is marked. All row equations can be checked locally. -/

namespace Rank.PairScan
open SIT Engine
noncomputable section
variable {m : Engine} {n i j r d u v z : m.X} {P : m.X → Prop}

def mark (n v i j : m.X) :=
  ∃ k, k ≤ 2*n ∧ k+j+1=2*width n i ∧ Sharp.Bit m.R v k

def field (n v i r : m.X) :=
  r ≤ width n i ∧ ∀ j, j < width n i → (mark n v i j ↔ j < r)

/-- Only u and v are long witnesses. All tests after them are sharp. -/
def Answer (n u v z : m.X) :=
  m.R.len v ≤ 2*n ∧ field n v 0 z ∧ field n v (m.R.len n) 0 ∧
  ∀ i, i < m.R.len n → ∃ r, r ≤ n ∧ ∃ s, s ≤ n ∧
    field n v i r ∧ field n v (i+1) s ∧
    r = 2*s + unitBit m (carry n u (i+1) (width n (i+1))) + unitBit m (extra n u i)

def Value (n : m.X) (P : m.X → Prop) (z : m.X) :=
  ∃ u v, Tape n P u ∧ Answer n u v z

end
end Rank.PairScan
