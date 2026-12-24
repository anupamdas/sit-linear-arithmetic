import Rank.LedgerCore

namespace Rank.Gap.Check
open SIT Engine

instance stdWide : Engine.Wide std where
  upper := std_upper
  short x := by
    let n : ℕ := x
    refine ⟨(2^n : ℕ),?_⟩
    change n ≤ FragBuss.standard.len (2^n)
    by_contra b
    exact (Nat.lt_irrefl _) ((FragBuss.standard_length_cut (2 ^ n) n).mp (le_of_not_ge b))

end Rank.Gap.Check
