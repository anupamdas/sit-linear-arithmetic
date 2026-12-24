import Pair.Result
import Rank.WholeCross

/-!
# Internal agreement with the directory checkers

The variables bound by each theorem are the raw proof and the proposed
conclusion. All inputs are covered. In the last theorem the proofs being
checked belong to the polynomial-induction calculus, while the theory
proving the equivalence still has successor induction.
-/
namespace Rank.PairScan
open SIT SIT.Semantics SIT.Form SIT.FragPositive Blocks.Parser
noncomputable section

private theorem positive_directory (j : ℕ) {u : Graph.Test}
    (hu : FragPresentation.Modal.Reads FragU.cleanLength (Nat.succ_pos j) u) :
    (T (j+1)).Proves (all 3 (all 2 (iff (test (j+1)).check u.check))) := by
  have ht : FragPresentation.Modal.Reads FragU.cleanLength (Nat.succ_pos j) (test (j+1)) :=
    Positive.reads (t := test (j+1)) census_eq (Nat.succ_pos j) (posRep j).reads
  apply (FragPositive.equivalent (Nat.succ_pos j)
    (A := all 3 (all 2 (iff (test (j+1)).check u.check)))
    ⟨(test (j+1)).wf,u.wf⟩).mpr
  intro D R H σ p a
  let τ := set (set σ 3 p) 2 a
  have l := length_meaning H (Nat.succ_pos j)
  exact (ht H l τ).trans (hu H l τ).symm

theorem T_compare_whole (i : ℕ) :
    (T i).Proves (all 3 (all 2 (iff (test i).check (Flat.printed (.ind i)).check))) := by
  cases i with
  | zero =>
    exact Compare.zero (t := test 0) (u := Flat.printed (.ind 0)) Zero.reads Whole.zero_read
  | succ j => exact positive_directory j (Whole.read (Nat.succ_pos j))

theorem T_compare_segmented (i : ℕ) :
    (T i).Proves (all 3 (all 2 (iff (test i).check (printed (.ind i)).check))) := by
  cases i with
  | zero =>
    exact Compare.zero (t := test 0) (u := printed (.ind 0)) Zero.reads Print.zero_read
  | succ j => exact positive_directory j (Rank.Positive.read (Nat.succ_pos j))

theorem T_compare_pind (i : ℕ) :
    (T i).Proves (all 3 (all 2 (iff (Flat.printed .pind).check (printed .pind).check))) := by
  apply (Blocks.T_iff i (a := all 3 (all 2
    (iff (Flat.printed .pind).check (printed .pind).check)))
    ⟨(Flat.printed .pind).wf,(printed .pind).wf⟩).mpr
  intro D R H σ p a
  let m := Sharp.World.ofModels (H.weaken (Nat.zero_le i))
  let τ := set (set σ 3 p) 2 a
  have e := Whole.same (Print.halfRating (m := Engine.ofSharp m) m.h) (τ 3) (τ 2)
  exact (Flat.reads .pind (Print.world m) τ).trans
    (e.trans (reads .pind (Print.world m) τ).symm)

end
end Rank.PairScan
