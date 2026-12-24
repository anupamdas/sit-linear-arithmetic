import Pair.Positive
import SIT.SharpGraph

/-!
# Internal uniqueness of the proof check on all inputs

The relational graph places the proof in variable 3 and the proposed
conclusion in variable 2. Both are bound here. Agreement is required
on every assignment in every model in the indicated class, including
assignments that do not encode well-formed words.
-/
namespace Rank.PairScan.Compare
open SIT SIT.Semantics SIT.Form

variable {t u : Graph.Test}

theorem closed (t u : Graph.Test) (j : ℕ) :
    (all 3 (all 2 (iff t.check u.check))).Fresh j := by
  by_cases h3 : j = 3
  · exact Or.inl h3
  by_cases h2 : j = 2
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr ⟨t.fresh j h2 h3, u.fresh j h2 h3⟩)

theorem zero {P : Sharp.Relation} (ht : Sharp.Exact P t.check) (hu : Sharp.Exact P u.check) :
    Sharp.T0.Proves (all 3 (all 2 (iff t.check u.check))) := by
  apply (Sharp.World.equivalent (A := all 3 (all 2 (iff t.check u.check))) ⟨t.wf,u.wf⟩).mpr
  intro m σ p a
  let τ := set (set σ 3 p) 2 a
  exact (ht m τ).trans (hu m τ).symm

theorem positive {i : ℕ} (hi : 1 ≤ i) {P : FragU.Relation}
    (ht : FragU.Exact P t.check) (hu : FragU.Exact P u.check) :
    (FragPositive.T i).Proves (all 3 (all 2 (iff t.check u.check))) := by
  apply (FragPositive.equivalent hi (A := all 3 (all 2 (iff t.check u.check)))
    ⟨t.wf,u.wf⟩).mpr
  intro D R H σ p a
  let m := FragCheck.Concrete.model H hi
  let τ := set (set σ 3 p) 2 a
  exact (ht m τ).trans (hu m τ).symm

end Rank.PairScan.Compare
