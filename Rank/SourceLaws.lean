import Rank.SourceLawsProof

/-!
Standard realization of the finite table requirements.
The universe can be any set of codes. Restrict each genuine grammatical
predicate and the prescribed closed theory to that set.
-/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {Γ : Frame} {s : m.X}

open Rank.Print Form

theorem standard_spec {Δ : Fm → Prop} (d : Blocks.Closed Δ) (ps fs : List Fm)
    (y : ∀ a ∈ ps, Δ a) (n : ∀ a ∈ fs, ¬Δ a) : SourceStock (spec ps fs) := by
  intro U
  refine ⟨Real.own Δ U,Real.domain _ _,fun _ _ => Real.index_bound,Real.named _ _,?_,
    Real.axioms d _,?_,?_⟩
  · intro x _ y _ z _
    exact ⟨Real.atom _ _ _ _ _,Real.log _ _ _ _ _,Real.steps d _ _ _⟩
  · intro A h a
    exact ⟨a.1,A,std_cast _,y _ h⟩
  intro A h e
  rw [std_cast] at e
  exact n A h (Real.record e)

end
end Rank.Gap.Check
