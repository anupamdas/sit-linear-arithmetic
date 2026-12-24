import Rank.TwinSeparation

/-! # Consistency is ordered while the two internal SIT statements vary independently. -/

namespace Rank.Joint

open SIT SIT.Semantics SIT.Form Blocks Blocks.Parser
open Rank.Segmented (D)
noncomputable section

theorem consistency_strict :
    Proves S (imp (Con D) (Con F)) ∧ ¬Proves S (imp (Con F) (Con D)) := by
  constructor
  · apply Blocks.complete (a := imp (Con D) (Con F)) ⟨B_wf _ _,B_wf _ _⟩
    exact fun _ h σ d f => d (sound h (Whole.flat_to_segmented bot) σ f)
  · obtain ⟨_,⟨x⟩,M,d,f,g⟩ := Face.distinguish
    exact fun p => sound d p (fun _ => x) (f _) (g _)

def polarity (b : Bool) (a : Fm) := if b then a else neg a

/-- Order of the two Boolean arguments is whole-word, then segmented.
All four models satisfy both consistency assertions. -/
theorem four_outcomes (u v : Bool) :
    ∃ (Z : Type) (_ : Nonempty Z) (M : Str Z), RelModels M ∧ Safe M ∧
      M.Valid (polarity u (sit F)) ∧ M.Valid (polarity v (sit D)) := by
  cases u <;> cases v
  · obtain ⟨Z,h,M,d,x,y⟩ := common_countermodel
    exact ⟨Z,h,M,d,⟨x.1,y.1⟩,fun σ p => p (x.1 σ) (x.2.1 σ),
      fun σ p => p (y.1 σ) (y.2.1 σ)⟩
  · obtain ⟨Z,h,M,d,s,a,b,_⟩ := segmented_only
    exact ⟨Z,h,M,d,s,b,a⟩
  · exact flat_only
  · exact ⟨ℕ,inferInstance,FragBuss.standard.graphs,standard_models,
      ⟨Whole.correct.con,Print.correct.con⟩,
      fun σ _ p => flat_no_con ((Whole.correct _ σ).mp p),
      fun σ _ p => Segmented.S_con_independent.1 ((Print.correct _ σ).mp p)⟩

end
end Rank.Joint
