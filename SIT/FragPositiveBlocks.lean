import SIT.FragAxiomUse
import SIT.FragAxiomLookup
import SIT.FragNodeCombineRank
import SIT.FragGBindRead

/-!
# Schematic axiom replay and the last quantified constructor

The only variable prefix needed by the construction is selected after
the finite libraries have been fixed. The entry for an axiom scheme is
read directly from the completed certificate table.
-/
namespace SIT.FragPositive.Replay
open FragBuss FragNode FragNode.Pass FragAxiom
noncomputable section
variable {i : Nat}

theorem frames (hi : 1 ≤ i) : Frames hi :=
  Scheme.use_rate hi (FragAxiom.Term.prepare hi)

def Quantified (hi : 1 ≤ i) :=
  ∃ xs, ∀ W, 0 ∉ W → Covers W xs → ∃ C,
    ∀ {D : Type} {R : Ops D} (H : R.Models i) (d : Nat) (n : D) (p : H.ring.Word),
      ProduceAllRank i C W d (words H hi) n p

theorem nodes {hi : 1 ≤ i} (guards : Quantified hi) (A : Fm) :
    ∃ xs, ∀ W, 0 ∉ W → Covers W xs → ∃ C, Nodes hi A W C := by
  obtain ⟨xs,x⟩ := combineRank hi
  obtain ⟨ys,y⟩ := guards
  refine ⟨xs ++ ys,?_⟩
  intro W hw cov
  obtain ⟨E,m⟩ := x W hw (fun j h => cov j (List.mem_append_left _ h))
  obtain ⟨C,f⟩ := y W hw (fun j h => cov j (List.mem_append_right _ h))
  refine ⟨E+C,?_⟩
  intro D R H p _ n
  exact m C H (radius A) n p (f H _ n p)

end
end SIT.FragPositive.Replay
