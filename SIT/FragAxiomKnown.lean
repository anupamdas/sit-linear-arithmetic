import SIT.FragAxiomFrame
import SIT.FragNodeCertify

/-! # Lookup data for the displayed terms of a schematic axiom -/
namespace SIT.FragAxiom
open FragBuss FragNode FragNode.Pass FragPositive FragScan
open FragScan.Grammar (tallies)
open FragName.Templates (headers)
noncomputable section
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i} {hi : 1 ≤ i}
  {W : List Nat} {k : Nat} {n : D} {p t : H.ring.Word}
local notation "M" => words H hi

def Term.hit (_h : Full W k (m := M) n p t) (ρ f : Env (concrete H hi)) (a : Term) :=
  if a.flag then (M).stream.lookup t (a.eval ρ) ((M).R.word (headers W) ⋄ f a)
  else Names.graph W (M) (a.eval ρ) ((M).R.word (headers W) ⋄ f a)

def Known (h : Full W k (m := M) n p t) (ρ f : Env (concrete H hi)) (a : Term) :=
  a.hit h ρ f ∧ (a.flag → tallies.form (M) (a.eval ρ)) ∧ (¬a.flag → (a.eval ρ).isName) ∧
    (0 < a.level → (layout W).node (Names.graph W (M)) t (a.eval ρ)
      ((M).R.word (headers W) ⋄ f a))

end
end SIT.FragAxiom
