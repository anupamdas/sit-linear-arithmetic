import SIT.FragPositive

/-!
# Worlds of the relational calculus at level zero

The syntax of the base list fixes a length graph. A world carries its
actual interpretation. Every model of the original zero-level Hilbert
calculus admits such an expansion. No positive induction scheme is
required for this correspondence.
-/
namespace SIT.Sharp
open FragBuss FragPresentation FragLengthGraph FragModal Semantics

abbrev T0 := FragPositive.T 0

structure World where
  D : Type
  O : Ops D
  h : O.Models 0
  hl : Means O lengthF

abbrev World.M (m : World) := m.O.graphs
noncomputable abbrev World.R (m : World) := m.h.ring

theorem World.basic (m : World) : m.M.Models T0.axioms :=
  models_extension m.O m.h.toBasic m.hl

theorem World.induction (m : World) : FragCalc.Induction T0.allowed m.M :=
  FragPresentation.sound m.h m.hl

theorem World.expands (m : FragModal.Model T0) :
    ∃ O : Ops m.D, O.Models 0 ∧ O.graphs = m.M ∧ Means O lengthF :=
  expand_full FragU.cleanLength m

theorem World.equivalent {A : Fm} (h : A.WF) :
    T0.Proves A ↔ ∀ m : World, m.M.Valid A := by
  constructor
  · intro p m
    exact FragCalc.sound m.basic m.induction p
  · intro p
    apply (proves_iff T0 h).mpr
    intro m
    obtain ⟨O,hO,e,hl⟩ := World.expands m
    rw [← e]
    exact p ⟨_,O,hO,hl⟩

/-- Optional restriction to the stronger class used by the existing
uniform positive-level compiler. -/
def World.fromPositive (m : FragTable.Model) : World :=
  ⟨m.D,m.O,m.h.weaken (Nat.zero_le 1),FragU.meansLength m⟩

end SIT.Sharp
