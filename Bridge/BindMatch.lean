import Bridge.BindSites
import Bridge.Gather
import Bridge.BindUnique

/-! # A normalized match of a guarded universal row -/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open FragCheck.Pattern Words FragLengthGraph Grammar
noncomputable section
variable {m : World} {B a : m.R.Word} {t : Tree} {ρ : Nat → m.R.Word}

def Matches (B : m.R.Word) (t : Tree) (ρ : Nat → m.R.Word) (a : m.R.Word) :=
  Gather (0 :: t.used) (fun _ v => Occurs m.stream v B) B ρ ∧
  Valid t ρ ∧ (Syntax.exam m).matrix a ∧
    B = m.R.word [.all] ⋄ ρ 0 ⋄ m.R.word [.imp] ⋄ t.eval ρ ⋄ a

theorem Matches.binder (h : Matches B t ρ a) (ht : t ∈ patterns) :
    Syntax.binder tallies lengthF B (ρ 0) (t.eval ρ) a := by
  have g := guard_iff.mpr ⟨t,ht,ρ,rfl,h.2.1,rfl⟩
  exact ⟨h.2.2.2,h.2.1.1.1,Syntax.guard_form g,g,h.2.2.1.1⟩

end
end SIT.Sharp.Recast.Node.Bind
