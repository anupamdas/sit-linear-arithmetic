import SIT.FragGBindRead

/-! # Selecting rank and side-condition requests for a given guard -/
namespace SIT.FragNode.GBind
open Words FragLengthGraph FragScan FragCheck FragNode.Pass
open FragScan.Grammar (tallies)
open FragTable (Model)
theorem access {m : Model} {i : Nat} {ρ : Nat → m.R.Word} {u : Tree} {a : m.R.Word}
    (valid : Valid u ρ) (r : Request) (req : r ∈ requests i) (guard : guarded r)
    (need : needed i (m := m) (m.R.word [.all] ⋄ ρ 0 ⋄ m.R.word [.imp] ⋄ u.eval ρ ⋄ a) r)
    (fa : tallies.form m a) (fg : tallies.form m (u.eval ρ)) :
    rankReq i r ∈ requests i ∧ needed i a (rankReq i r) ∧
      ∀ j ∈ extras r, j ∈ requests i ∧ needed i (m.R.word [.imp] ⋄ u.eval ρ ⋄ a) j := by
  obtain ⟨rank,extras,g,b,e,hg,_,_,n⟩ :=
    needed_out valid.1.1 (tallies.form_imp fg fa) r req guard need
  obtain ⟨_,rfl⟩ := fg.prefix hg (m.stream.leftCancel e)
  exact ⟨rank,n,extras⟩

end SIT.FragNode.GBind
