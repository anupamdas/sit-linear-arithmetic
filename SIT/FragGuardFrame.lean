import SIT.FragSchemaDepth
import SIT.FragGuardWord
import SIT.FragTypedChild

/-!
# Internal guards have uniformly bounded formula depth

A successful literal guard match may involve names of nonstandard
length. It nevertheless supplies a frame with no formula holes. The
height bound only depends on the fixed length graph L.
-/
namespace SIT.FragCheck.GuardMark
open FragBuss FragPresentation GuardWord FragScan FragScan.Grammar Marking
open FragTable (Model)
open Pattern Pattern.Printed
noncomputable section
variable {m : Model} {L : Fm} {x a b g : m.R.Word}

abbrev tree := tallies.grammar.tree

def Full (k : Nat) (a : m.R.Word) :=
  Frame (m := m.h.toGraphModel) (FragBuss.positive (Nat.le_refl 1))
    (fun _ => False) id k a a

theorem guard_frame (hg : Guard L x g) : Full (guardHeight L + 6) g := by
  let hp := FragBuss.positive (Nat.le_refl 1)
  have hl : Full (height L) (m.R.word (Words.word L)) :=
    Frame.fixed hp L (Nat.le_refl _)
  have h2 := FragWord.Word.var_name m.ind m.R 2
  have h3 := FragWord.Word.var_name m.ind m.R 3
  have h4 := FragWord.Word.var_name m.ind m.R 4
  have sized (a b : m.R.Word) (ha : a.isName) (hb : b.isName) :
      Full (height L + 4)
        (allW hp m.h.toGraphModel (m.R.word (Words.varWord 2))
          (impW hp m.h.toGraphModel (eqW hp m.h.toGraphModel (m.R.word (Words.varWord 2)) a)
            (allW hp m.h.toGraphModel (m.R.word (Words.varWord 3))
              (impW hp m.h.toGraphModel (eqW hp m.h.toGraphModel (m.R.word (Words.varWord 3)) b)
                (m.R.word (Words.word L)))))) :=
    Frame.all h2 (.imp (.eq h2 ha) (.all h3 (.imp (.eq h3 hb) hl)))
  obtain ⟨⟨hx,_⟩,h⟩ := hg
  rcases h with h|⟨a,_,⟨⟨ha,_⟩,_⟩,h⟩
  · unfold matchesE at h
    subst g
    exact Frame.zero hx
  rcases h with h|⟨b,_,⟨⟨hb,_⟩,_⟩,h⟩
  · rcases h with h|h|h|h|h <;> unfold matchesE at h <;> subst g
    · exact Frame.eq ha hx
    · exact Frame.succ ha hx
    · exact Frame.all h4 (.imp (.add hx hx h4) (.imp (.neg (.eq h4 ha)) (.succ h4 ha)))
    · exact Frame.increase (sized a x ha hx) (by unfold guardHeight; omega)
    · exact Frame.all h4 (.imp (.increase (sized a _ ha h4) (by unfold guardHeight; omega)) (.le hx h4))
  · rcases h with h|h|h <;> unfold matchesE at h <;> subst g
    · exact Frame.add ha hb hx
    · exact Frame.mul ha hb hx
    · have core : Full (guardHeight L) (m.R.word (Words.word (MSP.matrix L))) :=
        Frame.fixed hp _ (MSP.height L)
      exact Frame.all h3 (.imp (.eq h3 hb) (.all h2 (.imp (.eq h2 ha)
        (.all h4 (.imp (.eq h4 hx) core)))))

end
end SIT.FragCheck.GuardMark
