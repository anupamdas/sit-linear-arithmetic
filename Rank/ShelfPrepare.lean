import Rank.ShelfPrepareWords
import Rank.ShelfPrepareHigh

/-! Stock supplies every factor needed by a trimmed replay, even when the
unary names and the members of the input pool have nonstandard lengths. -/

namespace Rank.Gap.Check

open SIT SIT.Semantics SIT.Words Rank.Engine Rank.Warp Rank.Print Preparation
open scoped SIT.Sharp

theorem prepare {m : Engine} [Engine.Wide m] {s : m.X} {P : Signal}
    (h : Large s) (a : Stock P s) : PreparedFor P s := by
  intro t n ys et ts f p u
  obtain ⟨z,l,r⟩ := pool et f p
  obtain ⟨R,g,el,H,e,shortest,fields,powers,small,down,cat,close⟩ := a z l
  have d : Layers H s := ⟨e,down,cat⟩
  have k : Large (depthOf s) := fun i =>
    (win_len (win_len (win_len h)) i).trans_le le_self_add
  refine ⟨R,g,el,?_,?_⟩
  · intro y b
    have low : (y.code : m.X) ≤ twoPow (8*s) := by
      exact (code_below y).le.trans (twoPow_mono (by counting))
    exact get_factors (square h ((self_linear s).mono (b.trans ts)))
      (close _ (shortest _ low)).2
  · have high (x : T m) (b : x ∈ ys) : Tall H x.code := by
      obtain ⟨i,j,h₁,h₂,q⟩ := r x b
      rw [← q]
      exact ⟨_,k,fields _ _ h₁ h₂⟩
    intro y b
    obtain ⟨sizeBound,inside⟩ := built h d u (fun x c => (p _ c).trans ts) high
      (fun x v => ⟨_,k,small x v⟩) (fun i v => ⟨_,k,powers i v⟩) b
    exact get_factors (square h sizeBound) (close _ (inside.floor d)).2

end Rank.Gap.Check
