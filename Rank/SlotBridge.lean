import Rank.DiagramLinks

/-!
# Discharge by the actual arities of the prefix grammar
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e s : m.X} {A B : Fm} {δ : Tok} {D : Job m}


namespace Job
open Sharp.Grammar
variable {h g q : Bool}

theorem slot1 (s : slots δ = [h]) (a : D.Link h x u) :
    D.Link true (tok m δ ⋄ x) (tok m δ ⋄ u) := by
  cases δ <;> simp [slots] at s
  · subst h; exact Link.zero a
  · subst h; exact Link.neg a

theorem slot2 (s : slots δ = [h,g]) (a : D.Link h x u) (b : D.Link g y v) :
    D.Link true (tok m δ ⋄ x ⋄ y) (tok m δ ⋄ u ⋄ v) := by
  cases δ <;> simp [slots] at s <;> obtain ⟨rfl,rfl⟩ := s
  · exact Link.two (δ := .eq) (by decide) a b
  · exact Link.two (δ := .succ) (by decide) a b
  · exact Link.two (δ := .le) (by decide) a b
  · exact Link.imp a b
  · exact Link.iff a b
  · exact Link.all a b

theorem slot3 (s : slots δ = [h,g,q]) (a : D.Link h x u) (b : D.Link g y v)
    (c : D.Link q z w) (e : δ=.bd → w = D.p.U z) :
    D.Link true (tok m δ ⋄ (x ⋄ y) ⋄ z) (tok m δ ⋄ (u ⋄ v) ⋄ w) := by
  cases δ <;> simp [slots] at s <;> obtain ⟨rfl,rfl,rfl⟩ := s
  · exact Link.three (δ := .add) (by decide) a b c
  · exact Link.three (δ := .mul) (by decide) a b c
  · exact Link.bd a b c (e rfl)

end Job

end
end Rank.Warp

