import Rank.Sorted

/-!
# One standard radius for all translated formulas
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


namespace Plan
variable (p : Plan m)

theorem tame_elem {A : Type} [Variables m A] [Boxed m A] {f : A → T m} (a : WD f) :
    m.E (fun x => p.Tame (f x)) :=
  (band_elem (.const p.r) (.const p.C) a).or
    ((mult_elem (.const p.r) a.size).and (band_elem (.const p.r) (.const p.outer) a))

theorem tame (h : Formed x) : p.Tame (p.U x) := by
  refine form_induction (P := fun y => p.Tame (p.U y))
    (p.tame_elem (p.U_elem (WD.text (Part.id m).term)))
    (fun a => .inl (p.compact_atom a)) ?_ ?_ ?_ ?_ ?_ h
  · intro u a e
    rw [p.U_neg a]
    exact p.one_ok ((Band.tag p.r .neg).weaken (by counting [p.capacity])) e
  · intro u v a b e g
    rw [p.U_imp a b]
    exact p.pair_ok .imp e g
  · intro u v a b e g
    rw [p.U_iff a b]
    exact p.pair_ok .iff e g
  · intro u v a b e
    rw [p.U_all a b,← Sharp.assoc]
    exact p.one_ok (((Band.tag p.r .all).join (p.near_name u)).weaken
      (by counting [p.wide,p.floor])) e
  · intro u v z a b c e
    rw [p.U_bd a b c,← Sharp.assoc,← Sharp.assoc]
    exact p.one_ok ((((Band.tag p.r .bd).join (p.near_name u)).join (p.near_name v)).weaken
      (by counting [p.wide,p.floor])) e

theorem controlled (h : Formed x) :
    Formed (p.U x) ∧ size (p.U x) ≤ 8*p.r*size x ∧ Band p.r (12*p.C) (p.U x) :=
  ⟨p.sorted h,p.U_size x,(p.tame h).bound⟩

end Plan

end
end Rank.Warp

