import Rank.Formation

/-!
# Formation and compactness for renamed atomic diagrams
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


namespace Plan
variable (p : Plan m)
open Sharp.Grammar

theorem U_two (q : δ ∈ [Tok.eq,.succ,.le]) (a : x.isName) (b : y.isName) :
    p.U (tok m δ ⋄ x ⋄ y) = tok m δ ⋄ p.rename x ⋄ p.rename y := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at q
  rcases q with rfl|rfl|rfl
  · exact p.U_eq a b
  · exact p.U_succ a b
  · exact p.U_le a b

theorem U_three (q : δ ∈ [Tok.add,.mul]) (a : x.isName) (b : y.isName) (c : z.isName) :
    p.U (tok m δ ⋄ x ⋄ y ⋄ z) = tok m δ ⋄ p.rename x ⋄ p.rename y ⋄ p.rename z := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at q
  rcases q with rfl|rfl
  · exact p.U_add a b c
  · exact p.U_mul a b c

theorem U_atom (h : Atomic x) : Atomic (p.U x) := by
  cases h with
  | zero a => rw [p.U_zero a]; exact .zero (p.renames _)
  | two q a b => rw [p.U_two q a b]; exact .two q (p.renames _) (p.renames _)
  | three q a b c =>
    rw [p.U_three q a b c]
    exact .three q (p.renames _) (p.renames _) (p.renames _)

theorem sorted (h : Formed x) : Formed (p.U x) := by
  refine form_induction (P := fun y => Formed (p.U y))
    (p.U_elem (WD.text (Part.id m).term)).formed
    (fun a => (p.U_atom a).sorted) ?_ ?_ ?_ ?_ ?_ h
  · intro u a e
    rw [p.U_neg a]
    exact p.form_unary (tallies.form_neg e)
  · intro u v a b e g
    rw [p.U_imp a b]
    exact p.form_pair (fun l r => tallies.form_imp l r) e g
  · intro u v a b e g
    rw [p.U_iff a b]
    exact p.form_pair (fun l r => tallies.form_iff_tag l r) e g
  · intro u v a b e
    rw [p.U_all a b]
    exact p.form_unary (tallies.form_all (p.renames _) e)
  · intro u v z a b c e
    rw [p.U_bd a b c]
    exact p.form_unary (tallies.form_bd (p.renames _) (p.renames _) e)

theorem compact_atom (e : Atomic x) : Band p.r p.C (p.U x) := by
  cases e with
  | @zero a t =>
    rw [p.U_zero t]
    exact ((Band.tag p.r .zero).join (p.near_name a)).weaken (by counting [p.wide,p.floor])
  | @two d a b q s t =>
    rw [p.U_two q s t]
    exact ((Band.tag p.r d).join ((p.near_name a).join (p.near_name b))).weaken
      (by counting [p.wide,p.floor])
  | @three d a b c q s t l =>
    rw [p.U_three q s t l]
    exact ((Band.tag p.r d).join
      ((p.near_name a).join ((p.near_name b).join (p.near_name c)))).weaken
      (by counting [p.wide,p.floor])

end Plan

end
end Rank.Warp

