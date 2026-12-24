import Rank.Tameness

/-!
# Local padding at unary and binary nodes
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


namespace Plan
variable (p : Plan m)
open Classical in
def unary (x : T m) := if Band p.r p.C x then x else p.pad 0 x

open Classical in
def pair (δ : Tok) (x y : T m) :=
  if Band p.r p.C (tok m δ ⋄ x ⋄ y) then tok m δ ⋄ x ⋄ y
  else if Band p.r p.C x then tok m δ ⋄ x ⋄ p.pad (size (tok m δ ⋄ x)) y
  else tok m δ ⋄ p.pad (size (tok m δ)) x ⋄ p.pad 0 y

theorem small_unary (h : Band p.r p.C x) : p.unary x=x := by rw [unary,if_pos h]
theorem small_pair (h : Band p.r p.C (tok m δ ⋄ x ⋄ y)) :
    p.pair δ x y = tok m δ ⋄ x ⋄ y := by rw [pair,if_pos h]

theorem one_ok (a : Band p.r (2*p.C) x) (b : p.Tame y) : p.Tame (p.unary (x ⋄ y)) := by
  rw [unary]; split
  · exact .inl ‹_›
  · exact .inr (p.outer_pad a b)

theorem plain (b : p.Tame y) : p.Exact (p.pad 0 y) := by
  have u := p.outer_pad p.nothing b
  simpa only [nil,empty,Sharp.leftId] using u

theorem pair_ok (δ : Tok) (a : p.Tame x) (b : p.Tame y) : p.Tame (p.pair δ x y) := by
  rw [pair]
  split
  · exact .inl ‹_›
  apply Or.inr
  split
  · rename_i e
    rw [← Sharp.assoc]
    exact p.inner_pad (((Band.tag p.r δ).join e).weaken (by counting [p.capacity])) b
  rw [← Sharp.assoc]
  exact (p.inner_pad ((Band.tag p.r δ).weaken (by counting [p.capacity])) a).join (p.plain b)

theorem unary_size (x : T m) : size (p.unary x) ≤ 3*p.r + size x := by
  rw [unary]; split
  · exact le_add_self
  exact p.pad_size ..

theorem pair_size (δ : Tok) (x y : T m) :
    size (p.pair δ x y) ≤ 1 + 6*p.r + size x + size y := by
  rw [pair]
  split
  · rw [cat,st,cat]; counting [nn p.r]
  split
  · rw [cat,st,cat]; counting [p.pad_size (size (tok m δ ⋄ x)) y,nn p.r]
  rw [cat,st,cat]
  counting [p.pad_size 1 x,p.pad_size 0 y]

end Plan


end
end Rank.Warp

