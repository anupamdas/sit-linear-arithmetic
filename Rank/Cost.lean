import Rank.RuleGraph

/-!
# A uniform eight-page linear allowance per input token
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


namespace Plan
variable (p : Plan m)
abbrev cost := 8*p.r

theorem name_cost (h : x.isName) : size (p.rename x) ≤ p.cost*size x :=
  (p.name_size h).trans (mul_le_mul_of_nonneg_right
    (by unfold cost; counting [nn p.r]) (nn _))

theorem price {q : m.X} (b : q ≤ 1+6*p.r+(i+(j+k))) (e : i ≤ p.cost*size x)
    (h : j ≤ p.cost*size y) (g : k ≤ p.cost*size z) (δ : Tok) :
    q ≤ p.cost*size (Frame.mk δ x y z).print := by
  have l : 1+6*p.r ≤ p.cost := by unfold cost; counting [p.one]
  simp only [Frame.print,cat,st,mul_add,mul_one]
  exact b.trans (add_le_add l (add_le_add e (add_le_add h g)))

theorem neg_price (h : size w ≤ p.cost*size x) (y z : T m) :
    size (p.unary (ng w)) ≤ p.cost * size (Frame.mk .neg x y z).print := by
  refine p.price ?_ h (nn _) (nn _) _
  have a := p.unary_size (ng w)
  rw [ng,cat,st] at a
  counting [nn p.r]

theorem binary_price (h : size u ≤ p.cost*size x) (g : size v ≤ p.cost*size y)
    (z : T m) (δ : Tok) :
    size (p.pair δ u v) ≤ p.cost * size (Frame.mk δ x y z).print := by
  refine p.price ?_ h g (nn _) _
  counting [p.pair_size δ u v]

theorem all_price (h : x.isName) (g : size w ≤ p.cost*size y) (z : T m) :
    size (p.unary (al (p.rename x) w)) ≤ p.cost * size (Frame.mk .all x y z).print := by
  refine p.price ?_ (p.name_cost h) g (nn _) _
  have a := p.unary_size (al (p.rename x) w)
  rw [al,cat,st,cat] at a
  counting [nn p.r]

theorem bd_price (h : x.isName) (g : y.isName) (e : size w ≤ p.cost*size z) :
    size (p.unary (bd (p.rename x) (p.rename y) w)) ≤ p.cost * size (Frame.mk .bd x y z).print := by
  refine p.price ?_ (p.name_cost h) (p.name_cost g) e _
  have a := p.unary_size (bd (p.rename x) (p.rename y) w)
  rw [bd,cat,st,cat,cat] at a
  counting [nn p.r]

theorem first_price (h : x.isName) (y z : T m) :
    size (ze (p.rename x)) ≤ p.cost * size (Frame.mk .zero x y z).print := by
  refine p.price ?_ (p.name_cost h) (nn _) (nn _) _
  rw [ze,cat,st]; counting [nn p.r]

theorem second_price (h : x.isName) (g : y.isName) (z : T m) (δ : Tok) :
    size (tok m δ ⋄ p.rename x ⋄ p.rename y) ≤ p.cost * size (Frame.mk δ x y z).print := by
  refine p.price ?_ (p.name_cost h) (p.name_cost g) (nn _) _
  rw [cat,st,cat]; counting [nn p.r]

theorem third_price (h : x.isName) (g : y.isName) (e : z.isName) (δ : Tok) :
    size (tok m δ ⋄ p.rename x ⋄ p.rename y ⋄ p.rename z) ≤
      p.cost * size (Frame.mk δ x y z).print := by
  refine p.price ?_ (p.name_cost h) (p.name_cost g) (p.name_cost e) _
  rw [cat,st,cat,cat]; counting [nn p.r]

end Plan

end
end Rank.Warp

