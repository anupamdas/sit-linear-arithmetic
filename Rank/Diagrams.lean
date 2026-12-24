import Rank.ShortHeads

/-!
# The half, length, sharp bound and most-significant-part diagrams
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}

open Sharp.Syntax.GuardTests
open ModelSchema (Expr)
open ModelSchema.Expr

variable {p : Plan m} {L : Fm}

def diagram (x a b : T m) (e : Expr) := Sharp.Matcher.expr (W0 m) (env x a b) e

structure GuardRoom (p : Plan m) (L : Fm) : Prop where
  width : 100*p.slack ≤ p.C
  length : (word L).length ≤ p.keep
  shift_length : (word (FragPresentation.MSP.matrix L)).length ≤ p.keep

namespace GuardRoom
variable (h : GuardRoom p L)

theorem half_head (p : Plan m) (s : x.isName) (t : a.isName) :
    Narrow p 15 (diagram x a a half) (diagram (p.rename x) (p.rename a) (p.rename a) half) := by
  have w := letter_name m 4
  have r := (Narrow.three p (δ := .add) (by decide) s s w).imp
    ((Narrow.eq p w t).neg.imp (Narrow.two p (δ := .succ) (by decide) w t))
  have z := r.all w
  rw [p.special (by decide : 4 ≤ 4)] at z
  exact z

include h
theorem length_head (s : x.isName) (t : a.isName) :
    Narrow p 13 (diagram x a a (Sharp.Syntax.GuardTests.size L (.arg 1) (.arg 0)))
      (diagram (p.rename x) (p.rename a) (p.rename a)
        (Sharp.Syntax.GuardTests.size L (.arg 1) (.arg 0))) :=
  ((Narrow.printed h.length).pin (by decide : 3 ≤ 4) s).pin (by decide : 2 ≤ 4) t

theorem sharp_head (s : x.isName) (t : a.isName) :
    Narrow p 19 (diagram x a a (sharp L))
      (diagram (p.rename x) (p.rename a) (p.rename a) (sharp L)) := by
  have w := letter_name m 4
  have r := ((h.length_head w t).imp (Narrow.two p (δ := .le) (by decide) s w)).all w
  rw [p.special (by decide : 4 ≤ 4)] at r
  exact r

theorem msp_head (s : x.isName) (t : a.isName) (u : b.isName) :
    Narrow p 19 (diagram x a b (shift L))
      (diagram (p.rename x) (p.rename a) (p.rename b) (shift L)) :=
  (((Narrow.printed h.shift_length).pin (by decide : 4 ≤ 4) s).pin (by decide : 2 ≤ 4) t).pin
    (by decide : 3 ≤ 4) u

end GuardRoom

end
end Rank.Warp

