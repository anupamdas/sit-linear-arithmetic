import Rank.Diagrams

/-!
# Literal preservation of every guard and its positive side conditions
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

namespace Plan
variable (p : Plan m)
theorem stays (h : x.isName) {n : ℕ} (t : n ≤ 4) (u : x ≠ letter m n) :
    p.rename x ≠ letter m n := by
  rw [← p.special t]
  exact mt (p.rename_inj h (letter_name m n)).mp u

theorem active (h : Active x) : Active (p.rename x) :=
  ⟨p.renames _,p.stays h.1 (by decide) h.2.1,p.stays h.1 (by decide) h.2.2.1,
    p.stays h.1 (by decide) h.2.2.2.1,p.stays h.1 (by decide) h.2.2.2.2⟩

theorem arg (h : x.isName) (g : Arg x a) : Arg (p.rename x) (p.rename a) :=
  ⟨p.active g.1,mt (p.rename_inj g.1.1 h).mp g.2⟩

end Plan

namespace GuardRoom
variable (h : GuardRoom p L)
include h

theorem mapped {n : ℕ} {t : Expr} (e : matchesE x a b w t)
    (d : Narrow p n (diagram x a b t) (diagram (p.rename x) (p.rename a) (p.rename b) t))
    (s : n ≤ 100) :
    matchesE (p.rename x) (p.rename a) (p.rename b) (p.U w) t ∧ Band p.r p.C (p.U w) := by
  obtain ⟨g,u⟩ := d.finish s h.width
  change w = diagram _ _ _ _ at e
  rw [e,g]
  exact ⟨rfl,u⟩

theorem unary (s : x.isName) (t : a.isName) (z : Unary L x a w) :
    Unary L (p.rename x) (p.rename a) (p.U w) ∧ Band p.r p.C (p.U w) := by
  rcases z with g|g|g|g|g
  · obtain ⟨e,u⟩ := h.mapped g (n := 3) (Narrow.eq p t s) (by decide)
    exact ⟨.inl e,u⟩
  · obtain ⟨e,u⟩ := h.mapped g (n := 3) (Narrow.two p (δ := .succ) (by decide) t s) (by decide)
    exact ⟨.inr (.inl e),u⟩
  · obtain ⟨e,u⟩ := h.mapped g (half_head p s t) (by decide)
    exact ⟨.inr (.inr (.inl e)),u⟩
  · obtain ⟨e,u⟩ := h.mapped g (h.length_head s t) (by decide)
    exact ⟨.inr (.inr (.inr (.inl e))),u⟩
  · obtain ⟨e,u⟩ := h.mapped g (h.sharp_head s t) (by decide)
    exact ⟨.inr (.inr (.inr (.inr e))),u⟩

theorem binary (s : x.isName) (t : a.isName) (v : b.isName) (z : Sharp.Syntax.GuardTests.Binary L x a b w) :
    Sharp.Syntax.GuardTests.Binary L (p.rename x) (p.rename a) (p.rename b) (p.U w) ∧ Band p.r p.C (p.U w) := by
  rcases z with g|g|g
  · obtain ⟨e,u⟩ := h.mapped g (n := 4) (Narrow.three p (δ := .add) (by decide) t v s) (by decide)
    exact ⟨.inl e,u⟩
  · obtain ⟨e,u⟩ := h.mapped g (n := 4) (Narrow.three p (δ := .mul) (by decide) t v s) (by decide)
    exact ⟨.inr (.inl e),u⟩
  · obtain ⟨e,u⟩ := h.mapped g (h.msp_head s t v) (by decide)
    exact ⟨.inr (.inr e),u⟩

theorem guard (u : Sharp.Syntax.Guard L x w) :
    Sharp.Syntax.Guard L (p.rename x) (p.U w) ∧ Band p.r p.C (p.U w) := by
  obtain ⟨t,q⟩ := u
  have d := p.active t
  rcases q with g|⟨a,_,ha,k⟩
  · obtain ⟨e,y⟩ := h.mapped g (n := 2) (Narrow.zero p t.1) (by decide)
    exact ⟨⟨d,.inl e⟩,y⟩
  rcases k with g|⟨b,_,hb,g⟩
  · obtain ⟨e,y⟩ := h.unary t.1 ha.1.1 g
    exact ⟨⟨d,.inr ⟨_,unary_occurs e,p.arg t.1 ha,.inl e⟩⟩,y⟩
  obtain ⟨e,y⟩ := h.binary t.1 ha.1.1 hb.1.1 g
  obtain ⟨a1,b1⟩ := binary_occurs e
  exact ⟨⟨d,.inr ⟨_,a1,p.arg t.1 ha,.inr ⟨_,b1,p.arg t.1 hb,e⟩⟩⟩,y⟩

end GuardRoom

end
end Rank.Warp

