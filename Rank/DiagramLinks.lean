import Rank.Bridges

/-!
# Exposing a finite diagram while keeping each schematic hole translated
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e s : m.X} {A B : Fm} {δ : Tok} {D : Job m}


namespace Job
open Sharp.Grammar

/-- Relation between the old and new value of an axiom diagram vertex. -/
def Link (D : Job m) : Bool → T m → T m → Prop
  | false,x,y => x.isName ∧ y=D.p.rename x ∧ D.Name y
  | true,x,y => Formed x ∧ Same D (D.p.U x) y

namespace Link

theorem zero (a : D.Link false x u) : D.Link true (ze x) (ze u) := by
  obtain ⟨s,rfl,e⟩ := a
  refine ⟨tallies.form_zero s,?_⟩
  rw [ze,D.p.U_zero s]
  exact .refl e.zero

theorem two (t : δ ∈ [Tok.eq,.succ,.le]) (a : D.Link false x u) (b : D.Link false y v) :
    D.Link true (tok m δ ⋄ x ⋄ y) (tok m δ ⋄ u ⋄ v) := by
  obtain ⟨s,rfl,e⟩ := a
  obtain ⟨l,rfl,g⟩ := b
  refine ⟨(Atomic.two t s l).sorted,?_⟩
  rw [D.p.U_two t s l]
  exact .refl ⟨(Atomic.two t e.1 g.1).sorted,(D.cheap_tok _).join (e.2.join g.2)⟩

theorem three (t : δ ∈ [Tok.add,.mul]) (a : D.Link false x u)
    (b : D.Link false y v) (c : D.Link false z w) :
    D.Link true (tok m δ ⋄ (x ⋄ y) ⋄ z) (tok m δ ⋄ (u ⋄ v) ⋄ w) := by
  obtain ⟨s,rfl,e⟩ := a
  obtain ⟨l,rfl,g⟩ := b
  obtain ⟨r,rfl,k⟩ := c
  rw [Sharp.assoc x y,Sharp.assoc (D.p.rename x) (D.p.rename y)]
  refine ⟨(Atomic.three t s l r).sorted,?_⟩
  rw [D.p.U_three t s l r]
  exact .refl ⟨(Atomic.three t e.1 g.1 k.1).sorted,(D.cheap_tok _).join (e.2.join (g.2.join k.2))⟩

theorem neg (a : D.Link true x u) : D.Link true (ng x) (ng u) := by
  obtain ⟨h,b⟩ := a
  refine ⟨tallies.form_neg h,?_⟩
  rw [ng,D.p.U_neg h]
  exact (unary b.left.neg).trans b.neg

theorem imp (a : D.Link true x u) (b : D.Link true y v) :
    D.Link true (im x y) (im u v) := by
  obtain ⟨s,e⟩ := a
  obtain ⟨l,g⟩ := b
  refine ⟨tallies.form_imp s l,?_⟩
  rw [im,D.p.U_imp s l]
  exact (paired_imp e.left g.left).trans (e.imp g)

theorem iff (a : D.Link true x u) (b : D.Link true y v) :
    D.Link true (bi x y) (bi u v) := by
  obtain ⟨s,e⟩ := a
  obtain ⟨l,g⟩ := b
  refine ⟨tallies.form_iff_tag s l,?_⟩
  rw [bi,D.p.U_iff s l]
  exact (paired_iff e.left g.left).trans (e.iff g)

theorem all (a : D.Link false x u) (b : D.Link true y v) :
    D.Link true (al x y) (al u v) := by
  obtain ⟨s,rfl,e⟩ := a
  obtain ⟨l,g⟩ := b
  refine ⟨tallies.form_all s l,?_⟩
  rw [al,D.p.U_all s l]
  exact (unary (g.left.all e)).trans (g.all e)

theorem bd (a : D.Link false x u) (b : D.Link false y v) (c : D.Link true z w)
    (q : w=D.p.U z) :
    D.Link true (tok m .bd ⋄ (x ⋄ y) ⋄ z) (tok m .bd ⋄ (u ⋄ v) ⋄ w) := by
  obtain ⟨s,rfl,e⟩ := a
  obtain ⟨l,rfl,g⟩ := b
  obtain ⟨r,k⟩ := c
  rw [Sharp.assoc x y,Sharp.assoc (D.p.rename x) (D.p.rename y),q]
  refine ⟨tallies.form_bd s l r,?_⟩
  rw [D.p.U_bd s l r]
  exact unary (k.left.bd e g)

end Link
end Job

end
end Rank.Warp

