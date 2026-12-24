import Rank.Packing

/-!
# Uniform control of all printed positions, including arbitrarily deep children
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


namespace Plan
variable (p : Plan m)
abbrev outer := 12*p.C
def Exact (x : T m) := Mult p.r (size x) ∧ Band p.r p.outer x
def Tame (x : T m) := Band p.r p.C x ∨ p.Exact x

variable {p} in
theorem Tame.limit (h : p.Tame w) : Near p.r p.C (size w) :=
  h.elim And.left fun e => .exact e.1 _

variable {p} in
theorem Tame.bound (h : p.Tame w) : Band p.r p.outer w :=
  h.elim (fun h => h.weaken (by unfold outer; counting [p.capacity])) And.right

variable {p} in
theorem Exact.join (h : p.Exact x) (g : p.Exact y) : p.Exact (x ⋄ y) :=
  ⟨by rw [cat]; exact h.1.add g.1,h.2.aligned g.2 h.1⟩

theorem ending (a : Band p.r p.outer x) (b : p.Tame y)
    (g : Mult p.r (size (x ⋄ y))) : p.Exact (x ⋄ y) := by
  refine ⟨g,?_⟩
  rw [cat] at g
  rcases b with v|⟨f,v⟩
  · have e := (Near.exact g 0).minus v.1
    exact a.attach v e (by unfold outer; counting [p.capacity])
  · have e := (Near.exact g 0).minus (.exact f 0)
    exact a.attach v e (by counting)

theorem place (a : Band p.r (2*p.C) x) (b : Band p.r (2*p.C) y)
    (d : p.Tame w) (h : Mult p.r (size (x ⋄ pre j ⋄ y ⋄ w))) :
    p.Exact (x ⋄ pre j ⋄ y ⋄ w) := by
  have n : Near p.r (2*p.C+(7+(2*p.C+p.C))) (size x+(7+(size y+size w))) :=
    a.1.add ((Near.small _ le_rfl).add (b.1.add d.limit))
  have e : Mult p.r (j+(size x+(7+(size y+size w)))) := by
    rw [cat,cat,size_pre,cat] at h
    rw [show j+(size x+(7+(size y+size w))) = size x+(j+7+(size y+size w)) by ring]
    exact h
  have g := pre_band ((Near.exact e 0).minus n)
  have q := a.join (g.join b)
  have u : Band p.r p.outer (x ⋄ pre j ⋄ y) :=
    q.weaken (by unfold outer; counting [p.capacity])
  rw [← Sharp.assoc (x := pre j),← Sharp.assoc] at h ⊢
  exact p.ending u d h

theorem nothing : Band p.r (2*p.C) (nil m) :=
  .length _ ((se _).le.trans (nn _))

theorem outer_pad (a : Band p.r (2*p.C) x) (b : p.Tame w) :
    p.Exact (p.pad 0 (x ⋄ w)) := by
  have h := p.pad_align (x ⋄ w)
  rw [p.pad_eq] at h ⊢
  simpa only [nil,empty,Sharp.leftId] using p.place (j := p.slackIndex 0 (x ⋄ w))
    p.nothing a b (by simpa only [nil,empty,Sharp.leftId] using h)

theorem inner_pad (a : Band p.r (2*p.C) x) (b : p.Tame w) :
    p.Exact (x ⋄ p.pad (size x) w) := by
  have h : Mult p.r (size (x ⋄ p.pad (size x) w)) := by rw [cat]; exact p.pad_exact ..
  rw [p.pad_eq] at h ⊢
  simpa only [nil,empty,Sharp.leftId] using p.place (j := p.slackIndex (size x) w)
    a p.nothing b (by simpa only [nil,empty,Sharp.leftId] using h)

end Plan


end
end Rank.Warp

