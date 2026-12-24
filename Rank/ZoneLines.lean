import Rank.Zones

/-!
# Ordinary lines at numerical cuts, including the final one
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v u x y z : Text h} {i j k n a b l o d : m.X} {s t : m.Pos} {r : m.Page} {I : m.Source} {U : Theory}


def Written (w : Text h) (i : m.X) (v : Text h) :=
  ∃ s : m.Pos, RangeLine w s ∧ s.stop+1 = i ∧ At w s v

theorem Written.unique (l : Written w i v) (q : Written w i u) : v=u := by
  obtain ⟨s,d,rfl,e⟩ := l
  obtain ⟨t,c,g,f⟩ := q
  obtain rfl := c.unique d (add_right_cancel g)
  exact e.unique f

theorem Written.positive (l : Written w i v) : 0 < i := by
  obtain ⟨s,_,rfl,_⟩ := l
  counting [nn s.stop]

theorem Written.bound (l : Written w i v) : i ≤ size w := by
  obtain ⟨_,z,rfl,_⟩ := l
  exact step z.hi

theorem Written.beg (l : Written w i v) : Beg w i := by
  obtain ⟨_,z,rfl,_⟩ := l
  exact .inr ⟨_,rfl,z.ends⟩

namespace Verified
variable (p : Verified w I U)
include p

theorem exported (z : Flag I j) (a : 0 < j) (b : j ≤ Print.size w) :
    ∃ v, Written w j v := by
  obtain ⟨k,rfl,g⟩ := z.resolve_left a.ne'
  obtain ⟨n,d⟩ := findLine (step_iff.mp b) (p.bar (step_iff.mp b) g)
  obtain ⟨v,q⟩ := at_exists w d.le d.hi.le
  exact ⟨v,⟨n,k⟩,d,rfl,q⟩

theorem isolated (z : Flag I (j+1)) : ¬I.marks (j+1) := by
  intro t
  have q : j+1 < Print.size w := (bit_limit (x := I.mask) t).trans_le p.mask
  obtain ⟨r,e⟩ := p.certificate q t
  have g := zone e q t
  have y := g.after z (lt_add_one _)
  counting [p.wide g]

theorem supply (a : Flag I j) (b : 0 < j) (d : j ≤ Print.size w) :
    ∃ i, Zone w I i j := by
  obtain ⟨k,rfl,t⟩ := a.resolve_left b.ne'
  obtain ⟨r,g⟩ := p.certificate (step_iff.mp d) t
  exact ⟨r.b,zone g (step_iff.mp d) t⟩

theorem finish :
    ∃ i v, Zone w I i (Print.size w) ∧ Written w (Print.size w) v ∧ v.code = I.a := by
  obtain ⟨s,d,b,f,_,v,u,e⟩ := (Print.last p.word).mp p.last
  obtain ⟨i,z⟩ := p.supply p.final_flag p.positive le_rfl
  exact ⟨i,v,z,⟨s,f,d,u⟩,e⟩

end Verified


end
end Rank.Print

