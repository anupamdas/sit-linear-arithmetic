import Rank.CopyLines

/-!
# All output lines come from retained positions
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v u x y z : Text h} {i j k n a b l o d : m.X} {s t : m.Pos} {r : m.Page} {I : m.Source} {U : Theory} {L : Retained w I n}


theorem Written.of_bar (l : j < size w) (g : Bar w j) : ∃ x, Written w (j+1) x := by
  obtain ⟨a,y⟩ := findLine l g
  obtain ⟨x,f⟩ := at_exists w y.le y.hi.le
  exact ⟨x,⟨a,j⟩,y,rfl,f⟩

theorem Copied.back (c : Copied L v) (p : Verified w I U) (b : Written v k x) :
    ∃ i, Written w i x ∧ L.f i = k ∧ ∃ a j, Zone w I a j ∧ a < i ∧ i ≤ j ∧ j<a+n := by
  obtain ⟨s,y,d,_⟩ := (show Written v k x from b)
  obtain ⟨i,q,r,e⟩ := L.select (y.hi.trans_eq c.len)
  have f : Bar w i := (c.bar q r).mpr (e.symm ▸ y.ends)
  obtain ⟨z,u⟩ := Written.of_bar q f
  obtain ⟨a,_,j,_,w',lo,hi,t⟩ := (show Keep w I n i from r)
  have k' := (L.rise q r).trans ((congrArg (·+1) e).trans d)
  have lo' := lo.trans_lt (lt_add_one i)
  have xz := c.written p w' t u lo' (step hi)
  rw [k'] at xz
  rw [b.unique xz]
  exact ⟨_,u,k',a,j,w',lo',step hi,t⟩

def Provided (P : List Fm) (x : Text h) :=
  ∃ A ∈ P, x = (W h).R.word (word A)

def Prior (P : List Fm) (w : Text h) (i : m.X) (x : Text h) :=
  Provided P x ∨ ∃ j, j < i ∧ Written w j x

def Justified (R : Rating h U) (seen : Text h → Prop) (x : Text h) :=
  R.axiomTest x ∨ (∃ y, seen y ∧ seen (Print.tag h .imp ⋄ y ⋄ x)) ∨
    (∃ z y, z.isName ∧ seen y ∧ x = Print.tag h .all ⋄ z ⋄ y)

/-- P is the initial Hilbert context. All lines have their ordinary
unshared spelling. No auxiliary arrays are consulted. -/
structure From (R : Rating h U) (P : List Fm) (w x : Text h) : Prop where
  last : Written w (size w) x
  steps : ∀ i y, Written w i y → Formed y ∧ Justified R (Prior P w i) y

theorem provided_iff {a : Fm} {P : List Fm} :
    Provided P ((W h).R.word (word a)) ↔ a ∈ P := by
  constructor
  · rintro ⟨A,t,g⟩
    rwa [word_inj ((W h).R.word_inj g)]
  · exact fun t => ⟨a,t,rfl⟩

def Given (w : Text h) (I : m.Source) (a k : m.X) (x : Text h) :=
  ∃ j, j < k ∧ Written w j x ∧ (a < j ∨ Flag I j)

theorem Access.given (g : Access r w i x) (l : i < k) :
    Given w r.toInput r.b k x := by
  obtain ⟨s,d,u,_,v,t⟩ := g
  refine ⟨s.stop+1,(step v).trans_lt l,⟨s,d,rfl,u⟩,?_⟩
  exact t.imp (fun g => (g.trans d.le).trans_lt (lt_add_one _)) ((flag_next ..).mpr)

theorem Verified.justified (p : Verified w I U) (R : Rating h U) (f : Zone w I i j)
    (a : Written w k x) (lo : i < k) (hi : k ≤ j) :
    Formed x ∧ Justified R (Given w I i k) x := by
  obtain ⟨r,rfl,rfl,rfl,g,l⟩ := p.block f
  obtain ⟨s,d,rfl,u⟩ := a
  obtain ⟨b,t,y⟩ := g.all_checked l d (next_iff.mp lo) (step_iff.mp hi)
  obtain ⟨parse,_,just⟩ := (checked ..).mp y
  have e := g.read R u ⟨b,le_self_add.trans hi⟩ (d.nosep u) parse
  rw [e.axiomTest,u.gen g t,u.mp g] at just
  have pos := t.trans (lt_add_one _)
  refine ⟨e.form,?_⟩
  rcases just with o|⟨v,z,n,a,b⟩|⟨v,q,o⟩
  · exact .inl o
  · exact .inr (.inr ⟨v,z,n,a.given pos,b⟩)
  exact .inr (.inl ⟨v,q.given pos,o.given pos⟩)


end
end Rank.Print

