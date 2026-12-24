import Rank.Bar

/-!
# Equivalence with the original abstract stream cuts
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U}


theorem At.left_size (a : At w ⟨0,i⟩ p) : size p = i :=
  (zero_add _).symm.trans a.end_eq

theorem At.pref (a : At w ⟨0,i⟩ p) (q : At w ⟨0,j⟩ y) (l : j ≤ i) :
    ∃ z, p = y ⋄ z := by
  obtain ⟨u,z,e,g,_⟩ := a.cut (nn j) l
  exact ⟨z,by rw [q.unique g]; exact e⟩

theorem RangeLine.position (d : RangeLine w s) (a : At w s x)
    (b : At w ⟨0,s.start⟩ p) : At w ⟨0,s.stop+1⟩ ((p ⋄ x) ⋄ sep h) :=
  (b.join a).join ((At.one w d.hi .sep).mp d.ends)

theorem RangeLine.segment (d : RangeLine w s) (a : At w s x)
    (b : At w ⟨0,s.start⟩ p) (q : At w ⟨0,i⟩ y) (l : s.stop < i) :
    (W h).stream.segment y p x :=
  ⟨b.breakAt.mp d.begins,d.nosep a,q.pref (d.position a b) (step l)⟩

theorem RangeLine.member (d : RangeLine w s) (a : At w s x)
    (q : At w ⟨0,i⟩ y) (l : s.stop < i) : (W h).stream.member y x := by
  obtain ⟨p,b⟩ := at_exists w (nn s.start) (d.le.trans d.hi.le)
  exact ⟨p,d.segment a b q l⟩

theorem At.segment (a : At w ⟨0,i⟩ p) (e : (W h).stream.segment p y x) :
    ∃ s : m.Pos, RangeLine w s ∧ At w ⟨0,s.start⟩ y ∧ At w s x ∧ s.stop < i := by
  obtain ⟨g,f,v,d⟩ := e
  have t : p = y ⋄ x ⋄ sep h ⋄ v := by
    change p = ((y ⋄ x) ⋄ sep h) ⋄ v at d
    rw [d,Sharp.assoc,Sharp.assoc]
  rw [t] at a
  obtain ⟨j,_,_,b,q⟩ := a.split
  obtain ⟨k,c,_,z,u⟩ := q.split
  obtain ⟨l,_,l',o,_⟩ := u.split
  have e : k+size (sep h) = l := o.end_eq
  rw [show size (sep h) = 1 from st ..] at e
  subst l
  have ki : k < i := (lt_add_one k).trans_le l'
  have kw := ki.trans_le a.bound
  exact ⟨⟨j,k⟩,⟨c,kw,b.breakAt.mpr g,(At.one w kw .sep).mpr o,z.clean.mpr f⟩,b,z,ki⟩

theorem At.member (a : At w ⟨0,i⟩ p) (e : (W h).stream.member p x) :
    ∃ s : m.Pos, RangeLine w s ∧ At w s x ∧ s.stop < i := by
  obtain ⟨_,g⟩ := e
  obtain ⟨s,d,_,b,l⟩ := a.segment g
  exact ⟨s,d,b,l⟩

theorem RangeLine.first_eq (p : RangeLine w s) (q : RangeLine w t)
    (z : s.stop = t.stop) : s.start = t.start := by
  suffices ∀ (s t : m.Pos), RangeLine w s → RangeLine w t →
      s.stop = t.stop → ¬ s.start < t.start from
    le_antisymm (not_lt.mp (this t s q p z.symm)) (not_lt.mp (this s t p q z))
  intro s t u v e l
  rcases v.begins with k|⟨j,f,b⟩
  · exact l (k.le.trans (nn _))
  · exact u.clean j (next_iff.mp (l.trans_eq f.symm))
      ((lt_add_one j).trans_le (f.le.trans (v.le.trans e.ge))) b

theorem RangeLine.unique (p : RangeLine w s) (q : RangeLine w t)
    (z : s.stop = t.stop) : s = t := by
  have b := p.first_eq q z
  cases s; cases t; congr


end
end Rank.Print

