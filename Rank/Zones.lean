import Rank.Fields

/-!
# Numeric intervals determined by the supplied segmentation mask
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v u x y z : Text h} {i j k n a b l o d : m.X} {s t : m.Pos} {r : m.Page} {I : m.Source} {U : Theory}


def Flag (I : m.Source) (i : m.X) :=
  i=0 ∨ ∃ j, j+1=i ∧ I.marks j

theorem flag_zero (I : m.Source) : Flag I 0 := .inl rfl

theorem flag_next (I : m.Source) (j : m.X) : Flag I (j+1) ↔ I.marks j := by
  constructor
  · rintro (l|⟨i,y,p⟩)
    · exfalso; counting [nn j]
    · rw [← add_right_cancel y]; exact p
  exact fun v => .inr ⟨_,rfl,v⟩

structure Zone (w : Text h) (I : m.Source) (i j : m.X) : Prop where
  lt : i < j
  hi : j ≤ size w
  left : Flag I i
  right : Flag I j
  clear : ∀ k, i < k → k < j → ¬ Flag I k

theorem Zone.eq (q : Zone w I i j) (d : Zone w I a b)
    (l : i < b) (u : a < j) : i=a ∧ j=b := by
  rcases lt_trichotomy i a with e|rfl|e
  · exact (q.clear a e u d.left).elim
  · rcases lt_trichotomy j b with e|rfl|e
    · exact (d.clear j q.lt e q.right).elim
    · exact ⟨rfl,rfl⟩
    exact (q.clear b d.lt e d.right).elim
  exact (d.clear i e l q.left).elim

theorem Zone.after (q : Zone w I i j) (a : Flag I k) (g : k < j) : k ≤ i :=
  le_of_not_gt (fun l => q.clear k l g a)
theorem Zone.before (q : Zone w I i j) (a : Flag I k) (g : i < k) : j ≤ k :=
  le_of_not_gt (fun l => q.clear k g l a)

structure Verified (w : Text h) (I : m.Source) (U : Theory) : Prop where
  word : I.p=w.code
  size : 3 ≤ Print.size w
  mask : m.R.len I.mask ≤ Print.size w
  last : I.last (Print.size w)
  legal : Legal w
  check : ∀ j, j < Print.size w → I.marks j → I.ending U j

theorem verified (e : I.p = w.code) (t : I.proof U) : Verified w I U := by
  obtain ⟨a,b,c,d,f⟩ := (proof e).mp t
  rw [Input.sizeLimits,all_cons] at b
  exact ⟨e,a,b.1,c,d,f⟩

namespace Verified
variable (p : Verified w I U)
include p

theorem positive : 0 < Print.size w := by counting [p.size]

theorem final_flag : Flag I (Print.size w) := by
  obtain ⟨s,e,d,_⟩ := (Print.last p.word).mp p.last
  exact .inr ⟨s.stop,e,d⟩

theorem certificate (l : i < Print.size w) (b : I.marks i) :
    ∃ r, Ends I U w i r := (ending p.word p.legal l).mp (p.check _ l b)

omit p in
theorem zone (e : Ends I U w i r) (l : i < Print.size w) (b : I.marks i) :
    Zone w I r.b (i+1) := by
  have a : r.b+r.m=i+1 := e.eq
  refine ⟨by counting [e.block.setup.size],step l,e.start,.inr ⟨i,rfl,b⟩,?_⟩
  rintro k u z (v|⟨t,rfl,f⟩)
  · counting [nn r.b]
  exact e.before t (next_iff.mp u) (by counting) f

theorem block (q : Zone w I i j) :
    ∃ r, r.toInput = I ∧ r.b = i ∧ r.top = j ∧ Block w r ∧ r.lines U := by
  obtain ⟨k,rfl⟩ := pred ((nn _).trans_lt q.lt)
  have l := step_iff.mp q.hi
  have f := (flag_next ..).mp q.right
  obtain ⟨r,e⟩ := p.certificate l f
  have z := zone e l f
  exact ⟨r,e.input,(z.eq q z.lt q.lt).1,e.eq,e.block,e.ok⟩

theorem wide (q : Zone w I i j) : i+3 ≤ j := by
  obtain ⟨r,_,rfl,rfl,g,_⟩ := p.block q
  rw [top]
  counting [g.setup.size]

theorem bar (l : i < Print.size w) (b : I.marks i) : Bar w i := by
  obtain ⟨r,e⟩ := p.certificate l b
  exact e.sep

theorem before (l : i ≤ Print.size w) (b : Flag I i) : Beg w i := by
  rcases b with u|⟨j,rfl,a⟩
  · exact .inl u
  exact .inr ⟨j,rfl,p.bar (step_iff.mp l) a⟩

theorem covering (l : i < Print.size w) :
    ∃ a b, Zone w I a b ∧ a ≤ i ∧ i < b := by
  obtain ⟨j,eq,f⟩ : ∃ j, j+1=Print.size w ∧ I.marks j :=
    p.final_flag.resolve_left p.positive.ne'
  have t : m.Scan (fun k => i ≤ k ∧ I.marks k) :=
    ((Local.fixed i).le (Local.id m)).and (scan_mark I)
  obtain ⟨k,c,⟨a,b⟩,h⟩ := t.least ((size_small w).mono (le_self_add.trans eq.le)) ⟨by counting,f⟩
  have e : k < Print.size w := by counting
  obtain ⟨r,d⟩ := p.certificate e b
  refine ⟨_,_,zone d e b,?_,next_iff.mpr a⟩
  rcases d.start with z|⟨u,z,g⟩
  · rw [z]; exact nn _
  rw [← z]
  have y : r.b+r.m=k+1 := d.eq
  exact step (lt_of_not_ge (fun s => h u (by counting [d.block.setup.size]) ⟨s,g⟩))

end Verified


end
end Rank.Print

