import Rank.SegmentTest

/-!
# Literal implications and variable names at earlier lines
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U}


/-- Accessibility only restricts the use of earlier lines. It imposes
no change to the actual printed word of a premise. -/
def Access (r : m.Page) (w : Text h) (i : m.X) (x : Text h) :=
  ∃ s : m.Pos, RangeLine w s ∧ At w s x ∧ s.start < s.stop ∧
    s.stop < i ∧ (r.b ≤ s.start ∨ r.marks s.stop)

theorem earlier (g : Block w r) (l : i ≤ size w) (F : m.Pos → Prop) (P : Text h → Prop)
    (p : ∀ s x, s.start < s.stop → At w s x → (F s ↔ P x)) :
    r.earlier i F ↔ ∃ y, Access r w i y ∧ P y := by
  rw [Region.earlier,g.eq,inside (l.trans (width_le _))]
  constructor
  · rintro ⟨t,d,f⟩
    rw [belowL] at f
    obtain ⟨k,_,q,v⟩ := f
    have hi := d.trans_le l
    rw [all_cons,all_cons,all_cons,all_nil,line g.eq hi,eitherL,lle] at v
    obtain ⟨x,a⟩ := at_exists w q.le hi.le
    exact ⟨x,⟨⟨k,t⟩,v.1.1,a,q,d,v.2.1⟩,(p _ _ q a).mp v.2.2.1⟩
  · rintro ⟨x,⟨s,b,a,e,k,z⟩,v⟩
    refine ⟨s.stop,k,?_⟩
    rw [belowL]
    refine ⟨s.start,e.le.trans a.cap,e,?_⟩
    rw [all_cons,all_cons,all_cons,all_nil,line g.eq b.hi,eitherL,lle]
    exact ⟨⟨b,e⟩,z,(p s x e a).mpr v,trivial⟩

theorem At.implication (g : Block w r) (a : At w s x) (b : At w t y)
    (c : At w u z) (l : u.start < u.stop) :
    m.lang.both (u.first r.p .imp)
      (u.tail.split r.p fun v d => m.lang.both (v.same r.p s) (d.same r.p t)) ↔
    z = tag h .imp ⋄ x ⋄ y := by
  rw [bothL,g.eq]
  refine (and_iff_right (show u.nonempty from l)).symm.trans ?_
  apply c.tag_action _ (fun k => k.split w.code fun v d =>
    m.lang.both (v.same w.code s) (d.same w.code t))
  intro q e
  refine (e.split_iff _ (fun v d => v=x ∧ d=y) ?_).trans ?_
  · intro i v d f h
    rw [bothL,f.same a,h.same b]
  · exact ⟨by rintro ⟨_,_,h,rfl,rfl⟩;exact h,fun h => ⟨_,_,h,rfl,rfl⟩⟩

theorem At.mp (a : At w s x) (g : Block w r) : r.mp s ↔
    ∃ y, Access r w s.start y ∧ Access r w s.start (tag h .imp ⋄ y ⋄ x) := by
  rw [Region.mp]
  have v := a.le.trans a.bound
  apply earlier g v
  intro t y _ b
  refine (earlier g v _ (fun z => z = tag h .imp ⋄ y ⋄ x)
    (fun _ _ l c => At.implication g b a c l)).trans ?_
  exact exists_eq_right

theorem At.gen (a : At w s x) (g : Block w r) (l : s.start < s.stop) : r.gen s ↔
    ∃ y z, y.isName ∧ Access r w s.start z ∧ x = tag h .all ⋄ y ⋄ z := by
  have v := a.le.trans a.bound
  rw [Region.gen,bothL,g.eq,a.first l]
  have k (d : Text h) (b : At w s.tail d) :
      (s.tail.split w.code fun y z => m.lang.both (y.name w.code)
        (r.earlier s.start (z.same w.code))) ↔
      ∃ y z, d = y ⋄ z ∧ y.isName ∧ Access r w s.start z := by
    apply b.split_iff
    intro i y z u q
    rw [bothL,u.name]
    apply and_congr_right
    intro _
    refine (earlier g v _ (fun y => z = y) (fun _ _ _ c => q.same c)).trans ?_
    exact ⟨by rintro ⟨_,p,rfl⟩; exact p,fun p => ⟨_,p,rfl⟩⟩
  constructor
  · rintro ⟨⟨d,rfl⟩,t⟩
    obtain ⟨y,z,rfl,b,d⟩ := (k _ a.tail).mp t
    exact ⟨_,_,b,d,rfl⟩
  · rintro ⟨y,z,b,d,rfl⟩
    exact ⟨⟨_,rfl⟩,(k _ a.tail).mpr ⟨_,_,rfl,b,d⟩⟩


end
end Rank.Print

