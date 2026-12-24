import Rank.Rating

/-!
# The flags of universal and bounded binders
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U}


theorem Later.bindState (p : Later R r w s) (g : Block w r)
    (q : At w t x) (o : At w u y)
    (l : s.start < u.start) (e : u.stop ≤ s.stop) (b : In u r)
    (a : x.isName) (f : Formed y) :
    r.flags U s.start (r.bindState t u) ↔ r.flags U s.start (R.val (tag h .all ⋄ x ⋄ y)) := by
  apply flags_congr
  intro v k d
  have ht : u.start < u.stop := o.nonempty_iff.mpr f.1.1.ne
  rw [R.bind a f v k d,Region.bindState,bothL,g.eq,o.first ht,Span.split,betweenL]
  constructor
  · rintro ⟨⟨z,rfl⟩,j,_,hi,hj,m⟩
    obtain ⟨z',w',rfl,oz,ow⟩ := o.tail.cut hj hi
    rw [all_cons,all_cons,all_cons,all_cons,oz.guard q] at m
    have u' := (g.subform o b f ⟨le_self_add,hi⟩ oz).mp m.1
    have v' := (g.subform (t := ⟨j,u.tail.stop⟩) o b f ⟨le_self_add.trans hj,le_rfl⟩ ow).mp m.2.1
    exact ⟨_,_,rfl,u',m.2.2.1,v',(p.get (t := ⟨j,u.tail.stop⟩)
      (l.trans_le (le_self_add.trans hj)) e ow v' v k d).mp m.2.2.2.1⟩
  rintro ⟨z,w',rfl,u',a',v',m'⟩
  obtain ⟨j,hj,hi,oz,ow⟩ := o.tail.split
  refine ⟨⟨_,rfl⟩,j,oz.cap,hi,hj,?_⟩
  rw [all_cons,all_cons,all_cons,all_cons,all_nil,oz.guard q]
  exact ⟨(g.subform o b f ⟨le_self_add,hi⟩ oz).mpr u',
    (g.subform (t := ⟨j,u.tail.stop⟩) o b f ⟨le_self_add.trans hj,le_rfl⟩ ow).mpr v',a',
    (p.get (t := ⟨j,u.tail.stop⟩) (l.trans_le (le_self_add.trans hj)) e ow v' v k d).mpr m',
    trivial⟩

theorem Later.boundState (p : Later R r w s)
    (q : At w ⟨s.tail.start,i⟩ x) (o : At w ⟨i,j⟩ y) (c : At w ⟨j,s.tail.stop⟩ z)
    (a : x.isName) (b : y.isName) (f : Formed z) :
    r.flags U s.start (r.boundState ⟨s.tail.start,i⟩ ⟨i,j⟩ ⟨j,s.tail.stop⟩) ↔
      r.flags U s.start (R.val (tag h .bd ⋄ x ⋄ y ⋄ z)) := by
  apply flags_congr
  intro v k l
  rw [R.bd a b f v k l]
  have f' := p.get (t := ⟨j,s.tail.stop⟩) ((lt_add_one _).trans_le (q.le.trans o.le))
    le_rfl c f false (jump v k) ((jump_le ..).trans l)
  unfold Region.boundState
  by_cases H : jump v k = 0
  · unfold jump at *
    simp only [if_pos H,if_true,falseL,H,ne_eq,not_true_eq_false,false_and]
  · unfold jump at *
    simp only [if_neg H,bothL,lneg,q.eqName o a b,f',and_iff_right H]



end
end Rank.Print

