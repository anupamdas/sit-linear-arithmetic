import Rank.Quantified

/-!
# Determination of the parent flag by its actual children
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U}


open Sharp.Grammar

theorem Later.binary (p : Later R r w s)
    (a : At w ⟨s.tail.start,i⟩ x) (b : At w ⟨i,s.tail.stop⟩ y)
    (f : Formed x) (g : Formed y) :
    (r.flags U s.start (r.arrowState ⟨s.tail.start,i⟩ ⟨i,s.tail.stop⟩) ↔
      r.flags U s.start (R.val (tag h .imp ⋄ x ⋄ y))) ∧
    (r.flags U s.start (fun e k => m.lang.both
      (r.arrowState ⟨s.tail.start,i⟩ ⟨i,s.tail.stop⟩ e k)
      (r.arrowState ⟨i,s.tail.stop⟩ ⟨s.tail.start,i⟩ e k)) ↔
      r.flags U s.start (R.val (tag h .iff ⋄ x ⋄ y))) := by
  constructor <;> apply flags_congr <;> intro e k l
  · exact (p.arrow a b f g e k l).1.trans (R.imp f g e k l).symm
  · rw [bothL,R.equiv f g e k l]
    exact and_congr (p.arrow a b f g e k l).1 (p.arrow a b f g e k l).2

theorem Rating.atomic (R : Rating h U) (f : Atomic x) :
    r.flags U s.start (fun _ _ => m.lang.tt) ↔ r.flags U s.start (R.val x) :=
  flags_congr fun e k l => (trueL m).trans (iff_true_intro (R.atom f e k l)).symm

theorem Later.transfer (p : Later R r w s) (g : Block w r)
    (a : At w s x) (b : In s r) (f : Formed x)
    (d : r.typed U s) : r.flags U s.start (R.val x) := by
  have l : s.start < s.stop := a.nonempty_iff.mpr f.1.1.ne
  rw [typed,a.atomic g.eq l] at d
  rcases d with ⟨c,u⟩|d|d|d|d
  · exact (R.atomic u).mp c
  · rw [Region.negative,all_cons,all_cons,all_cons,g.eq] at d
    obtain ⟨y,rfl⟩ := (a.first l _).mp d.1
    have z := (g.subform a b f a.tail_within a.tail).mp d.2.1
    exact (p.tail a z).mp d.2.2.1
  · rw [Region.binary,g.eq,Span.split,betweenL] at d
    obtain ⟨i,_,e,k,t⟩ := d
    rw [all_cons,all_cons,all_cons,eitherL,bothL,bothL] at t
    obtain ⟨u,z⟩ := a.tail_nonempty l
    obtain ⟨y,v,rfl,q,o⟩ := z.cut k e
    have c := (g.subform a b f ⟨le_self_add,e⟩ q).mp t.1
    have j := (g.subform (t := ⟨i,s.tail.stop⟩) a b f ⟨le_self_add.trans k,le_rfl⟩ o).mp t.2.1
    rcases t.2.2.1 with d|d
    · rw [(a.cut_head l z _).mp d.1]
      exact (p.binary q o c j).1.mp d.2
    · rw [(a.cut_head l z _).mp d.1]
      exact (p.binary q o c j).2.mp d.2
  · rw [Region.quantifier,g.eq,bothL,Span.split,betweenL] at d
    obtain ⟨d,i,_,e,k,t⟩ := d
    obtain ⟨u,rfl⟩ := (a.first l _).mp d
    obtain ⟨y,v,rfl,q,o⟩ := a.tail.cut k e
    rw [all_cons,all_cons,all_cons,q.name] at t
    have lt : s.start < i := (lt_add_one _).trans_le k
    have vv : Within ⟨i,s.tail.stop⟩ s := ⟨lt.le,le_rfl⟩
    exact (p.bindState g q o lt le_rfl (vv.trans b) t.1
      ((g.subform a b f vv o).mp t.2.1)).mp t.2.2.1
  · rw [Region.bounded,g.eq,bothL,Span.split,betweenL] at d
    obtain ⟨d,i,_,e,k,t⟩ := d
    obtain ⟨u,rfl⟩ := (a.first l _).mp d
    obtain ⟨y,v,rfl,q,o⟩ := a.tail.cut k e
    rw [Span.split,betweenL] at t
    obtain ⟨j,_,e',k',t⟩ := t
    obtain ⟨z,p',rfl,v',p''⟩ := o.cut k' e'
    rw [all_cons,all_cons,all_cons,all_cons,q.name,v'.name] at t
    have u' := (g.subform (t := ⟨j,s.tail.stop⟩) a b f ⟨(le_self_add.trans k).trans k',le_rfl⟩ p'').mp t.2.2.1
    exact (p.boundState q v' p'' t.1 t.2.1 u').mp t.2.2.2.1


end
end Rank.Print

