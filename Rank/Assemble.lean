import Rank.Forms

/-!
# Supplying correct local rank flags suffices
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U}


open Sharp.Grammar

theorem Later.assemble (p : Later R r w s) (g : Block w r)
    (a : At w s x) (b : In s r) (f : Formed x)
    (d : r.flags U s.start (R.val x)) : r.typed U s := by
  have l : s.start < s.stop := a.nonempty_iff.mpr f.1.1.ne
  rw [typed]
  cases view f with
  | atom u =>
    exact .inl ((a.atomic g.eq l).mpr ⟨(R.atomic u).mpr d,u⟩)
  | neg z =>
    refine .inr (.inl ?_)
    rw [Region.negative,g.eq,all_cons,all_cons,all_cons,all_nil]
    exact ⟨(a.first l _).mpr ⟨_,rfl⟩,(g.subform a b f a.tail_within a.tail).mpr z,
      (p.tail a z).mpr d,trivial⟩
  | binary t u v =>
    refine .inr (.inr (.inl ?_))
    rw [Region.binary,g.eq,Span.split,betweenL]
    obtain ⟨i,k,e,q,o⟩ := a.tail.split
    refine ⟨i,q.cap,e,k,?_⟩
    rw [all_cons,all_cons,all_cons,all_nil,eitherL,bothL,bothL]
    refine ⟨(g.subform a b f ⟨le_self_add,e⟩ q).mpr u,
      (g.subform (t := ⟨i,s.tail.stop⟩) a b f ⟨le_self_add.trans k,le_rfl⟩ o).mpr v,?_,trivial⟩
    rcases t with rfl|rfl
    · exact .inl ⟨(a.first l _).mpr ⟨_,rfl⟩,(p.binary q o u v).1.mpr d⟩
    · exact .inr ⟨(a.first l _).mpr ⟨_,rfl⟩,(p.binary q o u v).2.mpr d⟩
  | quantifier u v =>
    refine .inr (.inr (.inr (.inl ?_)))
    rw [Region.quantifier,g.eq,bothL,Span.split,betweenL]
    obtain ⟨i,k,e,q,o⟩ := a.tail.split
    refine ⟨(a.first l _).mpr ⟨_,rfl⟩,i,q.cap,e,k,?_⟩
    have lt : s.start < i := (lt_add_one _).trans_le k
    have vv : Within ⟨i,s.tail.stop⟩ s := ⟨lt.le,le_rfl⟩
    rw [all_cons,all_cons,all_cons,all_nil]
    exact ⟨q.name.mpr u,(g.subform a b f vv o).mpr v,
      (p.bindState g q o lt le_rfl (vv.trans b) u v).mpr d,trivial⟩
  | bounded u v y =>
    refine .inr (.inr (.inr (.inr ?_)))
    rw [Region.bounded,g.eq,bothL,Span.split,betweenL]
    obtain ⟨i,k,e,q,o⟩ := a.tail.split
    refine ⟨(a.first l _).mpr ⟨_,rfl⟩,i,q.cap,e,k,?_⟩
    rw [Span.split,betweenL]
    obtain ⟨j,k',e',v',p'⟩ := o.split
    refine ⟨j,v'.cap,e',k',?_⟩
    have vv : Within ⟨j,s.tail.stop⟩ s := ⟨(le_self_add.trans k).trans k',le_rfl⟩
    rw [all_cons,all_cons,all_cons,all_cons,all_nil]
    exact ⟨q.name.mpr u,v'.name.mpr v,(g.subform a b f vv p').mpr y,
      (p.boundState q v' p' u v y).mpr d,trivial⟩

theorem Later.typed (p : Later R r w s) (g : Block w r)
    (a : At w s x) (b : In s r) (f : Formed x) :
    r.typed U s ↔ r.flags U s.start (R.val x) :=
  ⟨p.transfer g a b f,p.assemble g a b f⟩


end
end Rank.Print

