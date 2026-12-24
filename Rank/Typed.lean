import Rank.Atomic

/-!
# Sorting from local checks at all heads
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok}


open Sharp.Grammar

theorem Block.root (g : Block w r) (a : At w s x) (b : In s r)
    (f : NoSep x) (q : At w t y) (d : Within t s) :
    r.form t → Root y := (g.form_iff q (d.trans b) (a.noSep f q d)).mp

theorem At.tail_nonempty (a : At w s x) (l : s.start < s.stop) :
    ∃ y, At w s.tail y := at_exists w (step l) a.bound

theorem At.cut_head (a : At w s x) (l : s.start < s.stop)
    (q : At w s.tail y) (d : Tok) :
    s.first w.code d ↔ x = tag h d ⋄ y := by
  rw [a.first l d]
  constructor
  · rintro ⟨z,rfl⟩
    rw [q.unique a.tail]
  · exact fun e => ⟨_,e⟩

theorem typed (r : m.Page) (U : Theory) (s : m.Pos) :
    r.typed U s ↔ r.atom U s ∨ r.negative U s ∨ r.binary U s ∨
      r.quantifier U s ∨ r.bounded U s := by read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.typed]

theorem Block.toShape (g : Block w r) (a : At w s x) (b : In s r)
    (f : NoSep x) (l : s.start < s.stop) (d : r.typed U s) : Shape Root x := by
  rw [typed,a.atomic g.eq l] at d
  rcases d with ⟨_,u⟩|d|d|d|d
  · exact u.sorted.2 _ (.refl x) u.sorted.1
  · rw [Region.negative,all_cons,all_cons,g.eq] at d
    obtain ⟨y,rfl⟩ := (a.first l _).mp d.1
    exact ⟨.neg,by decide,_,rfl,Args.single (i := true)
      (g.root a b f a.tail a.tail_within d.2.1)⟩
  · rw [Region.binary,g.eq,Span.split,betweenL] at d
    obtain ⟨i,_,e,k,t⟩ := d
    rw [all_cons,all_cons,all_cons,eitherL,bothL,bothL] at t
    obtain ⟨u,z⟩ := a.tail_nonempty l
    obtain ⟨y,v,rfl,q,o⟩ := z.cut k e
    have c := g.root a b f q ⟨le_self_add,e⟩ t.1
    have j := g.root a b f o ⟨le_self_add.trans k,le_rfl⟩ t.2.1
    rcases t.2.2.1 with d|d
    · exact ⟨.imp,by decide,_,(a.cut_head l z _).mp d.1,Args.pair (i := true) (j := true) c j⟩
    · exact ⟨.iff,by decide,_,(a.cut_head l z _).mp d.1,Args.pair (i := true) (j := true) c j⟩
  · rw [Region.quantifier,g.eq,bothL,Span.split,betweenL] at d
    obtain ⟨d,i,_,e,k,t⟩ := d
    obtain ⟨u,rfl⟩ := (a.first l _).mp d
    obtain ⟨y,v,rfl,q,o⟩ := a.tail.cut k e
    rw [all_cons,all_cons,q.name] at t
    exact ⟨.all,by decide,_,rfl,Args.pair (i := false) (j := true) t.1
      (g.root a b f o ⟨le_self_add.trans k,le_rfl⟩ t.2.1)⟩
  · rw [Region.bounded,g.eq,bothL,Span.split,betweenL] at d
    obtain ⟨d,i,_,e,k,t⟩ := d
    obtain ⟨u,rfl⟩ := (a.first l _).mp d
    obtain ⟨y,v,rfl,q,o⟩ := a.tail.cut k e
    rw [Span.split,betweenL] at t
    obtain ⟨j,_,e',k',t⟩ := t
    obtain ⟨z,p,rfl,v',p'⟩ := o.cut k' e'
    rw [all_cons,all_cons,all_cons,q.name,v'.name] at t
    exact ⟨.bd,by decide,_,rfl,Args.triple (i := false) (j := false) (k := true)
      t.1 t.2.1 (g.root a b f p' ⟨(le_self_add.trans k).trans k',le_rfl⟩ t.2.2.1)⟩


end
end Rank.Print

