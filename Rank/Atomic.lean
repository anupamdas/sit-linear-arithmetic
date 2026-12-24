import Rank.Candidates

/-!
# Atomic sorting and state tests
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok}


open Sharp.Grammar

/-- Atomic cases with model words for the names. -/
inductive Atomic {m : Engine} {h : m.Upper} : Text h → Prop
  | zero {x : Text h} : x.isName → Atomic (tag h .zero ⋄ x)
  | two {d : Tok} {x y : Text h} : d ∈ [Tok.eq,.succ,.le] →
      x.isName → y.isName → Atomic (tag h d ⋄ x ⋄ y)
  | three {d : Tok} {x y z : Text h} : d ∈ [Tok.add,.mul] →
      x.isName → y.isName → z.isName → Atomic (tag h d ⋄ x ⋄ y ⋄ z)

theorem Atomic.sorted (a : Atomic x) : Formed x := by
  cases a with
  | zero z => exact tallies.form_zero z
  | two p u v =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl|rfl
    · exact tallies.form_eq u v
    · exact tallies.form_succ u v
    · exact tallies.form_le u v
  | three p u v w =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl
    · exact tallies.form_add u v w
    · exact tallies.form_mul u v w

theorem At.two (a : At w s x) :
    s.split w.code (fun u v => m.lang.both (u.name w.code) (v.name w.code)) ↔
      ∃ y z, x = y ⋄ z ∧ y.isName ∧ z.isName := by
  apply a.split_iff
  intro i y z b c
  rw [bothL,b.name,c.name]

theorem At.three (a : At w s x) :
    s.split w.code (fun x v => v.split w.code fun y z =>
      m.lang.allOf [x.name w.code,y.name w.code,z.name w.code]) ↔
    ∃ y t, x = y ⋄ t ∧ ∃ z v, t = z ⋄ v ∧ y.isName ∧ z.isName ∧ v.isName := by
  apply a.split_iff
  intro i y t b c
  apply c.split_iff
  intro j z v f g
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,b.name,f.name,g.name]

theorem At.atomic (a : At w s x) (e : r.p = w.code) (l : s.start < s.stop) :
    r.atom U s ↔ r.flags U s.start (fun _ _ => m.lang.tt) ∧ Atomic x := by
  rw [Region.atom,bothL,e]
  apply and_congr_right
  intro _
  rw [one_of,eitherL,one_of,eitherL,one_of,eitherL,no_one,falseL,or_false,bothL,bothL,bothL,
    anyL,anyL]
  constructor
  · rintro (⟨q,g⟩|⟨⟨d,k,q⟩,g⟩|⟨⟨d,k,q⟩,g⟩)
    · obtain ⟨z,rfl⟩ := (a.first l _).mp q
      exact .zero (a.tail.name.mp g)
    · obtain ⟨z,rfl⟩ := (a.first l _).mp q
      obtain ⟨p,q,rfl,fp,fq⟩ := a.tail.two.mp g
      exact .two k fp fq
    · obtain ⟨z,rfl⟩ := (a.first l _).mp q
      obtain ⟨p,_,rfl,q,y,rfl,fp,fq,fy⟩ := a.tail.three.mp g
      exact .three k fp fq fy
  · intro z
    cases z with
    | zero u => exact .inl ⟨(a.first l _).mpr ⟨_,rfl⟩,a.tail.name.mpr u⟩
    | two p u v =>
      exact .inr (.inl ⟨⟨_,p,(a.first l _).mpr ⟨_,rfl⟩⟩,
        a.tail.two.mpr ⟨_,_,rfl,u,v⟩⟩)
    | three p u v k =>
      exact .inr (.inr ⟨⟨_,p,(a.first l _).mpr ⟨_,rfl⟩⟩,
        a.tail.three.mpr ⟨_,_,rfl,_,_,rfl,u,v,k⟩⟩)

theorem At.tail_within (_a : At w s (tag h d ⋄ x)) : Within s.tail s :=
  ⟨le_self_add,le_rfl⟩

theorem At.noSep (a : At w s x) (g : NoSep x) (b : At w t y) (e : Within t s) :
    NoSep y := by
  obtain ⟨_,_,p⟩ := a.part_of b e
  rw [p] at g
  exact (Sharp.Weight.clean_parts (Sharp.Weight.clean_parts g).2).1


end
end Rank.Print

