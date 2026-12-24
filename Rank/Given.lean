import Rank.ExactNames

/-!
# Supplying the incoming inference at one new line
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

theorem given (e : r.toInput=I) (b : i ≤ m.R.len I.p) {F : m.Pos → Prop}
    (A : Fm) (f : Available I i (code A)) (t : ∀ s : m.Pos, s.stop < i →
      OnPaper I.p s (word A) → F s) : r.earlier i F := by
  subst I
  obtain ⟨u,l,g⟩ := f
  exact (early b).mpr ⟨_,l,_,(bare g.line).1,g.line,.inr g.mark,
    t u l (OnPaper.of_spells (l.le.trans b) g.spells)⟩

theorem use_mp (e : r.toInput=I) (b : s.stop ≤ m.R.len I.p)
    (A B : Fm) (l : OnPaper I.p s (word B))
    (p : Available I s.start (code (Form.imp A B))) (q : Available I s.start (code A)) :
    r.mp s := by
  subst I
  have c := (show s.start ≤ s.stop from le_self_add.trans l.len.le).trans b
  rw [Region.mp]
  apply given rfl c A q
  intro t _ v
  apply given rfl c (Form.imp A B) p
  intro u f h
  rw [word] at h
  rw [bothL]
  refine ⟨h.tag.1,h.tag.2.split (f.le.trans c) ?_⟩
  intro x y t z _ _
  exact (bothL ..).mpr ⟨t.same v,z.same l⟩

theorem use_gen (e : r.toInput=I) (b : s.stop ≤ m.R.len I.p)
    (A : Fm) (j : ℕ) (l : OnPaper I.p s (word (Form.all j A)))
    (p : Available I s.start (code A)) : r.gen s := by
  subst I
  have c := (show s.start ≤ s.stop from le_self_add.trans l.len.le).trans b
  rw [Region.gen,bothL]
  rw [word] at l
  refine ⟨l.tag.1,l.tag.2.split b ?_⟩
  intro x y t z d _
  rw [bothL]
  exact ⟨t.name (d.trans b),given rfl c A p (fun _ _ h => z.same h)⟩

theorem unit_lines (f : Setup r) (d : r.b=s.start) (y : r.top=s.stop+1)
    (q : r.numbered s 0) (t : r.checked U s) : r.lines U := by
  have v : r.top ≤ m.R.len r.p := by rw [top]; counting [f.room,nn r.m,nn r.b]
  have b : 1 ≤ r.m := by counting [f.size]
  rw [Region.lines,up f.mroom]
  refine ⟨1,b,?_⟩
  rw [all_cons,all_cons,all_cons,all_nil,llt,zero,before (b.trans f.mroom)]
  have u := q
  rw [Region.numbered,all_cons,all_cons,all_cons,lsucc 0,zero_add] at u
  refine ⟨zero_lt_one,by rw [d]; exact u.2.2.1,?_,trivial⟩
  intro j l
  have h : j=0 := (next_iff.mp (by rw [zero_add]; exact l : j<0+1)).antisymm (nn _)
  subst j
  rw [Region.atNumber,betweenL]
  have z : s.start ≤ r.top := by rw [← d,top]; exact le_self_add
  refine ⟨s.start,z.trans v,z,d.le,?_⟩
  rw [inside v]
  exact ⟨s.stop,(lt_add_one _).trans_eq y.symm,(bothL ..).mpr ⟨q,t⟩⟩


end
end Rank.Engine

