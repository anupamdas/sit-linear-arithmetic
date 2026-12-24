import Rank.UnaryNames

/-!
# Detecting exactly the forbidden unary variable, including at binders
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos}


open Sharp.MatrixScan (Ends Absent v1_split)

theorem At.token_single {d : Tok} (a : At w s (tag h d)) :
    s.start+1 = s.stop ∧ m.lang.token w.code s.start d := by
  have e := a.end_eq
  rw [st] at e
  exact ⟨e,(token_code (by counting [a.bound]) d).mpr a.sub⟩

theorem At.last_iff (a : At w s x) (d : Tok) :
    (∃ i, s.start ≤ i ∧ i+1=s.stop ∧ m.lang.token w.code i d) ↔
      ∃ z, x = z ⋄ tag h d := by
  constructor
  · rintro ⟨i,l,g,k⟩
    obtain ⟨z,t,rfl,_,q⟩ := a.cut l (by counting)
    have p := (At.one w (i := i) (by counting [a.bound]) d).mp k
    rw [g] at p
    exact ⟨z,by rw [q.unique p]⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨i,l,_,_,g⟩ := a.split
    exact ⟨i,l,g.token_single⟩

theorem At.ends (a : At w s x) : Ends x ↔
    ¬∃ j, s.start ≤ j ∧ j+1=s.stop ∧ m.lang.token w.code j .tick := by
  rw [a.last_iff]
  exact ⟨fun e ⟨z,b⟩ => e z b,fun e z b => e ⟨z,b⟩⟩

theorem At.noOne_iff (a : At w s x) :
    s.noOne w.code ↔ ∀ i, s.start ≤ i → i+1 < s.stop →
      m.lang.token w.code i .tick → m.lang.token w.code (i+1) .v →
      ∃ j, s.start ≤ j ∧ j+1 = i ∧ m.lang.token w.code j .tick := by
  read_all [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Span.noOne]
  constructor
  · intro h i l b p q
    have z : i < s.stop := by counting
    obtain ⟨j,_,_,g,f,r⟩ := h i (z.le.trans a.cap) z l ⟨b,p,q⟩
    exact ⟨j,g,f,r⟩
  · rintro h i _ t l ⟨b,p,q⟩
    obtain ⟨j,g,e,f⟩ := h i l b p q
    have k : j ≤ i := by counting
    exact ⟨j,k.trans (t.le.trans a.cap),k,g,e,f⟩

theorem At.absent (a : At w s x) : s.noOne w.code ↔ Absent x := by
  rw [a.noOne_iff]
  constructor
  · rintro f ⟨p,r,e,rfl⟩
    obtain ⟨u,l,g,t,_⟩ := a.locate
    rw [v1_split] at g
    obtain ⟨i,_,_,b,d⟩ := g.split
    obtain ⟨k,z⟩ := b.token_single
    obtain ⟨n,q⟩ := d.token_single
    change u.start+1=i at k
    change i+1=u.stop at n
    have v := (t.ends.mp e)
    apply v
    exact f u.start l.1 (by counting [l.2]) z (by rw [k]; exact q)
  · intro g i l b d z
    have f : i < s.stop := by counting
    obtain ⟨p,v,rfl,t,v'⟩ := a.cut l f.le
    obtain ⟨q,e⟩ := (v'.first f .tick).mp d
    subst v
    obtain ⟨r,e⟩ := (v'.tail.first b .v).mp z
    subst q
    by_contra n
    exact g ⟨p,r,t.ends.mpr n,by rw [v1_split,Sharp.assoc]⟩


end
end Rank.Print

