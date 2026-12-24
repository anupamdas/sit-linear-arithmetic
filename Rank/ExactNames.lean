import Rank.OnPaper

/-!
# Every printed token, including the whole unary name
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

namespace OnPaper
variable {ts us : List Tok}

theorem same (t : OnPaper p s ts) (u : OnPaper p l ts) : s.same p l := by
  read_terms [Span.same,Span.eqSize,beforeL]
  refine ⟨by counting [t.len,u.len],?_⟩
  intro j _ _ c
  have d : j < (ts.length:m.X) := by counting [t.len]
  obtain ⟨i,g,rfl⟩ := little d
  exact (Print.same_iff ((Print.token ..).mp (t.digit i g))
    ((Print.token ..).mp (u.digit i g))).mpr rfl

theorem tag (t : OnPaper p s (δ::ts)) :
    s.first p δ ∧ OnPaper p s.tail ts := by
  have v := t.digit 0 (by simp)
  have z := t.len
  rw [List.length_cons,Nat.cast_succ] at z
  rw [Nat.cast_zero,add_zero,List.getElem_cons_zero] at v
  refine ⟨v,⟨show s.start+1+(ts.length:m.X) = s.stop by counting,?_⟩⟩
  intro i b
  have g := t.digit (i+1) (by simpa using b)
  rw [List.getElem_cons_succ,Nat.cast_succ,show s.start + ((i:m.X)+1)
    = s.start+1+(i:m.X) by ring] at g
  exact g

theorem split (t : OnPaper p s (ts ++ us)) (q : s.stop ≤ m.R.len p)
    {F : m.Pos → m.Pos → Prop}
    (z : ∀ l e, OnPaper p l ts → OnPaper p e us → l.stop ≤ s.stop → e.stop=s.stop → F l e) :
    s.split p F := by
  let j := s.start+(ts.length:m.X)
  have e := t.len
  rw [List.length_append,Nat.cast_add,← add_assoc] at e
  have b : j ≤ s.stop := le_self_add.trans e.le
  rw [Span.split,betweenL]
  refine ⟨j,b.trans q,b,le_self_add,z _ _ ⟨rfl,?_⟩ ⟨e,?_⟩ b rfl⟩
  · intro i l
    have a := t.digit i (by simp only [List.length_append]; omega)
    rw [List.getElem_append_left l] at a
    exact a
  intro i l
  have a := t.digit (ts.length+i) (by simp [l])
  rw [List.getElem_append_right (by omega),Nat.cast_add,← add_assoc] at a
  simpa only [Nat.add_sub_cancel_left] using a

theorem name_parts {x : ℕ} (t : OnPaper p s (varWord x)) :
    ∃ j, j+1=s.stop ∧ s.start ≤ j ∧ m.lang.token p j .v ∧
      ∀ i, s.start ≤ i → i < j → m.lang.token p i .tick := by
  induction x generalizing s with
  | zero =>
    have h := t.len
    rw [varWord,List.length_singleton,Nat.cast_one] at h
    exact ⟨s.start,h,le_rfl,t.tag.1,fun _ l g => (not_lt.mpr l g).elim⟩
  | succ x ih =>
    have u := t.tag
    obtain ⟨j,y,l,f,d⟩ := ih u.2
    change s.start+1 ≤ j at l
    refine ⟨j,y,by counting,f,?_⟩
    intro i e b
    rcases e.eq_or_lt with rfl|z
    · exact u.1
    exact d i (step z) b

theorem name {x : ℕ} (t : OnPaper p s (varWord x)) (q : s.stop ≤ m.R.len p) :
    s.name p := by
  obtain ⟨j,e,l,v,g⟩ := t.name_parts
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Span.name,inside q,windowL]
  exact ⟨j,(lt_add_one _).trans_eq e,e,l,v,fun i _ b t => g i t b⟩

end OnPaper


end
end Rank.Engine

