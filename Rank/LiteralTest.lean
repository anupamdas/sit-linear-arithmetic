import Rank.Compare

/-!
# The same ground diagrams and arbitrary pattern expressions
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos}


theorem literal_nil (s : m.Pos) (p : m.X) :
    s.literal p [] ↔ s.start = s.stop := by
  read_terms [Span.literal,Span.size]
  simp

theorem literal_cons (s : m.Pos) (p : m.X) (d : Tok) (ts : List Tok) :
    s.literal p (d::ts) ↔ s.nonempty ∧ s.first p d ∧ s.tail.literal p ts := by
  read_terms [Span.literal,Span.size,Span.nonempty,Span.tail,Span.first,List.zipIdx_cons,
    List.zipIdx_succ,List.length_cons,Nat.cast_succ,List.forall_mem_cons,
    List.forall_mem_map,add_zero]
  have shift (j : ℕ) : s.start + ((j:m.X)+1) = s.start + 1 + (j:m.X) := by ring
  simp only [shift]
  constructor
  · rintro ⟨t,g,l⟩
    exact ⟨by counting [nn (ts.length:m.X)],g,t,l⟩
  · exact fun h => ⟨h.2.2.1,h.2.1,h.2.2.2⟩

theorem At.tag_pos {d : Tok} (a : At w s (tag h d ⋄ x)) : s.start < s.stop := by
  have b := a.end_eq
  rw [cat,st] at b
  counting [nn (size x)]

theorem At.tag_iff (a : At w s x) (d : Tok) (y : Text h) :
    (s.nonempty ∧ s.first w.code d ∧ At w s.tail y) ↔ x = tag h d ⋄ y := by
  constructor
  · rintro ⟨l,f,k⟩
    obtain ⟨v,rfl⟩ := (a.first l d).mp f
    rw [a.tail.unique k]
  · rintro rfl
    exact ⟨a.tag_pos,(a.first a.tag_pos d).mpr ⟨_,rfl⟩,a.tail⟩

theorem At.tag_action (a : At w s x) (d : Tok) (F : m.Pos → Prop) (y : Text h)
    (e : ∀ z, At w s.tail z → (F s.tail ↔ z=y)) :
    (s.nonempty ∧ s.first w.code d ∧ F s.tail) ↔ x = tag h d ⋄ y := by
  constructor
  · rintro ⟨l,f,k⟩
    obtain ⟨v,rfl⟩ := (a.first l d).mp f
    rw [(e v a.tail).mp k]
  · rintro rfl
    exact ⟨a.tag_pos,(a.first a.tag_pos d).mpr ⟨_,rfl⟩,(e y a.tail).mpr rfl⟩

theorem At.literal (a : At w s x) (ts : List Tok) :
    s.literal w.code ts ↔ x = (W h).R.word ts := by
  induction ts generalizing s x with
  | nil => rw [literal_nil,a.empty_iff]; rfl
  | cons t ts ih =>
    rw [literal_cons,Sharp.MatrixScan.cons_eq]
    exact a.tag_action _ (fun u => u.literal w.code ts) _ fun _ g => ih g

theorem At.expr (a : At w s x) (ρ : ℕ → m.Pos) (σ : ℕ → Text h)
    (g : ∀ j, At w (ρ j) (σ j)) (e : ModelSchema.Expr) :
    Span.expr w.code ρ e s ↔ x = Sharp.Matcher.expr (W h) σ e := by
  induction e generalizing x s with
  | arg i => exact a.same (g i)
  | lit ts => exact a.literal ts
  | tag t e ih =>
    unfold Span.expr
    rw [all_of,all_of,all_of,no_all]
    rw [bothL,bothL,bothL,trueL,and_true]
    exact a.tag_action _ (Span.expr w.code ρ e) _ fun _ f => ih f
  | cat e f ie jf =>
    rw [Span.expr]
    refine (a.split_iff _ (fun y z => y = Sharp.Matcher.expr (W h) σ e ∧
      z = Sharp.Matcher.expr (W h) σ f) ?_).trans ?_
    · intro i y z p q
      rw [bothL,ie p,jf q]
    · exact ⟨by rintro ⟨y,z,rfl,rfl,rfl⟩; rfl,fun d => ⟨_,_,d,rfl,rfl⟩⟩


end
end Rank.Print

