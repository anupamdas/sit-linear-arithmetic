import Rank.CopyTests

/-!
# The guard diagrams, including the fixed MSP and length words
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

namespace Copy
variable (v' : Copy p q a n)
include v'


theorem expr (b : s.stop ≤ n) (g : ∀ i, (ρ i).stop ≤ n) (f : ModelSchema.Expr) :
    Span.expr q (fun i => atOffset a (ρ i)) f (atOffset a s) ↔ Span.expr p ρ f s := by
  induction f generalizing s with
  | arg i => exact v'.same_span b (g i)
  | lit ts => exact v'.literal b ts
  | tag d t ih =>
    rw [Span.expr,Span.expr]
    simp only [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,bothL,trueL,and_true,offset_live,atOffset_tail]
    exact and_congr_right fun l => and_congr (v'.first (s := s) (lt_of_lt_of_le l b) d)
      (ih (s := s.tail) b)
  | cat t f ih it =>
    rw [Span.expr,Span.expr]
    apply v'.split b
    intro k _ y
    rw [bothL,bothL,ih (y.trans b),it (s := ⟨k,s.stop⟩) b]

theorem active (b : s.stop ≤ n) : (atOffset a s).active q ↔ s.active p := by
  rw [Span.active,Span.active,bothL,bothL,v'.name b,eitherL,eitherL,offset_size]
  refine and_congr Iff.rfl (or_congr Iff.rfl ?_)
  read_terms [atOffset,add_assoc,add_le_add_iff_left]

theorem inp (b : s.stop ≤ n) (l : m.Pos) :
    (atOffset a s).inputName q (atOffset a l) ↔ s.inputName p l := by
  rw [Span.inputName,Span.inputName,bothL,bothL,v'.active b,offset_width]

theorem onEnv (b : s.stop ≤ n) (c : l.stop ≤ n) (d : e.stop ≤ n)
    {y : m.Pos} (h : y.stop ≤ n) (f : ModelSchema.Expr) :
    Span.expr q (Span.env (atOffset a l) (atOffset a e) (atOffset a y)) f (atOffset a s) ↔
      Span.expr p (Span.env l e y) f s := by
  have eq : Span.env (atOffset a l) (atOffset a e) (atOffset a y) =
      fun i => atOffset a (Span.env l e y i) := by
    funext i; match i with | 0 | 1 | _+2 => rfl
  rw [eq]
  apply v'.expr b
  intro i
  match i with | 0 => exact c | 1 => exact d | _+2 => exact h

theorem guard (b : s.stop ≤ n) (c : l.stop ≤ n) :
    (atOffset a s).guard q (atOffset a l) ↔ s.guard p l := by
  rw [Span.guard,Span.guard,bothL,bothL,eitherL,eitherL,
    v'.active c,v'.onEnv b c c c]
  refine and_congr Iff.rfl (or_congr Iff.rfl (v'.part b ?_))
  intro u _ _ e
  have f := e.trans b
  rw [bothL,bothL,v'.inp f,eitherL,eitherL,anyL,anyL]
  simp only [v'.onEnv b c f f]
  refine and_congr Iff.rfl (or_congr Iff.rfl (v'.part b ?_))
  intro t _ _ z
  rw [bothL,bothL,v'.inp (z.trans b),anyL,anyL]
  simp only [v'.onEnv b c f (z.trans b)]


end Copy


end
end Rank.Engine

