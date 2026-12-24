import Rank.Bounded

/-!
# Every fixed bounded formula defines an elementary relation
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {A B : Type} [Variables m A] [Variables m B] [Boxed m A] [Boxed m B]
  {f g : A → m.X} {P Q : A → Prop} {k n l x y z i j : m.X}


variable [Wide m]
theorem eval_dfn {σ : A → Val m.X} (h : ∀ i, m.Dfn (fun x => σ x i)) (s : Term) :
    m.Dfn (fun x => m.R.eval (σ x) s) := by
  induction s with
  | var i => exact h i
  | zero | one => exact Dfn.const _
  | succ _ ih => exact ih.add (Dfn.const 1)
  | half _ ih => exact ih.half
  | len _ ih => exact ih.len
  | add _ _ l r => exact l.add r
  | mul _ _ l r => exact l.mul r
  | msp _ _ l r => exact l.msp r

theorem sat_elem {σ : A → Val m.X} (h : ∀ i, m.Dfn (fun x => σ x i)) {s : Formula}
    (e : s.bounded = true) : m.E (fun x => m.R.sat (σ x) s) := by
  induction s generalizing A with
  | eq s t => exact (eval_dfn h s).eq (eval_dfn h t)
  | le s t => exact (eval_dfn h s).le (eval_dfn h t)
  | neg _ ih => exact (ih h e).neg
  | imp _ _ l r | iff _ _ l r =>
    simp only [Formula.bounded,Bool.and_eq_true] at e
    first | exact (l h e.1).imp (r h e.2) | exact (l h e.1).iff (r h e.2)
  | all | ex => contradiction
  | ball i t a ih | bex i t a ih =>
    simp only [Formula.bounded,Bool.and_eq_true] at e
    let τ (x : A × m.X) := Semantics.set (σ x.1) i x.2
    have k : ∀ j, m.Dfn (fun x => τ x j) := by
      intro j
      by_cases b : j=i
      · subst j; simp only [τ,set_self]; exact (Part.id _).snd.term
      simp only [τ,set_other b]; exact (h _).lift
    simp only [Ops.sat,m.R.eval_set _ _ _ _ e.1]
    first
    | exact (eval_dfn h t).all (r := fun x y => m.R.sat (τ (x,y)) a) (ih k e.2)
    | exact (eval_dfn h t).ex (r := fun x y => m.R.sat (τ (x,y)) a) (ih k e.2)

theorem elem_proof (h : m.Dfn f) (k : m.Dfn g) (U : Theory) :
    m.E (fun x => m.R.sat (Blocks.pair (f x) (g x)) (functional U)) := by
  apply sat_elem _ (bounded U)
  intro i
  by_cases b : i=0 <;> simp only [Blocks.pair,b,↓reduceIte] <;> assumption

theorem elementary_test (m : Engine) [Wide m] (U : Theory) (a : m.X) :
    m.E (fun p => m.R.sat (Blocks.pair p a) (functional U)) :=
  elem_proof (Part.id _).term (Dfn.const a) U


end
end Rank.Engine

