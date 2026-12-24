import SIT.SharpUWord

/-! # Counting interface for the level-zero arity parser -/
namespace SIT.Sharp.Grammar
open Uniform Words

/-- A common algorithm to count letters of a specified kind. Only
three lists of letters are used by the balance test. -/
structure Tallies where
  tally : List Tok → ∀ m : World, m.R.Word → m.D
  nil : ∀ ts m, tally ts m m.stream.empty = m.R.emb 0
  cat : ∀ ts {m : World} (a b : m.R.Word),
    tally ts m (a ⋄ b) = m.R.addFn (tally ts m a) (tally ts m b)
  one : ∀ ts (m : World) (t : Tok),
    tally ts m (m.R.word [t]) = m.R.emb (if t ∈ ts then 1 else 0)
  ticks : ∀ ts {m : World} {x : m.R.Word}, .tick ∉ ts →
    x.raw = m.R.emb 0 → tally ts m x = m.R.emb 0
  read : ∀ ts {Γ : Ctx} {x : WFn Γ}, WNum Γ x →
    ∀ {A : ∀ m, Γ.X m → m.D → Prop},
    (∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num Δ v → Uniform.Pred Δ (fun m y => A m (r m y) (v m y))) →
    Uniform.Pred Γ (fun m y => A m y (tally ts m (x m y)))

end SIT.Sharp.Grammar
