import Rank.CheckWords

/-!
# The arithmetic graph for the exact binary formula spelling of the diagonal parameters
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout} {f g : Expression Γ} {P Q : Condition Γ} {U : ∀ m : Engine, Γ.Args m → m.X → Prop}


/-- Each field is the literal code of a unary singleton formula. -/
def recurrence (z w i : m.X) :=
  (i=0 → entry z w i = code (.atom (.zero 0))) ∧
  (i≠0 →
    (i=2*m.R.half i →
      entry z w i = concatenate (pack (front false)) (entry z w (m.R.half i))) ∧
    (i≠2*m.R.half i →
      entry z w i = concatenate (pack (front true)) (entry z w (m.R.half i))))

def runs (z n : m.X) := ∀ i, i ≤ n → recurrence z (spanWidth n) i

def spellsNumber (n b : m.X) := ∃ z, m.R.len z ≤ (n+1)*spanWidth n ∧
  runs z n ∧ entry z (spanWidth n) n = b

theorem Range.span (a : Range Γ f) :
    Range Γ (fun m x => spanWidth (f m x)) := by
  unfold spanWidth maximum
  have l := a.toValue.len
  gap_check

theorem Range.recurrence {u : Expression Γ} (a : Value Γ f) (b : Range Γ g) (c : Range Γ u) :
    Signed Γ (fun m x => Check.recurrence (f m x) (g m x) (u m x)) := by
  have t := a.entry b.toValue c.toValue
  have v := a.entry b.toValue c.half.toValue
  have l := ((numeral Γ (pack (front false))).toValue.concatenate v)
  have r := ((numeral Γ (pack (front true))).toValue.concatenate v)
  have y := (numeral Γ (code (.atom (.zero 0)))).toValue
  have i := c.toValue
  have e := i.eq ((numeral Γ 2).toValue.mul i.half)
  have h := i.eq zeroValue
  exact (h.imp (t.eq y)).and (h.neg.imp ((e.imp (t.eq l)).and (e.neg.imp (t.eq r))))

theorem Range.runs (a : Value Γ f) (b : Range Γ g) :
    Signed Γ (fun m x => Check.runs (f m x) (g m x)) :=
  b.allSigned (U := fun m x i => Check.recurrence (f m x) (spanWidth (g m x)) i)
    (Range.recurrence (a.pull .index) (b.span.pull .index) Range.last)

theorem Range.spells (a : Range Γ f) (b : Value Γ g) :
    Positive Γ (fun m x => spellsNumber (f m x) (g m x)) := by
  let z := Value.last (Γ := Γ)
  have r := a.pull .tape
  have u := b.pull .tape
  have q := Range.runs z r
  have d := (z.entry r.span.toValue r.toValue).eq u
  exact ((a.add (Range.one Γ)).mul a.span).storage (U := fun _ x v =>
    Check.runs v (f _ x) ∧ entry v (spanWidth (f _ x)) (f _ x) = g _ x) (q.and d).pro


end
end Rank.Gap.Check

