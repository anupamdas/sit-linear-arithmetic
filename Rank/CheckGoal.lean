import Rank.CheckBound

/-!
# A short-proof search with a variable body and two numerical parameters
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout} {f g : Expression Γ} {P Q : Condition Γ}


def firstHeader : List Tok := [.all] ++ varWord 0 ++ [.imp]
def secondHeader : List Tok := [.all] ++ varWord 1 ++ [.imp,.all] ++
  varWord 0 ++ [.imp] ++ word (Form.eq 0 1)

/-- The two printed singleton arguments precede the unshared body. -/
def goalCode (e a b : m.X) :=
  concatenate (pack firstHeader) (concatenate a
    (concatenate (pack secondHeader) (concatenate b e)))

def checked (e n p : m.X) :=
  ∃ a, m.R.len a ≤ spanWidth e ∧ spellsNumber e a ∧
  ∃ b, m.R.len b ≤ spanWidth n ∧ spellsNumber n b ∧
    provesAt p (goalCode e a b)

def found (e n : m.X) :=
  ∃ p, m.R.len (m.R.len p) ≤ n ∧ checked e n p

theorem Value.goalCode {r : Expression Γ} (a : Value Γ f) (b : Value Γ g) (c : Value Γ r) :
    Value Γ (fun m x => Check.goalCode (f m x) (g m x) (r m x)) :=
  (numeral Γ (pack firstHeader)).toValue.concatenate
    (b.concatenate ((numeral Γ (pack secondHeader)).toValue.concatenate (c.concatenate a)))

theorem Range.checked {r : Expression Γ} (a : Range Γ f) (b : Range Γ g) (c : Value Γ r) :
    Positive Γ (fun m x => Check.checked (f m x) (g m x) (r m x)) := by
  have i := a.pull .tape
  have j := b.pull .tape
  have t := c.pull .tape
  have x := Value.last (Γ := Γ)
  have y := Value.last (Γ := Γ.pair .tape)
  apply a.span.storage
  apply (i.spells x).and
  apply j.span.storage
  exact ((j.pull .tape).spells y).and ((t.pull .tape).provesAt
    ((i.toValue.pull .tape).goalCode (x.pull .tape) y))

abbrev dual := Frame.pair .index .index
abbrev inspect : ∀ m : Engine, dual.Args m → m.X → Prop :=
  fun _ x p => checked x.1 x.2 p

theorem inspection : Positive _ (given inspect) :=
  Range.checked ((index.atSlots (here dual).left).pull .tape)
    ((index.atSlots (here dual).right).pull .tape) Value.last

theorem found_reads : Reads dual (fun _ x => found x.1 x.2) :=
  large_reads (U := inspect) Range.last.toValue inspection

theorem found_absolute (d : Outside) (e n : (base d).X) :
    found e n ↔ found (up d e) (up d n) :=
  large_absolute (U := inspect) Range.last.toValue inspection d (e,n)

theorem found_accept [Engine.Wide m] {e n : m.X} (h : Large n) (t : Tiny n e)
    (p : found e n) : Can n (fun _ τ => found (τ e) (τ n)) :=
  large_accept (U := inspect) Range.last.toValue inspection h (x := (e,n))
    ⟨t,tiny_scale h⟩ (self_linear n) p


end
end Rank.Gap.Check

