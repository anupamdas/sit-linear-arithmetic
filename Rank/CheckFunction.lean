import Rank.CheckRules

/-!
# Reading a binary boundary only up to an available length
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout} {f g : Expression Γ} {P Q : Condition Γ} {U : ∀ m : Engine, Γ.Args m → m.X → Prop}


theorem Value.by_graph (f : Expression Γ)
    (g : ∀ {m : Engine} [Engine.Wide m] {s : m.X} {x}, Large s → Γ.within s x → Fits s (f m x))
    (a : Positive _ (given (Γ := Γ) (fun m x y => y = f m x))) :
    Value Γ f where
  graph := by
    intro k e l j _ r
    have u : Frame.placed k (.pair Γ .tape) (fun d σ => (e d σ,σ j)) :=
      ⟨l,j,r,fun _ _ => rfl⟩
    exact a.defines u
  restrict d x := (a.absolute d (x,f _ x)).mp rfl
  fits := g
  quote h e := a.accept (x := (_,f _ _)) h ⟨e,g h e⟩ rfl

def maxLow (z w : m.X) := (edge_exists ((length_small z).mono
  (cutSub_le (m.R.len z) (cutSub (m.R.len z) w)))).choose

theorem maxLow_iff (z w t : m.X) :
    t=maxLow z w ↔
      m.R.len t = cutSub (m.R.len z) (cutSub (m.R.len z) w) ∧
      m.R.len (t+1) = cutSub (m.R.len z) (cutSub (m.R.len z) w)+1 := by
  have b : m.lang.boundary (cutSub (m.R.len z) (cutSub (m.R.len z) w)) (maxLow z w) :=
    (edge_exists ((length_small z).mono (cutSub_le (m.R.len z) (cutSub (m.R.len z) w)))).choose_spec
  exact ⟨fun e => by rw [e]; exact (edge ..).mp b,fun e => edge_unique ((edge ..).mpr e) b⟩

theorem maxLow_base [Engine.Wide m] {w z : m.X} (b : w ≤ m.R.len z) :
    maxLow z w = last2 w := by
  have e := (maxLow_iff z w _).mp rfl
  have g := cutSub_of_le b
  have t := cutSub_of_le (cutSub_le (m.R.len z) w)
  rw [show cutSub (m.R.len z) (cutSub (m.R.len z) w) = w by counting] at e
  exact ((last2_spec ..).mpr ((edge ..).mpr e)).symm

theorem Value.maxLow (a : Value Γ f) (b : Value Γ g) :
    Value Γ (fun m x => Check.maxLow (f m x) (g m x)) := by
  apply Value.by_graph
  · intro m _ s x h e
    exact Tiny.mono (a.fits h e)
      (((maxLow_iff _ _ _).mp rfl).1.le.trans (cutSub_le ..))
  have z := tape.atSlots (here (Γ.pair .tape)).right
  have u := (a.pull .tape).len.toValue
  have k := u.sub (u.sub (b.pull .tape))
  have c := (Range.one (Γ.pair .tape)).toValue
  exact ((z.len.toValue.eq k).and ((z.add c).len.toValue.eq (k.add c))).pro.congr
    (fun _ _ => (maxLow_iff ..).symm)


end
end Rank.Gap.Check

