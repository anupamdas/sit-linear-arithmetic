import Rank.CheckOperations

/-!
# Equality, order and truncated subtraction
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout} {f g : Expression Γ} {P Q : Condition Γ}


theorem Value.eq (a : Value Γ f) (b : Value Γ g) :
    Signed Γ (fun m x => f m x = g m x) where
  defines := Produces.eq a.graph b.graph
  absolute d x := by rw [← a.restrict,← b.restrict,(up_inj d).eq_iff]
  sign h e := Can.both h (Can.same h (a.fits h e) (b.fits h e)) ((a.quote h e).join h (b.quote h e))
    fun _ _ v t => by rw [← t.1,← t.2]; exact v

theorem Value.le (a : Value Γ f) (b : Value Γ g) :
    Signed Γ (fun m x => f m x ≤ g m x) where
  defines := Produces.le a.graph b.graph
  absolute d x := by rw [← a.restrict,← b.restrict]; rfl
  sign h e := Can.both h (Can.order h (a.fits h e) (b.fits h e)) ((a.quote h e).join h (b.quote h e))
    fun _ _ v t => by rw [← t.1,← t.2]; exact v

theorem Value.lt (a : Value Γ f) (b : Value Γ g) :
    Signed Γ (fun m x => f m x < g m x) := (b.le a).neg

theorem Value.ne (a : Value Γ f) (b : Value Γ g) :
    Signed Γ (fun m x => f m x ≠ g m x) := (a.eq b).neg

theorem zeroValue : Value Γ (fun _ _ => 0) := by
  simpa only [Nat.cast_zero] using (numeral Γ 0).toValue

theorem Value.pull (Δ : Frame) (a : Value Γ f) :
    Value (.pair Γ Δ) (fun m x => f m x.1) :=
  a.atSlots (here (Γ.pair Δ)).left

theorem Range.pull (Δ : Frame) (a : Range Γ f) :
    Range (.pair Γ Δ) (fun m x => f m x.1) :=
  a.atSlots (here (Γ.pair Δ)).left

theorem Value.sub (a : Value Γ f) (b : Value Γ g) :
    Value Γ (fun m x => cutSub (f m x) (g m x)) where
  graph := by
    intro k e y j l r
    have z := tape.atSlots (here (Γ.pair .tape)).right
    have i := a.pull .tape
    have t := b.pull .tape
    have p := ((t.add z).eq i).or ((i.lt t).and (z.eq zeroValue))
    have u : Frame.placed k (.pair Γ .tape) (fun d σ => (e d σ,σ j)) :=
      ⟨y,j,r,fun _ _ => rfl⟩
    exact (p.defines u).congr fun _ _ => ((cutSub_spec ..).symm.trans eq_comm)
  restrict d x := by rw [up_sub,a.restrict,b.restrict]
  fits h e := (a.fits h e).mono (cutSub_le ..)
  quote h e := Can.both h (Can.sub h (a.fits h e) (b.fits h e)) ((a.quote h e).join h (b.quote h e))
    fun _ _ v t => by rw [v,t.1,t.2]

theorem Range.sub (a : Range Γ f) (b : Value Γ g) :
    Range Γ (fun m x => cutSub (f m x) (g m x)) :=
  ⟨a.toValue.sub b,fun h e => (a.tiny h e).mono (cutSub_le ..)⟩


end
end Rank.Gap.Check

