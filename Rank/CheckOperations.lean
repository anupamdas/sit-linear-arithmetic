import Rank.CheckProjections

/-!
# Composition with the operations of the smash-free language
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout} {f g : Expression Γ} {P Q : Condition Γ}


theorem Value.add (a : Value Γ f) (b : Value Γ g) : Value Γ (fun m x => f m x + g m x) where
  graph := Produces.add a.graph b.graph
  restrict d x := congr (congrArg (· + ·) (a.restrict d x)) (b.restrict d x)
  fits h e := (a.fits h e).add (b.fits h e) h
  quote h e := Can.both h (Can.add h (a.fits h e) (b.fits h e)) ((a.quote h e).join h (b.quote h e))
    fun _ _ v t => by rw [v,t.1,t.2]

theorem Value.mul (a : Value Γ f) (b : Value Γ g) : Value Γ (fun m x => f m x * g m x) where
  graph := Produces.mul a.graph b.graph
  restrict d x := congr (congrArg (· * ·) (a.restrict d x)) (b.restrict d x)
  fits h e := (a.fits h e).mul (b.fits h e)
  quote h e := Can.both h (Can.mul h (a.fits h e) (b.fits h e)) ((a.quote h e).join h (b.quote h e))
    fun _ _ v t => by rw [v,t.1,t.2]

theorem Value.msp (a : Value Γ f) (b : Value Γ g) :
    Value Γ (fun m x => m.R.msp (f m x) (g m x)) where
  graph := Produces.msp a.graph b.graph
  restrict d x := congr (congrArg d.O.msp (a.restrict d x)) (b.restrict d x)
  fits {m} _ _ _ h e := (a.fits h e).mono (Blocks.Weak.msp_le m.basic ..)
  quote h e := Can.both h (Can.msp h (a.fits h e) (b.fits h e)) ((a.quote h e).join h (b.quote h e))
    fun _ _ v t => by rw [v,t.1,t.2]

theorem Value.len (a : Value Γ f) : Range Γ (fun m x => m.R.len (f m x)) where
  graph := Produces.len a.graph
  restrict d x := congrArg d.O.len (a.restrict d x)
  fits h e := (a.fits h e).mono (lle_self _)
  quote h e := Can.both h (Can.len h (a.fits h e)) (a.quote h e)
    fun _ _ v t => by rw [v,t]
  tiny h e := a.fits h e

theorem Value.half (a : Value Γ f) : Value Γ (fun m x => m.R.half (f m x)) where
  graph := Produces.half a.graph
  restrict d x := congrArg d.O.half (a.restrict d x)
  fits h e := (a.fits h e).mono (hle _)
  quote h e := Can.both h (Can.half h (a.fits h e)) (a.quote h e)
    fun _ _ v t => by rw [v,t]

theorem Range.add (a : Range Γ f) (b : Range Γ g) : Range Γ (fun m x => f m x + g m x) :=
  ⟨a.toValue.add b.toValue,fun h e => (a.tiny h e).add (b.tiny h e)⟩

theorem Range.mul (a : Range Γ f) (b : Range Γ g) : Range Γ (fun m x => f m x * g m x) :=
  ⟨a.toValue.mul b.toValue,fun h e => (a.tiny h e).mul (b.tiny h e)⟩

theorem Range.half (a : Range Γ f) : Range Γ (fun m x => m.R.half (f m x)) :=
  ⟨a.toValue.half,fun h e => (a.tiny h e).mono (hle _)⟩

theorem Range.msp (a : Range Γ f) (b : Value Γ g) :
    Range Γ (fun m x => m.R.msp (f m x) (g m x)) :=
  ⟨a.toValue.msp b,fun {m} _ _ _ h e => (a.tiny h e).mono (Blocks.Weak.msp_le m.basic ..)⟩


end
end Rank.Gap.Check

