import Rank.CheckSpec

/-!
# Products of parameters and their projections
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout} {f g : Expression Γ} {P Q : Condition Γ}


abbrev Sub (Γ Δ : Frame) := ∀ m : Engine, Γ.Args m → Δ.Args m

structure Slots (Γ Δ : Frame) (p : Sub Γ Δ) : Prop where
  layout : ∀ {k} {e : Γ.Layout}, Γ.placed k e →
    Δ.placed k (fun d σ => p (outer d) (e d σ))
  comm : ∀ {m n : Engine} (f : m.X → n.X) x, Δ.map f (p m x) = p n (Γ.map f x)
  fits : ∀ {m : Engine} {s : m.X} {x}, Γ.within s x → Δ.within s (p m x)

variable {p : Sub Γ Δ}

theorem here (Γ : Frame) : Slots Γ Γ (fun _ => id) :=
  ⟨fun e => e,fun _ _ => rfl,fun e => e⟩

theorem Slots.left {p : Sub Γ (.pair Δ Ξ)} (a : Slots _ _ p) :
    Slots Γ Δ (fun m x => (p m x).1) :=
  ⟨fun e => (a.layout e).1,fun f x => congrArg Prod.fst (a.comm f x),fun e => (a.fits e).1⟩

theorem Slots.right {p : Sub Γ (.pair Δ Ξ)} (a : Slots _ _ p) :
    Slots Γ Ξ (fun m x => (p m x).2) :=
  ⟨fun e => (a.layout e).2,fun f x => congrArg Prod.snd (a.comm f x),fun e => (a.fits e).2⟩

theorem Slots.pair {q : Sub Γ Ξ} (a : Slots _ _ p) (b : Slots _ _ q) :
    Slots Γ (.pair Δ Ξ) (fun m x => (p m x,q m x)) :=
  ⟨fun e => ⟨a.layout e,b.layout e⟩,fun f x => Prod.ext (a.comm f x) (b.comm f x),
    fun e => ⟨a.fits e,b.fits e⟩⟩

theorem Value.atSlots {f : Expression Δ} (a : Value Δ f) (t : Slots _ _ p) :
    Value Γ (fun m x => f m (p m x)) where
  graph l := a.graph (t.layout l)
  restrict d x := by rw [a.restrict,t.comm]
  fits h e := a.fits h (t.fits e)
  quote h e := (a.quote h (t.fits e)).map fun d τ v => by rwa [t.comm] at v

theorem Range.atSlots {f : Expression Δ} (a : Range Δ f) (t : Slots _ _ p) :
    Range Γ (fun m x => f m (p m x)) :=
  ⟨a.toValue.atSlots t,fun h e => a.tiny h (t.fits e)⟩

theorem Positive.atSlots {P : Condition Δ} (a : Positive Δ P) (t : Slots _ _ p) :
    Positive Γ (fun m x => P m (p m x)) where
  defines l := a.defines (t.layout l)
  absolute d x := by rw [a.absolute,t.comm]
  accept h e r := (a.accept h (t.fits e) r).map fun d τ v => by rwa [t.comm] at v

theorem Signed.atSlots {P : Condition Δ} (a : Signed Δ P) (t : Slots _ _ p) :
    Signed Γ (fun m x => P m (p m x)) where
  defines l := a.defines (t.layout l)
  absolute d x := by rw [a.absolute,t.comm]
  sign h e := (a.sign h (t.fits e)).map fun d τ v => by rwa [t.comm] at v

theorem tape : Value .tape (fun _ x => x) where
  graph := by
    rintro k e ⟨j,_,u⟩ i _ _
    exact (FormulaFor.equality i j).congr fun d σ => by rw [u]
  restrict _ _ := rfl
  fits _ e := e
  quote h _ := Can.fixed h (fun _ _ => rfl)

theorem index : Range .index (fun _ x => x) where
  graph := by
    rintro k e ⟨j,_,u⟩ i _ _
    exact (FormulaFor.equality i j).congr fun d σ => by rw [u]
  restrict _ _ := rfl
  fits _ e := Tiny.fits e
  quote h _ := Can.fixed h (fun _ _ => rfl)
  tiny _ e := e

theorem numeral (Γ : Frame) (n : ℕ) : Range Γ (fun m _ => (n:m.X)) where
  graph := Produces.nat n
  restrict d _ := up_nat d n
  fits h _ := (tiny_nat h n).fits
  quote h _ := Can.nat h n
  tiny h _ := tiny_nat h n


end
end Rank.Gap.Check

