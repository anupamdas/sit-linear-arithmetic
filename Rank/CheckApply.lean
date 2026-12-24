import Rank.CheckExist

/-!
# Rules for the variable and constant cases
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout} {f g : Expression Γ} {P Q : Condition Γ} {U : ∀ m : Engine, Γ.Args m → m.X → Prop}


theorem Value.left (a : Value Γ f) (Δ : Frame) :
    Value (.pair Γ Δ) (fun m x => f m x.1) := a.pull _

theorem Value.ofRange (a : Range Γ f) : Value Γ f := a.toValue

theorem Value.last : Value (.pair Γ .tape) (fun _ x => x.2) :=
  tape.atSlots (here _).right

theorem Range.last : Range (.pair Γ .index) (fun _ x => x.2) :=
  index.atSlots (here _).right

theorem Range.one (Γ : Frame) : Range Γ (fun _ _ => 1) := by
  simpa only [Nat.cast_one] using numeral Γ 1

theorem Range.zero (Γ : Frame) : Range Γ (fun _ _ => 0) := by
  simpa only [Nat.cast_zero] using numeral Γ 0

theorem Range.number (Γ : Frame) (n : ℕ) : Range Γ (fun m _ => (OfNat.ofNat (n+2):m.X)) := by
  simpa only [Nat.cast_ofNat] using numeral Γ (n+2)

theorem Positive.pre (a : Positive Γ P) :
    Positive (Γ.pair Δ) (fun m x => P m x.1) :=
  a.atSlots (here _).left

theorem Signed.pre (a : Signed Γ P) :
    Signed (Γ.pair Δ) (fun m x => P m x.1) :=
  a.atSlots (here _).left


end
end Rank.Gap.Check

