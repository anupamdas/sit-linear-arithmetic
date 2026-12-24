import Rank.CheckCore

/-!
# Arithmetic representation, transfer, and the size of numerical proofs
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout} {f g : Expression Γ} {P Q : Condition Γ}


/-- The arithmetic term has a graph, restricts to the initial segment,
and has certified numerical values at every allowed input. -/
structure Value (Γ : Frame) (f : Expression Γ) : Prop where
  graph : Produces Γ f
  restrict : ∀ d x, up d (f (base d) x) = f (outer d) (Γ.map (up d) x)
  fits : ∀ {m : Engine} [Engine.Wide m] {s : m.X} {x}, Large s →
    Γ.within s x → Fits s (f m x)
  quote : ∀ {m : Engine} [Engine.Wide m] {s : m.X} {x}, Large s →
    Γ.within s x →
      Can s (fun d τ => τ (f m x) = f (outer d) (Γ.map τ x))

structure Range (Γ : Frame) (f : Expression Γ) : Prop extends Value Γ f where
  tiny : ∀ {m : Engine} [Engine.Wide m] {s : m.X} {x}, Large s →
    Γ.within s x → Tiny s (f m x)

/-- Only the positive direction is required for large existential data. -/
structure Positive (Γ : Frame) (P : Condition Γ) : Prop where
  defines : Reads Γ P
  absolute : ∀ d x, P (base d) x ↔ P (outer d) (Γ.map (up d) x)
  accept : ∀ {m : Engine} [Engine.Wide m] {s : m.X} {x}, Large s →
    Γ.within s x → P m x →
      Can s (fun d τ => P (outer d) (Γ.map τ x))

structure Signed (Γ : Frame) (P : Condition Γ) : Prop where
  defines : Reads Γ P
  absolute : ∀ d x, P (base d) x ↔ P (outer d) (Γ.map (up d) x)
  sign : ∀ {m : Engine} [Engine.Wide m] {s : m.X} {x}, Large s →
    Γ.within s x →
      Can s (fun d τ => P (outer d) (Γ.map τ x) ↔ P m x)

theorem Signed.pro {P : Condition Γ} (a : Signed Γ P) : Positive Γ P :=
  ⟨a.defines,a.absolute,fun h e p => (a.sign h e).map fun _ _ v => v.mpr p⟩

theorem Signed.neg (a : Signed Γ P) : Signed Γ (fun m x => ¬P m x) :=
  ⟨fun e => (a.defines e).neg,fun d x => not_congr (a.absolute d x),
    fun h e => (a.sign h e).map fun _ _ => not_congr⟩

theorem Signed.and (a : Signed Γ P) (b : Signed Γ Q) :
    Signed Γ (fun m x => P m x ∧ Q m x) :=
  ⟨fun e => (a.defines e).conj (b.defines e),fun d x => and_congr (a.absolute d x) (b.absolute d x),
    fun h e => Can.both h (a.sign h e) (b.sign h e) fun _ _ => and_congr⟩

theorem Signed.or (a : Signed Γ P) (b : Signed Γ Q) :
    Signed Γ (fun m x => P m x ∨ Q m x) :=
  ⟨fun e => (a.defines e).disj (b.defines e),fun d x => or_congr (a.absolute d x) (b.absolute d x),
    fun h e => Can.both h (a.sign h e) (b.sign h e) fun _ _ => or_congr⟩

theorem Signed.imp (a : Signed Γ P) (b : Signed Γ Q) :
    Signed Γ (fun m x => P m x → Q m x) :=
  ⟨fun e => (a.defines e).impl (b.defines e),fun d x => imp_congr (a.absolute d x) (b.absolute d x),
    fun h e => Can.both h (a.sign h e) (b.sign h e) fun _ _ => imp_congr⟩


end
end Rank.Gap.Check

