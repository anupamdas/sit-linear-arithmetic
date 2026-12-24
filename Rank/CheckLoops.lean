import Rank.CheckLogic

/-!
# Interval verification with nested numerical parameters
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout} {f g : Expression Γ} {P Q : Condition Γ} {U : ∀ m : Engine, Γ.Args m → m.X → Prop}


abbrev loop (U : ∀ m : Engine, Γ.Args m → m.X → Prop) : Condition (Γ.pair .index) :=
  fun m x => U m x.1 x.2

abbrev given (U : ∀ m : Engine, Γ.Args m → m.X → Prop) : Condition (Γ.pair .tape) :=
  fun m x => U m x.1 x.2

theorem Range.bounded (a : Range Γ f) :
    Signed (Γ.pair .index) (loop (fun m x y => y ≤ f m x)) :=
  ((index.atSlots (here (Γ.pair .index)).right).toValue.le (a.toValue.pull .index))

theorem absolute_all (a : Value Γ f)
    (p : ∀ d x, loop U (base d) x ↔ loop U (outer d) ((Γ.pair .index).map (up d) x)) (d x) :
    (∀ y, y ≤ f (base d) x → U (base d) x y) ↔
    ∀ y, y ≤ f (outer d) (Γ.map (up d) x) → U (outer d) (Γ.map (up d) x) y := by
  rw [← a.restrict]
  refine ⟨?_,fun b y t => (p d (x,y)).mpr (b (up d y) t)⟩
  intro b y t
  obtain ⟨z,rfl⟩ := up_below t
  exact (p d (x,z)).mp (b z t)

theorem Range.all (a : Range Γ f) (p : Positive _ (loop U)) :
    Positive Γ (fun m x => ∀ y, y ≤ f m x → U m x y) where
  defines := Reads.bind (B := .index) (U := loop (Γ := Γ) (fun m x y => y ≤ f m x → U m x y))
    (f := fun _ y => y) singleIndex (p.when a.bounded).defines
  absolute := absolute_all a.toValue p.absolute
  accept := by
    intro m _ s x h e u
    have v : Visible s (fun d τ y => U (outer d) (Γ.map τ x) y) := Reads.visible p.defines e
    have z := a.tiny h e
    apply Can.both h (a.quote h e) (Can.cover h z v (fun i l =>
      p.accept (x := (x,i)) h ⟨e,z.mono l⟩ (u i l)))
    intro d τ k t
    rwa [← k]

theorem Range.allSigned (a : Range Γ f) (p : Signed _ (loop U)) :
    Signed Γ (fun m x => ∀ y, y ≤ f m x → U m x y) where
  defines := (a.all p.pro).defines
  absolute := absolute_all a.toValue p.absolute
  sign := by
    intro m _ s x h e
    have v : Visible s (fun d τ y => U (outer d) (Γ.map τ x) y) := Reads.visible p.defines e
    have z := a.tiny h e
    apply Can.both h (a.quote h e) (Can.universal (P := U m x) h z v (fun i l =>
      p.sign (x := (x,i)) h ⟨e,z.mono l⟩))
    intro d τ k t
    rwa [← k]

theorem Range.existsSigned (a : Range Γ f) (p : Signed _ (loop U)) :
    Signed Γ (fun m x => ∃ y, y ≤ f m x ∧ U m x y) :=
  (a.allSigned (U := fun m x y => ¬U m x y) p.neg).neg.congr (by simp)


end
end Rank.Gap.Check

