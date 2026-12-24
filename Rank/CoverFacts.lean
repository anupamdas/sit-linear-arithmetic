import Rank.LengthFacts

/-!
# Proving all cases in a short interval
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {A B : Form m.X} {F G : m.X → Fact m} {r' t' g : m.X → m.X}


open Sharp.Recast
abbrev Property (m : Engine) := ∀ d : Outside, (m.X → Y d) → Y d → Prop
abbrev Visible (s : m.X) (U : Property m) :=
  Display s (fun _ d τ σ => U d τ (σ 0))
variable {U : Property m}

theorem Visible.segment (e : Visible s U) :
    Sentence s (fun i d τ => ∀ x, x ≤ τ i → U d τ x) := by
  have l := (identity s).bind 1 (Display.basic (A := .atom (.le 0 1)) trivial)
  apply (Display.all 0 (l.imp e)).congr
  intro i _ d τ σ
  apply forall_congr'
  intro x
  rfl

theorem Can.cover (h : Large s) (t : Tiny s n) (e : Visible s U)
    (a : ∀ i, i≤n → Can s (fun d τ => U d τ (τ i))) :
    Can s (fun d τ => ∀ x, x ≤ τ n → U d τ x) := by
  apply Can.steps h t e.segment
  · apply Can.both h (Can.zero h) (a 0 (nn _))
    intro d τ e u x l
    rwa [le_antisymm l (e.symm ▸ nn x)]
  intro i l
  apply Can.both h (Can.succ h (t.fits.mono l.le)) (a (i+1) (step l))
  intro d τ k r u x v
  rcases le_or_gt x (τ i) with w | w
  · exact u x w
  rwa [le_antisymm v (k.symm ▸ step w)]

theorem Can.same (h : Large s) (f : Fits s x) (g : Fits s y) :
    Can s (fun _ τ => τ x = τ y ↔ x=y) := by
  rcases lt_trichotomy x y with e | rfl | e
  · exact (Can.lt h g e).map fun _ _ t => iff_of_false t.ne e.ne
  · exact Can.fixed h (fun _ _ => iff_of_true rfl rfl)
  · exact (Can.lt h f e).map fun _ _ t => iff_of_false t.ne' e.ne'

theorem Can.order (h : Large s) (f : Fits s x) (g : Fits s y) :
    Can s (fun _ τ => τ x ≤ τ y ↔ x≤y) := by
  rcases le_or_gt x y with e|e
  · exact (Can.le h g e).map fun _ _ t => iff_of_true t e
  · exact (Can.lt h f e).map fun _ _ t => iff_of_false t e

theorem Can.nat (h : Large s) (j : ℕ) :
    Can s (fun _ τ => τ (j:m.X) = j) := by
  induction j with
  | zero => simpa only [Nat.cast_zero] using Can.zero h
  | succ j ih =>
    apply Can.both h ih (Can.succ h (tiny_nat h j).fits)
    intro d τ e u
    rw [Nat.cast_succ,Nat.cast_succ,u,e]


end
end Rank.Gap

