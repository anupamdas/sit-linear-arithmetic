import Rank.BoundDisplay

/-!
# Proofs of term values and both signs of bounded quantifiers
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {A B : Form m.X} {ρ : Val m.X} {α : Formula} {c : Term} {l : ℕ}


theorem Can.eval (h : Large s) (a : Inside s ρ) (c : Term) :
    Can s (fun d τ => τ (m.R.eval ρ c) = d.O.eval (τ ∘ ρ) c) := by
  induction c with
  | var i => exact Can.fixed h (fun _ _ => rfl)
  | zero => exact Can.zero h
  | one => exact Can.one h
  | succ r ih =>
    apply Can.both h (Can.succ h (a.eval h r)) ih
    intro d τ e f
    exact e.trans (congrArg d.O.succ f)
  | len r ih =>
    apply Can.both h (Can.len h (a.eval h r)) ih
    intro d τ e f
    exact e.trans (congrArg d.O.len f)
  | half r ih =>
    apply Can.both h (Can.half h (a.eval h r)) ih
    intro d τ e f
    exact e.trans (congrArg d.O.half f)
  | add r t u v =>
    apply Can.both h (Can.add h (a.eval h r) (a.eval h t)) (u.join h v)
    intro d τ e f
    exact e.trans (congr (congrArg d.O.add f.1) f.2)
  | mul r t u v =>
    apply Can.both h (Can.mul h (a.eval h r) (a.eval h t)) (u.join h v)
    intro d τ e f
    exact e.trans (congr (congrArg d.O.mul f.1) f.2)
  | msp r t u v =>
    apply Can.both h (Can.msp h (a.eval h r) (a.eval h t)) (u.join h v)
    intro d τ e f
    exact e.trans (congr (congrArg d.O.msp f.1) f.2)

variable {U : Property m} {P : m.X → Prop}

theorem Can.universal (h : Large s) (a : Tiny s n) (e : Visible s U)
    (q : ∀ x, x ≤ n → Can s (fun d τ => U d τ (τ x) ↔ P x)) :
    Can s (fun d τ => (∀ x, x ≤ τ n → U d τ x) ↔ ∀ x, x ≤ n → P x) := by
  by_cases g : ∀ x, x ≤ n → P x
  · exact (Can.cover h a e (fun i l => (q i l).map fun _ _ b => b.mpr (g i l))).map
      fun _ _ k => iff_of_true k g
  have b : ∃ x, x ≤ n ∧ ¬P x := by simpa using g
  obtain ⟨x,hx,z⟩ := b
  exact Can.both h (q x hx) (Can.le h a.fits hx) fun _ _ v u =>
    iff_of_false (fun r => z (v.mp (r _ u))) g

theorem Can.existential (h : Large s) (a : Tiny s n) (e : Visible s U)
    (q : ∀ x, x ≤ n → Can s (fun d τ => U d τ (τ x) ↔ P x)) :
    Can s (fun d τ => (∃ x, x ≤ τ n ∧ U d τ x) ↔ ∃ x, x ≤ n ∧ P x) := by
  have l : Visible s (fun d τ x => ¬U d τ x) := Display.negate e
  exact (Can.universal (P := fun x => ¬P x) h a l (fun i f =>
    (q i f).map fun _ _ b => not_congr b)).map fun _ _ b => by simpa using not_congr b


end
end Rank.Gap

