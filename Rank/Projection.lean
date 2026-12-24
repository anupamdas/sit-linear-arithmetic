import Rank.CoverFacts

/-!
# Free numerical parameters in a fixed bounded formula
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {A B : Form m.X}


open Blocks.Local Sharp.Recast

variable {D : Type} {R : Ops D} {ρ δ : Val D} {j k : ℕ}

omit [Engine.Wide m] in
theorem eval_project (r : Term) (e : ∀ i, i < slots r → ρ i = δ i) :
    R.eval ρ r = R.eval δ r := by
  induction r with
  | var i => exact e i (Nat.lt_succ_self _)
  | zero | one => rfl
  | len _ ih | half _ ih | succ _ ih => rw [Ops.eval,Ops.eval,ih e]
  | add a b u v | mul a b u v | msp a b u v =>
    simp only [slots] at e
    rw [Ops.eval,Ops.eval,u (fun i l => e _ (lt_of_lt_of_le l (le_max_left ..))),
      v (fun i l => e _ (lt_of_lt_of_le l (le_max_right ..)))]

omit [Engine.Wide m] in
theorem set_project (e : ∀ i, i < k → ρ i = δ i) (x : D) :
    ∀ i, i < k → set ρ j x i = set δ j x i := by
  intro i h
  simp only [Semantics.set,e i h]

omit [Engine.Wide m] in
theorem sat_project (r : Formula) (e : ∀ i, i < arity r → ρ i = δ i) :
    R.sat ρ r ↔ R.sat δ r := by
  induction r generalizing ρ δ with
  | eq a b | le a b =>
    simp only [arity] at e
    rw [Ops.sat,Ops.sat,eval_project a (fun i l => e _ (l.trans_le (le_max_left ..))),
      eval_project b (fun i l => e _ (l.trans_le (le_max_right ..)))]
  | neg _ ih => exact not_congr (ih e)
  | imp _ _ u v | iff _ _ u v =>
    simp only [arity] at e
    rw [Ops.sat,Ops.sat,u (fun i l => e _ (l.trans_le (le_max_left ..))),
      v (fun i l => e _ (l.trans_le (le_max_right ..)))]
  | all _ _ ih => exact forall_congr' (fun z => ih (set_project e z))
  | ex _ _ ih => exact exists_congr (fun z => ih (set_project e z))
  | ball j t _ ih | bex j t _ ih =>
    simp only [arity] at e
    rw [Ops.sat,Ops.sat]
    first | apply forall_congr' | apply exists_congr
    intro z
    rw [eval_project t (set_project (fun i l => e _ (l.trans_le (le_max_left ..))) z),
      ih (set_project (fun i l => e _ (l.trans_le (le_max_right ..))) z)]

def freeze (ρ : Val D) (k : ℕ) (σ : Val D) : Val D :=
  fun i => if 5 ≤ i ∧ i < k+5 then ρ (i-5) else σ i

variable {ρ' : Val m.X} {H : Open m}

theorem Display.freeze_in (a : ∀ j, Fits s (ρ' j)) (k : ℕ)
    (e : Display s (fun _ => H)) :
    Display s (fun _ d τ σ => H d τ (freeze (τ ∘ ρ') k σ)) := by
  induction k with
  | zero =>
    exact e.congr (by
      intro i _ d τ σ
      have u : freeze (τ ∘ ρ') 0 σ=σ := by
        funext j
        simp [freeze]
      rw [u])
  | succ k ih =>
    apply ((Light.fixed (a k)).bind (k+5) ih).congr
    intro i _ d τ σ
    have u : freeze (τ ∘ ρ') k (set σ (k+5) (τ (ρ' k))) = freeze (τ ∘ ρ') (k+1) σ := by
      funext j
      simp only [freeze,Semantics.set,Function.comp_apply]
      by_cases t : j=k+5
      · subst j
        simp
      split_ifs <;> first | rfl | omega
    rw [u]

theorem Display.negate {H : m.X → Open m} (e : Display s H) :
    Display s (fun i d τ σ => ¬ H i d τ σ) := by
  obtain ⟨p,h,a⟩ := e
  refine ⟨fun i => ng (p i),(WD.fixed _).cat h,?_⟩
  intro i t
  obtain ⟨A,k,v,z⟩ := a i t
  dsimp only; rw [← v]
  exact ⟨Form.neg A,k,rfl,fun d τ σ => not_congr (z ..)⟩


end
end Rank.Gap

