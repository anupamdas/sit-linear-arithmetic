import Rank.PackFrame

/-!
# Closure under logical connectives and the original first-order binders
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout} {P Q : Sample}


open Frame

theorem FormulaFor.congr (p : FormulaFor P) (e : ∀ d σ, P d σ ↔ Q d σ) :
    FormulaFor Q :=
  let ⟨A,w,h⟩ := p
  ⟨A,w,fun _ _ => (h ..).trans (e ..)⟩

theorem FormulaFor.impl (p : FormulaFor P) (q : FormulaFor Q) :
    FormulaFor (fun d σ => P d σ → Q d σ) :=
  let ⟨A,a,u⟩ := p
  let ⟨B,wb,v⟩ := q
  ⟨.imp A B,⟨a,wb⟩,fun _ _ => imp_congr (u ..) (v ..)⟩

theorem FormulaFor.neg (p : FormulaFor P) : FormulaFor (fun d σ => ¬P d σ) :=
  let ⟨A,a,u⟩ := p
  ⟨.neg A,a,fun _ _ => not_congr (u ..)⟩

theorem FormulaFor.conj (p : FormulaFor P) (q : FormulaFor Q) :
    FormulaFor (fun d σ => P d σ ∧ Q d σ) :=
  let ⟨A,a,u⟩ := p
  let ⟨B,wb,v⟩ := q
  ⟨Form.conj A B,⟨a,wb⟩,fun _ _ => (Str.sat_conj ..).trans (and_congr (u ..) (v ..))⟩

theorem FormulaFor.disj (p : FormulaFor P) (q : FormulaFor Q) :
    FormulaFor (fun d σ => P d σ ∨ Q d σ) :=
  (p.neg.impl q).congr fun _ _ => Classical.or_iff_not_imp_left.symm

theorem FormulaFor.all (j : ℕ) (p : FormulaFor P) :
    FormulaFor (fun d σ => ∀ v, P d (set σ j v)) :=
  let ⟨A,a,u⟩ := p
  ⟨.all j A,a,fun _ _ => forall_congr' (fun _ => u ..)⟩

theorem FormulaFor.ex (j : ℕ) (p : FormulaFor P) :
    FormulaFor (fun d σ => ∃ v, P d (set σ j v)) :=
  (p.neg.all j).neg.congr (by simp)

variable {B : Frame} {U : Condition (.pair Γ B)}

def Single (B : Frame) (n : ∀ d : Outside, Y d → B.Args (outer d)) :=
  ∀ j, B.placed (j+1) (fun d σ => n d (σ j))

theorem singleTape : Single .tape (fun _ y => y) := fun j => ⟨j,Nat.lt_succ_self _,fun _ _ => rfl⟩
theorem singleIndex : Single .index (fun _ y => y) := fun j => ⟨j,Nat.lt_succ_self _,fun _ _ => rfl⟩

theorem Reads.bind {f : ∀ m : Engine, m.X → B.Args m}
    (a : Single B (fun d => f (outer d))) (p : Reads _ U) :
    Reads Γ (fun m x => ∀ y, U m (x,f m y)) := by
  intro k e l
  have w : placed (k+1) (.pair Γ B) (fun d σ => (e d σ,f _ (σ k))) :=
    ⟨later l (Nat.le_succ _),a k⟩
  apply ((p w).all k).congr
  intro d σ
  simp only [fixed l le_rfl,set_self]
  rfl

theorem Reads.choose {f : ∀ m : Engine, m.X → B.Args m}
    (a : Single B (fun d => f (outer d))) (p : Reads _ U) :
    Reads Γ (fun m x => ∃ y, U m (x,f m y)) := by
  intro k e l
  have w : placed (k+1) (.pair Γ B) (fun d σ => (e d σ,f _ (σ k))) :=
    ⟨later l (Nat.le_succ _),a k⟩
  apply ((p w).ex k).congr
  intro d σ
  simp only [fixed l le_rfl,set_self]
  rfl


end
end Rank.Gap.Check

