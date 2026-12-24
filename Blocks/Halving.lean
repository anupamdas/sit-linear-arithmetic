import Blocks.Evaluation

/-!
# Polynomial induction in noninitial substructures

A counterexample at a fixed d propagates along the MSP chain. Successor
induction in the ambient model applies to a single sharp formula with
parameters. The step is needed only on the chain itself.
-/
namespace Blocks
open SIT SIT.Semantics SIT.FragBuss SIT.FragDef SIT.Sharp Blocks.Local

variable {D : Type} {R : Ops D} {a : Formula}

theorem cut_msp (h : R.Basic) {x i : D} (e : R.le (R.len x) i) :
    R.msp x i = R.zero :=
  (h.msp_iff _ _ _).mp (Or.inl ⟨⟨_,rfl,e⟩,rfl⟩)

theorem descent (h : R.Models 0) (ha : a.test 0 = true) (i : Nat) (σ : Val D)
    (d : D) (hz : R.sat (set σ i R.zero) a)
    (step : ∀ j, R.sat (set σ i (R.half (R.msp d j))) a →
                 R.sat (set σ i (R.msp d j)) a) : R.sat (set σ i d) a := by
  apply Classical.byContradiction
  intro bad
  let Γ := frame (arity a) σ
  let F : Γ.push.X → D → Prop :=
    fun x j => ¬ R.sat (set σ i (R.msp x.2 j)) a
  have hf : Pred R Γ.push.push (fun y => F y.1 y.2) := by
    have env := ((frame_env R (arity a) σ).lift Γ.ext).lift Γ.push.ext
    have arg := ((Num.last R Γ).lift Γ.push.ext).msp (Num.last R Γ.push)
    exact ((env.set i arg).test (a := a) (Nat.le_refl _) (test_length ha)).neg
  have init : F ((),d) R.zero := by
    change ¬ R.sat (set σ i (R.msp d R.zero)) a
    rw [h.msp_zero]
    exact bad
  have move : ∀ j, F ((),d) j → F ((),d) (R.succ j) := by
    intro j ne
    change ¬ R.sat (set σ i (R.msp d (R.succ j))) a
    rw [h.msp_succ]
    exact fun e => ne (step _ e)
  have g := Sharp.induct h (F := F) (Ctx.assign (in_frame _ σ) d) hf init move (R.len d)
  change ¬ R.sat (set σ i (R.msp d (R.len d))) a at g
  rw [cut_msp h.toBasic (h.discrete.refl _)] at g
  exact g hz

theorem polynomial_of_successor (h : R.Models 0) : PInduction R :=
  fun _ ha i σ hz step d => descent h ha i σ d hz (fun _ => step _)

theorem T_models_S (h : R.Models 0) : RelModels R.graphs :=
  (models_iff h.toBasic (Sharp.means_length h)).mpr (polynomial_of_successor h)

namespace Domain
variable (U : Domain R)

theorem shifted (h : R.Basic) (full : U.Lengths) (x : U.El) (j : D) :
    U.mem (R.msp x.val j) := by
  rcases h.discrete.total j (R.len x.val) with e|e
  · exact U.msp x.2 (full x.2 e)
  · rw [cut_msp h e]
    exact U.zero

theorem pind (h : R.Models 0) (full : U.Lengths) : PInduction U.ops := by
  intro a ha i σ hz step x
  have abs (y : U.El) :
      U.ops.sat (set σ i y) a ↔ R.sat (set (U.lift σ) i y.val) a := by
    rw [U.sharp full ha,U.lift_set]
  apply (abs x).mpr
  apply descent h ha i _ x.val ((abs _).mp hz)
  intro j g
  let y : U.El := ⟨_,U.shifted h.toBasic full x j⟩
  exact (abs y).mp (step y ((abs (U.ops.half y)).mpr g))

theorem printed (h : R.Models 0) (full : U.Lengths)
    (cert : FragPresentation.Means U.ops FragLengthGraph.lengthF) :
    RelModels U.ops.graphs :=
  (models_iff (U.basic h.toBasic) cert).mpr (U.pind h full)

end Domain
end Blocks

