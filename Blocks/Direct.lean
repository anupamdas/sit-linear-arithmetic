import Blocks.CorrProof

/-!
# Direct interpretation of the printed proof test

All bounds on auxiliary data are explicit. The only variables supplied
by a proof witness are its printed integer and the finitely many tape
integers. The sharp part has exactly the direct reading proved below.
-/
namespace Blocks.Parser
open SIT SIT.FragBuss SIT.Semantics SIT.FragLengthGraph SIT.FragPresentation
variable {D : Type} {R : Ops D} (U : Theory)

theorem initial (R : Ops D) (σ : Val D) :
    (Scope.mk (U.count+2) σ : Scope R).Block (onVars U) (onValues U R σ) := by
  have v (i : Nat) (hi : i < U.count+2) :
      (Scope.mk (U.count+2) σ : Scope R).Num (.var i) (σ i) := by
    refine ⟨?_,rfl⟩
    intro j hj
    change U.count+2 ≤ j at hj
    simp [Term.omits,show j ≠ i by omega]
  refine ⟨v 0 (by omega),v 1 (by omega),?_⟩
  intro i
  by_cases h : i < U.count
  · simp only [onVars,onValues,if_pos h]
    exact v (i+2) (by omega)
  · simp only [onVars,onValues,if_neg h]
    exact Scope.zero _

theorem matrix (R : Ops D) (σ : Val D) :
    R.sat σ (checker U).matrix ↔ (onValues U R σ).proof U :=
  Scope.proof (initial U R σ) U

def Accepts (R : Ops D) (p a : D) (σ : Val D) :=
  Varies R (pair p a) σ U.count ∧ (onValues U R σ).proof U

theorem checks (R : Ops D) (p a : D) (σ : Val D) :
    (checker U).Checks R p a σ ↔ Accepts U R p a σ :=
  and_congr Iff.rfl (matrix U R σ)

theorem functional_iff (R : Ops D) (p a : D) :
    R.sat (pair p a) (functional U) ↔ ∃ σ, Accepts U R p a σ :=
  (checker U).tests.trans (exists_congr (checks U R p a))

theorem printed_iff (m : World) (σ : Val m.D) :
    m.M.sat σ (printed U).check ↔ ∃ τ, Accepts U m.O (σ 3) (σ 2) τ :=
  ((reads U) m σ).trans (functional_iff U _ _ _)

theorem box_iff (m : World) (a : Fm) (σ : Val m.D) :
    m.M.sat σ (box U a) ↔ ∃ p τ, Accepts U m.O p (m.std.emb (Words.code a)) τ :=
  ((reads U).box m a σ).trans (exists_congr (fun p => functional_iff U _ p _))

theorem box_in_domain (W : Domain R) (b : R.Basic) (h : Means W.ops lengthF)
    (l : W.Lengths) (a : Fm) (σ : Val W.El) :
    W.ops.graphs.sat σ (box U a) ↔ ∃ p τ, W.mem p ∧ (∀ i, W.mem (τ i)) ∧
      Accepts U R p ((Ground.canon b).emb (Words.code a)) τ := by
  rw [show box U a = B (printed U) a from rfl, W.box_iff (s := checker U) b h l (reads U)]
  simp only [checks]

end Blocks.Parser

