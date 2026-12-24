import SIT.OrdinaryUniform
import SIT.NodeComplete
import SIT.AxiomComplete
import SIT.FunctionalMatrix

/-!
# The polynomial theorem for every expression of this structural algorithm

The stream relation is fixed. Only the final fixed proof has to change
when another relational formula expresses exactly this relation in every
model. The functional-language consequence below uses the project's
ordinary checker and a syntactically bounded matrix.
-/
namespace SIT.OrdinaryH.UniformResult
open UniformB Graph Fixed NodeLayout Arithmetic

theorem bound {t : Test} (h : Reads t labels) (A : Fm) :
    ∃ d, Provable base (replaySentence t A d) := by
  let k := max A.len (max 8 baseDepth)
  have hk : A.len ≤ k := Nat.le_max_left _ _
  have h8 : 8 ≤ k := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hb : baseDepth ≤ k := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  obtain ⟨W,hW,⟨C,hc⟩,⟨E,ha⟩,⟨G,hg⟩,⟨R,hr⟩⟩ :=
    families (NodeCert.complete k) (AxiomFrame.family h8 hb)
  exact SIT.WordReplay.sentence h anchors (joint hk hc ha hg hr)
    (Reduction.Presentation.basis.chain (reads.last_imp (describes hW A)) (same_box reads h A))

theorem functional (A : Fm) :
    ∃ d, Provable base (replaySentence checker A d) ∧
      (FunctionalBound.matrix A d).bounded = true ∧
      ∀ {D : Type} (R : Functional.Ops D), R.Discrete → R.Induction → ∀ σ : Semantics.Val D,
        R.sat σ (.all 3 (FunctionalBound.matrix A d)) := by
  obtain ⟨d,h⟩ := bound reads A
  exact ⟨d,h,FunctionalBound.matrix_bounded A d,FunctionalBound.transfer A d h⟩

end SIT.OrdinaryH.UniformResult
