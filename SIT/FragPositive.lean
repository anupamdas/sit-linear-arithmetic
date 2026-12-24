import SIT.FragUGraph
import SIT.FragModalGuarded
import SIT.FragNat
import SIT.Formulation

/-!
# The positive levels with their own ordinary proof tests

The level in T, checkCode, checker and box is the same. There is no
appeal to correctness merely at numerals. In particular reads quantifies
over all assignments in arbitrary models. The last results in this file are
reductions. FragPositiveSIT supplies the local data and proves SIT.
-/

namespace SIT.FragPositive
open FragBuss FragLengthGraph FragPresentation FragModal Graph Fixed Semantics Form Words
noncomputable section

abbrev T (i : Nat) := theory lengthF length_wf i
abbrev checker (i : Nat) := (FragU.ordinary lengthF i).test
abbrev functional (i : Nat) := (FragU.ordinary lengthF i).functional
abbrev checkCode (i : Nat) := FragCheck.checkCode (admits lengthF i) (extension lengthF)
abbrev box (i : Nat) := (withChecker (checker i)).box
abbrev G (i : Nat) := (withChecker (checker i)).G
abbrev Con (i : Nat) := (withChecker (checker i)).Con

variable {i : Nat} {A U : Fm} {D : Type} {R : Ops D}

theorem length_meaning (H : R.Models i) (hi : 1 ≤ i) : Means R lengthF :=
  length_sat H hi

theorem equivalent (hi : 1 ≤ i) (hw : A.WF) :
    (T i).Proves A ↔ ∀ {X : Type} (S : Ops X), S.Models i → S.graphs.Valid A :=
  FragPresentation.provable_iff FragU.cleanLength (fun _ h => length_meaning h hi) hw

theorem check_iff (A : Fm) : (T i).Proves A ↔ ∃ p, checkCode i p (code A) = true :=
  FragCheck.provable_iff_code

theorem bounded (i : Nat) : (functional i).bounded = true :=
  (FragU.ordinary lengthF i).bounded

theorem reads (hi : 1 ≤ i) : FragPresentation.Modal.Reads FragU.cleanLength hi (checker i) := by
  intro D R H hl σ
  exact ((FragU.ordinary _ i).reads (FragCheck.Concrete.model H hi) σ).trans
    (FragU.Checker.check_eq H hi FragU.cleanLength hl _ _)

theorem functional_iff (H : R.Models i) (hi : 1 ≤ i) :
    DefinesTwo R (FragCheck.GuardBridge.check H hi FragU.cleanLength (length_meaning H hi))
      (functional i) := by
  have h := (FragU.ordinary lengthF i).correct (FragCheck.Concrete.model H hi)
  exact ⟨h.1,fun σ => (h.2 σ).trans
    (FragU.Checker.check_eq H hi FragU.cleanLength (length_meaning H hi) _ _)⟩

/-- Functional slots 0 and 1 are proof and conclusion. The historical
relational test uses slots 3 and 2 respectively. -/
theorem agree (H : R.Models i) (hi : 1 ≤ i) (σ τ : Val D)
    (p : τ 0 = σ 3) (a : τ 1 = σ 2) :
    R.graphs.sat σ (checker i).check ↔ R.sat τ (functional i) := by
  rw [(functional_iff H hi).2 τ,p,a]
  exact reads hi H (length_meaning H hi) σ

theorem standard_codes (H : R.Models i) (hi : 1 ≤ i) (σ : Val D) {p a : Nat}
    (ep : σ 3 = H.ring.emb p) (ea : σ 2 = H.ring.emb a) :
    R.graphs.sat σ (checker i).check ↔ checkCode i p a = true := by
  refine (reads hi H (length_meaning H hi) σ).trans ?_
  rw [ep,ea]
  exact FragCheck.GuardBridge.standard H hi FragU.cleanLength (length_meaning H hi) p a

theorem fixed_point (i : Nat) :
    (T i).Proves (iff (G i) (imp (box i (G i)) bot)) :=
  FragModal.fixed_point _ _

theorem d1 (hi : 1 ≤ i) (ha : (T i).Proves A) : (T i).Proves (box i A) :=
  FragPresentation.Modal.d1 (reads hi) ha

theorem d2 (hi : 1 ≤ i) (A B : Fm) :
    (T i).Proves (imp (box i (imp A B)) (imp (box i A) (box i B))) :=
  FragPresentation.Modal.d2 (reads hi) A B

theorem consistent (i : Nat) : ¬ (T i).Proves bot := length_consistent i

theorem sit_of_d3 (hi : 1 ≤ i)
    (d3 : (T i).Proves (imp (box i (G i)) (box i (box i (G i))))) :
    (T i).Proves (SITFormula (checker i)) :=
  sit_of_laws _ _ (fun h => d1 hi h) (d2 hi) d3

open FragModal.Replay
variable {hi : 1 ≤ i} {P : Plan} {kit : List (Rule (pos length_wf hi))}

theorem polynomial_of_local
    (data : FragPresentation.Modal.Data FragU.cleanLength hi P kit A U)
    (tail : (T i).Proves (imp U (box i A))) :
    ∃ d, (T i).Proves (UniformB.replaySentence (checker i) A d) :=
  FragPresentation.Modal.polynomial (reads hi) data tail

theorem d3_of_local
    (data : FragPresentation.Modal.Data FragU.cleanLength hi P kit A U)
    (tail : (T i).Proves (imp U (box i A))) :
    (T i).Proves (imp (box i A) (box i (box i A))) :=
  FragPresentation.Modal.d3 (reads hi) data tail

theorem sit_of_local
    (data : FragPresentation.Modal.Data FragU.cleanLength hi P kit (G i) U)
    (tail : (T i).Proves (imp U (box i (G i)))) :
    (T i).Proves (SITFormula (checker i)) :=
  sit_of_d3 hi (d3_of_local data tail)

end
end SIT.FragPositive
