import SIT.SharpOrdinary
import SIT.FragFiniteExact

/-!
# Consequences of polynomial replay with the ordinary level-zero checker

The relational test, its bounded functional implementation and the
finite proof-string checker all have the same specification. A single
standard exponent works simultaneously for the relational theorem,
the functional sentence and each individual witness bound.
-/
namespace SIT.Sharp.Ordinary
open FragBuss FragModal Semantics Form Words
open FragPositive (valid_standard checkCode check_iff emb_eq)
noncomputable section

theorem witness_iff (p c : Nat) :
    TestAt checker FragBuss.standard.graphs p c ↔ checkCode 0 p c = true := by
  have h := standard (.ofModels (standard_models 0)) p c
  change TestAt checker FragBuss.standard.graphs ((standard_models 0).ring.emb p)
    ((standard_models 0).ring.emb c) ↔ _ at h
  rwa [emb_eq,emb_eq] at h

theorem proof_iff (A : Fm) :
    HasProof (standard_models 0).ring.toStandard checker A ↔ T0.Proves A := by
  rw [check_iff]
  apply exists_congr
  intro p
  change TestAt checker FragBuss.standard.graphs p ((standard_models 0).ring.emb (code A)) ↔ _
  rw [emb_eq]
  exact witness_iff p _

theorem true_box (A : Fm) (σ : Val Nat) :
    FragBuss.standard.graphs.sat σ (boxed A) ↔ T0.Proves A :=
  (sat_box (standard_models 0).ring.toStandard checker A σ).trans (proof_iff A)

theorem provable_box_iff (A : Fm) : T0.Proves (boxed A) ↔ T0.Proves A :=
  ⟨fun h => (true_box A _).mp (valid_standard h (fun _ => 0)),d1⟩

theorem not_G : ¬T0.Proves fixed := by
  intro h
  exact (sat_fixed (standard_models 0).ring.toStandard checker _).mp
    (valid_standard h (fun _ => 0)) ((proof_iff _).mpr h)

theorem true_G : FragBuss.standard.graphs.Valid fixed :=
  fun σ => (sat_fixed (standard_models 0).ring.toStandard checker σ).mpr
    (fun h => not_G ((proof_iff _).mp h))

theorem independent_G : ¬T0.Proves fixed ∧ ¬T0.Proves (neg fixed) :=
  ⟨not_G,fun h => valid_standard h (fun _ => 0) (true_G _)⟩

theorem true_Con : FragBuss.standard.graphs.Valid consistency :=
  fun σ h => consistent ((true_box bot σ).mp h)

theorem not_neg_Con : ¬T0.Proves (neg consistency) :=
  fun h => valid_standard h (fun _ => 0) (true_Con _)

theorem not_Con_of_sit (hs : T0.Proves goal) : ¬T0.Proves consistency :=
  fun h => valid_standard hs (fun _ => 0) (true_Con _) ((true_box _ _).mpr h)

theorem G_to_Con : T0.Proves (imp fixed consistency) :=
  FragModal.Exact.G_to_Con (T := T0) (t := checker) d1 d2

theorem sit_to_Con_G : T0.Proves (imp goal (imp consistency fixed)) :=
  FragModal.Exact.sit_to_Con_G (T := T0) (t := checker) d1 d2

theorem d3G_equiv :
    T0.Proves (iff (imp (boxed fixed) (boxed (boxed fixed))) (imp consistency fixed)) :=
  FragModal.Exact.d3G_equiv (T := T0) (t := checker) d1 d2

theorem sit_iff_d3G : T0.Proves goal ↔ T0.Proves (imp (boxed fixed) (boxed (boxed fixed))) :=
  ⟨fun h => ((FragCalc.Provable.ax (.iR _ _)).mp d3G_equiv).mp (sit_to_Con_G.mp h),
    fun h => sit_of_replay ((d3_iff _).mp h)⟩

def Polynomial := ∀ A, ∃ d, T0.Proves (UniformB.replaySentence checker A d)

namespace Polynomial
variable (P : Polynomial)
include P

theorem d3 (A : Fm) : T0.Proves (imp (boxed A) (boxed (boxed A))) := by
  obtain ⟨d,h⟩ := P A
  exact (implementation.reads.d3_iff A).mpr
    (((implementation.reads.polynomial_iff A d).mp h).replay)

theorem sit : T0.Proves goal := sit_iff_d3G.mpr (P.d3 fixed)

theorem positive : T0.Proves (SITPositive checker) :=
  (FragCalc.Provable.ax (.cl (boxed bot) (boxed consistency))).mp P.sit

theorem checked : ∃ p, checkCode 0 p (code goal) = true :=
  (check_iff _).mp P.sit

theorem checked_above : ∃ p, ∀ j, checkCode j p (code goal) = true := by
  obtain ⟨p,h⟩ := P.checked
  exact ⟨p,fun j => FragFinite.Guarded.checker_mono (Nat.zero_le j) h⟩

theorem independent_Con : ¬T0.Proves consistency ∧ ¬T0.Proves (neg consistency) :=
  ⟨not_Con_of_sit P.sit,not_neg_Con⟩

theorem con_iff_G : T0.Proves (iff consistency fixed) :=
  ((FragCalc.Provable.ax (.iI _ _)).mp (sit_to_Con_G.mp P.sit)).mp G_to_Con

theorem uniform_replay (A : Fm) :
    ∃ d,
      T0.Proves (UniformB.replaySentence checker A d) ∧
      (implementation.matrix A d).bounded = true ∧
      (∀ {D : Type} {R : Ops D}, R.Models 0 →
        ∀ σ, R.sat σ (.all 3 (implementation.matrix A d))) ∧
      (∀ {D : Type} {R : Ops D} (H : R.Models 0) (σ : Val D) (p : D),
        implementation.Prf H σ p A →
        ∃ q, R.le q (power H.ring (H.ring.addFn p (H.ring.emb 2)) d) ∧
          implementation.Prf H σ q (boxed A)) ∧
      (∀ p, checkCode 0 p (code A) = true →
        ∃ q ≤ (p+2)^d, checkCode 0 q (code (boxed A)) = true) := by
  obtain ⟨d,h⟩ := P A
  exact ⟨d,h,implementation.matrix_bounded A d,fun {_ R} =>
    (implementation.matrix_iff A d).mp h R,
    implementation.replay h,implementation.external_replay Syntax.standard h⟩

theorem functional_sit {D : Type} {R : Ops D} (H : R.Models 0) :
    ∀ σ, R.sat σ implementation.sentence :=
  formula_iff.mp P.sit R H

theorem models {D : Type} {R : Ops D} (H : R.Models 0) : R.graphs.Valid goal :=
  fun σ => (implementation.sat_sentence H σ).mp (P.functional_sit H σ)

theorem results :
    functional.bounded = true ∧
    (∀ A, ∃ d, T0.Proves (UniformB.replaySentence checker A d)) ∧
    (∀ A, T0.Proves (imp (boxed A) (boxed (boxed A)))) ∧
    T0.Proves (imp consistency (neg (boxed consistency))) ∧
    ¬ T0.Proves consistency ∧ ¬ T0.Proves (neg consistency) :=
  ⟨bounded,P,P.d3,P.sit,P.independent_Con⟩

end Polynomial
end
end SIT.Sharp.Ordinary
