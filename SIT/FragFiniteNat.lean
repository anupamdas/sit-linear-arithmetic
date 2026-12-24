import SIT.FragFiniteGuarded
import SIT.FragPositive

/-!
# First incompleteness for each positive guarded presentation

The standard-model satisfaction relation for its own box is exactly
ordinary finite provability. The Gödel sentence is true and neither
it nor its negation has a proof. The analogous negative conclusion
for consistency itself uses the separate internal SIT hypothesis.
-/
namespace SIT.FragPositive
open FragBuss Semantics FragPresentation FragLengthGraph
open FragModal Graph Fixed Words Form

variable {i : Nat} {A : Fm}

theorem valid_standard (h : (T i).Proves A) : standard.graphs.Valid A :=
  standard_sound length_wf standard_length h

theorem union_consistent : ¬ (FragFinite.Guarded.union lengthF length_wf).Proves bot := by
  intro h
  obtain ⟨k,hk⟩ := FragFinite.Guarded.proves_iff_eventual.mp h
  exact consistent k (hk k (Nat.le_refl _))

theorem emb_eq (i n : Nat) : (standard_models i).ring.emb n = n := by
  induction n with
  | zero => exact (standard_models i).emb_zero
  | succ n ih =>
    have h : standard.succ ((standard_models i).ring.emb n) =
        (standard_models i).ring.emb (n+1) := ((standard_models i).ring.succ _ _).mpr rfl
    rw [← h,ih]; rfl

variable (hi : 1 ≤ i)
include hi

theorem witness_iff (p c : Nat) :
    TestAt (checker i) standard.graphs p c ↔ checkCode i p c = true := by
  have h := FragCheck.GuardBridge.standard (standard_models i) hi FragU.cleanLength
    standard_length p c
  rw [emb_eq,emb_eq] at h
  exact ((reads hi (standard_models i) standard_length).atCodes p c).trans h

theorem proof_iff (a : Fm) :
    HasProof (standard_models i).ring.toStandard (checker i) a ↔ (T i).Proves a := by
  rw [check_iff]
  apply exists_congr
  intro p
  change TestAt (checker i) standard.graphs p ((standard_models i).ring.emb (code a)) ↔ _
  rw [emb_eq]
  exact witness_iff hi p _

theorem true_box (a : Fm) (σ : Val Nat) :
    standard.graphs.sat σ (box i a) ↔ (T i).Proves a :=
  (sat_box (standard_models i).ring.toStandard (checker i) a σ).trans (proof_iff hi a)

theorem provable_box_iff (a : Fm) : (T i).Proves (box i a) ↔ (T i).Proves a :=
  ⟨fun h => (true_box hi a _).mp (valid_standard h (fun _ => 0)),d1 hi⟩

theorem not_G : ¬ (T i).Proves (G i) := by
  intro h
  exact (sat_fixed (standard_models i).ring.toStandard (checker i) _).mp
    (valid_standard h (fun _ => 0)) ((proof_iff hi _).mpr h)

theorem true_G : standard.graphs.Valid (G i) :=
  fun σ => (sat_fixed (standard_models i).ring.toStandard (checker i) σ).mpr
    (fun h => not_G hi ((proof_iff hi _).mp h))

theorem not_neg_G : ¬ (T i).Proves (neg (G i)) :=
  fun h => valid_standard h (fun _ => 0) (true_G hi _)

theorem independent_G : ¬ (T i).Proves (G i) ∧ ¬ (T i).Proves (neg (G i)) :=
  ⟨not_G hi,not_neg_G hi⟩

theorem true_Con : standard.graphs.Valid (Con i) :=
  fun σ h => consistent i ((true_box hi bot σ).mp h)

theorem not_neg_Con : ¬ (T i).Proves (neg (Con i)) :=
  fun h => valid_standard h (fun _ => 0) (true_Con hi _)

theorem not_Con_of_sit (hs : (T i).Proves (SITFormula (checker i))) :
    ¬ (T i).Proves (Con i) :=
  fun h => valid_standard hs (fun _ => 0) (true_Con hi _) ((true_box hi _ _).mpr h)

end SIT.FragPositive
