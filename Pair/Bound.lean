import Pair.Result

/-!
# Bounded functional replay at every level

The input proof is variable 3, the output witness is variable 7, and
the functional test takes its arguments in slots 0 and 1. Both tests
use the same bounded formula for the selected level. The output
conclusion is the literal code of the relational box of the input.
-/
namespace Rank.PairScan
open SIT SIT.Semantics SIT.Words SIT.FragBuss
open SIT.FragPositive (T checkCode emb_eq)
noncomputable section

namespace Functional
open FragFinite.BussBound (bind num bound num_omits bound_omits bind_sat num_eval eval_bound)

def checks (i : ℕ) (A : Fm) : Formula :=
  bind 0 (.var 3) (bind 1 (num (code A)) (arithmetic i))

def matrix (i : ℕ) (A : Fm) (d : ℕ) : Formula :=
  .imp (checks i A) (.bex 7 (bound d) (bind 3 (.var 7) (checks i (Sharp.box (test i) A))))

theorem checks_bounded (i : ℕ) (A : Fm) : (checks i A).bounded = true := by
  simp [checks,FragFinite.BussBound.bind,Formula.bounded,Term.omits,num_omits,bounded]

theorem matrix_bounded (i : ℕ) (A : Fm) (d : ℕ) : (matrix i A d).bounded = true := by
  simp [matrix,Formula.bounded,checks_bounded,bound_omits,FragFinite.BussBound.bind,Term.omits]

variable {D : Type} {R : Ops D} {i d : ℕ} {A : Fm}

theorem equivalent (i : ℕ) (w : A.WF) :
    (T i).Proves A ↔ ∀ {X : Type} (O : Ops X), O.Models i → O.graphs.Valid A := by
  cases i with
  | zero => exact Sharp.World.equivalent_models w
  | succ j => exact FragPositive.equivalent (Nat.succ_pos j) w

theorem test_at (H : R.Models i) (σ : Val D) :
    R.sat σ (arithmetic i) ↔ FragModal.TestAt (test i) R.graphs (σ 0) (σ 1) := by
  let τ : Val D := fun j => if j = 3 then σ 0 else σ 1
  exact (agree H τ σ rfl rfl).symm.trans (FragModal.sat_test (test i) _ τ)

def Prf (H : R.Models i) (σ : Val D) (p : D) (A : Fm) :=
  R.sat (set (set σ 0 p) 1 (H.ring.emb (code A))) (arithmetic i)

theorem prf_iff (H : R.Models i) (σ : Val D) (p : D) (A : Fm) :
    Prf H σ p A ↔ FragModal.Certified H.ring.toStandard (test i) p A := by
  rw [Prf,test_at H,set_self,set_other (by decide : 0 ≠ 1),set_self]
  rfl

theorem checks_iff (H : R.Models i) (A : Fm) (σ : Val D) :
    R.sat σ (checks i A) ↔ FragModal.Certified H.ring.toStandard (test i) (σ 3) A := by
  rw [checks,bind_sat R H.discrete _ _ _ (by decide),bind_sat R H.discrete _ _ _ (num_omits _ _),
    num_eval R H.ring]
  exact prf_iff H σ (σ 3) A

theorem sat_all (H : R.Models i) (A : Fm) (d : ℕ) (σ : Val D) :
    R.sat σ (.all 3 (matrix i A d)) ↔
      R.graphs.sat σ (UniformB.replaySentence (test i) A d) := by
  rw [FragModal.sat_replay (test i) H.ring]
  simp only [matrix,Ops.sat,bind_sat R H.discrete _ 3 (.var 7) (by decide),Ops.eval,
    checks_iff H,eval_bound R H.discrete H.ring,set_self,set_other (by decide : 7 ≠ 3),
    FragModal.BoundedReplay]
  rfl

theorem matrix_iff (i : ℕ) (A : Fm) (d : ℕ) :
    (T i).Proves (UniformB.replaySentence (test i) A d) ↔
      ∀ {X : Type} (O : Ops X), O.Models i → ∀ σ, O.sat σ (.all 3 (matrix i A d)) := by
  rw [equivalent i (UniformB.replaySentence_wf ..)]
  exact ⟨fun h _ O H σ => (sat_all H _ _ σ).mpr (h O H σ),
    fun h _ O H σ => (sat_all H _ _ σ).mp (h O H σ)⟩

theorem replay (h : (T i).Proves (UniformB.replaySentence (test i) A d))
    (H : R.Models i) (σ : Val D) (p : D) (hp : Prf H σ p A) :
    ∃ q, R.le q (FragModal.power H.ring (H.ring.addFn p (H.ring.emb 2)) d) ∧
      Prf H σ q (Sharp.box (test i) A) := by
  have g := (equivalent i (UniformB.replaySentence_wf ..)).mp h R H σ
  obtain ⟨q,hq,pr⟩ := (FragModal.sat_replay (test i) H.ring A d σ).mp g p
    ((prf_iff H σ p A).mp hp)
  exact ⟨q,hq,(prf_iff H σ q _).mpr pr⟩

/-- On standard inputs, the test is precisely the executable Boolean checker. -/
theorem witness_iff (i p a : ℕ) :
    FragModal.TestAt (test i) standard.graphs p a ↔ checkCode i p a = true := by
  let σ : Val ℕ := fun j => if j = 3 then p else a
  exact (FragModal.sat_test (test i) standard.graphs σ).symm.trans
    (standard_codes (standard_models i) σ (emb_eq i p).symm (emb_eq i a).symm)

theorem external_replay (h : (T i).Proves (UniformB.replaySentence (test i) A d))
    (p : ℕ) (hp : checkCode i p (code A) = true) :
    ∃ q ≤ (p+2)^d, checkCode i q (code (Sharp.box (test i) A)) = true := by
  let H := standard_models i
  have agreed (n : ℕ) (B : Fm) :
      FragModal.Certified H.ring.toStandard (test i) n B ↔ checkCode i n (code B) = true := by
    change FragModal.TestAt (test i) standard.graphs n (H.ring.emb (code B)) ↔ _
    rw [emb_eq]
    exact witness_iff i n _
  have g := (FragModal.sat_replay (test i) H.ring A d _).mp
    (FragPositive.valid_standard h (fun _ => 0))
  obtain ⟨q,hq,hb⟩ := g p ((agreed p A).mpr hp)
  refine ⟨q,?_,(agreed q _).mp hb⟩
  have e : H.ring.addFn p (H.ring.emb 2) = H.ring.emb (p+2) := by
    rw [← H.ring.add_emb,emb_eq i p]
  rw [e,FragModal.power_emb,emb_eq] at hq
  exact hq

/-- In the consequent the proof target is the relational consistency
sentence printed by the given calculus. -/
def sentence (i : ℕ) : Formula :=
  .imp (.neg (.ex 3 (checks i Form.bot))) (.neg (.ex 3 (checks i (Sharp.Con (test i)))))

theorem sat_sentence (H : R.Models i) (σ : Val D) :
    R.sat σ (sentence i) ↔ R.graphs.sat σ (SITFormula (test i)) := by
  have eq (B : Fm) :
      R.sat σ (.ex 3 (checks i B)) ↔ R.graphs.sat σ (Sharp.box (test i) B) := by
    rw [Sharp.box,FragModal.sat_box H.ring.toStandard]
    simp only [Ops.sat,checks_iff H,set_self,FragModal.HasProof]
  rw [SITFormula,Str.sat,Str.sat,Reduction.Presentation.Con,Str.sat]
  exact imp_congr (not_congr (eq Form.bot)) (not_congr (eq (Sharp.Con (test i))))

theorem sentence_iff (i : ℕ) : (T i).Proves (SITFormula (test i)) ↔
    ∀ {X : Type} (O : Ops X), O.Models i → ∀ σ, O.sat σ (sentence i) := by
  have wf := (Fixed.withChecker (test i)).wellFormed
  have w : (SITFormula (test i)).WF := ⟨(wf.box _).1,(wf.box _).1⟩
  rw [equivalent i w]
  exact ⟨fun h _ O H σ => (sat_sentence H σ).mpr (h O H σ),
    fun h _ O H σ => (sat_sentence H σ).mp (h O H σ)⟩

end Functional

/-- A single exponent for the Hilbert derivation, bounded functional
matrix, arbitrary internal proof codes and finite Boolean check. -/
theorem uniform_replay (i : ℕ) (A : Fm) :
    ∃ d,
      (T i).Proves (UniformB.replaySentence (test i) A d) ∧
      (Functional.matrix i A d).bounded = true ∧
      (∀ {D : Type} {R : Ops D}, R.Models i →
        ∀ σ, R.sat σ (.all 3 (Functional.matrix i A d))) ∧
      (∀ {D : Type} {R : Ops D} (H : R.Models i) (σ : Val D) (p : D),
        Functional.Prf H σ p A →
        ∃ q, R.le q (FragModal.power H.ring (H.ring.addFn p (H.ring.emb 2)) d) ∧
          Functional.Prf H σ q (Sharp.box (test i) A)) ∧
      (∀ p, checkCode i p (code A) = true →
        ∃ q ≤ (p+2)^d, checkCode i q (code (Sharp.box (test i) A)) = true) := by
  obtain ⟨d,h⟩ := T_replay i A
  exact ⟨d,h,Functional.matrix_bounded i A d,fun {_ R} =>
    (Functional.matrix_iff i A d).mp h R,
    Functional.replay h,Functional.external_replay h⟩

theorem functional_sit {i : ℕ} {D : Type} {R : Ops D} (H : R.Models i) :
    ∀ σ, R.sat σ (Functional.sentence i) :=
  (Functional.sentence_iff i).mp (T_sit i) R H

end
end Rank.PairScan
