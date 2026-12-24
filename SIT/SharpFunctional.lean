import SIT.SharpModal
import SIT.SharpWorldLength
import SIT.FragFiniteFunctional
import SIT.FragFiniteNat

/-!
# The functional replay and consistency formulas at rank zero

The same bounded test is applied to the original proof and to the
output.  Both functional sentences are compared with the relational
ones in all models of the functional arithmetic with MSP.
-/
namespace SIT.Sharp.Representation
open Semantics Words FragBuss
open FragFinite.BussBound (bind num bound num_omits bound_omits bind_sat num_eval eval_bound)
noncomputable section
variable {P : Relation} (c : Representation P)

def checks (A : Fm) : Formula :=
  bind 0 (.var 3) (bind 1 (num (code A)) c.functional)

def matrix (A : Fm) (d : Nat) : Formula :=
  .imp (c.checks A) (.bex 7 (bound d) (bind 3 (.var 7) (c.checks (box c.test A))))

theorem checks_bounded (A : Fm) : (c.checks A).bounded = true := by
  simp [checks,FragFinite.BussBound.bind,Formula.bounded,Term.omits,num_omits,c.bounded]

theorem matrix_bounded (A : Fm) (d : Nat) : (c.matrix A d).bounded = true := by
  simp [matrix,Formula.bounded,checks_bounded,bound_omits,FragFinite.BussBound.bind,Term.omits]

variable {D : Type} {R : Ops D} {d : Nat} {A : Fm}

theorem test_at (H : R.Models 0) (σ : Val D) :
    R.sat σ c.functional ↔ FragModal.TestAt c.test R.graphs (σ 0) (σ 1) :=
  ((c.correct (.ofModels H)).2 σ).trans (c.reads.test (.ofModels H) _ _).symm

def Prf (H : R.Models 0) (σ : Val D) (p : D) (A : Fm) :=
  R.sat (set (set σ 0 p) 1 (H.ring.emb (code A))) c.functional

theorem prf_iff (H : R.Models 0) (σ : Val D) (p : D) (A : Fm) :
    c.Prf H σ p A ↔ FragModal.Certified H.ring.toStandard c.test p A := by
  rw [Prf,c.test_at H,set_self,set_other (by decide : 0 ≠ 1),set_self]
  rfl

theorem checks_iff (H : R.Models 0) (A : Fm) (σ : Val D) :
    R.sat σ (c.checks A) ↔ FragModal.Certified H.ring.toStandard c.test (σ 3) A := by
  rw [checks,bind_sat R H.discrete _ _ _ (by decide),bind_sat R H.discrete _ _ _ (num_omits _ _),
    num_eval R H.ring]
  exact c.prf_iff H σ (σ 3) A

theorem sat_all (H : R.Models 0) (A : Fm) (d : Nat) (σ : Val D) :
    R.sat σ (.all 3 (c.matrix A d)) ↔
      R.graphs.sat σ (UniformB.replaySentence c.test A d) := by
  rw [FragModal.sat_replay c.test H.ring]
  simp only [matrix,Ops.sat,bind_sat R H.discrete _ 3 (.var 7) (by decide),Ops.eval,
    c.checks_iff H,eval_bound R H.discrete H.ring,set_self,set_other (by decide : 7 ≠ 3),
    FragModal.BoundedReplay]
  rfl

theorem matrix_iff (A : Fm) (d : Nat) :
    T0.Proves (UniformB.replaySentence c.test A d) ↔
      ∀ {X : Type} (O : Ops X), O.Models 0 → ∀ σ, O.sat σ (.all 3 (c.matrix A d)) := by
  rw [World.equivalent_models (UniformB.replaySentence_wf ..)]
  exact ⟨fun h _ O H σ => (c.sat_all H _ _ σ).mpr (h O H σ),
    fun h _ O H σ => (c.sat_all H _ _ σ).mp (h O H σ)⟩

theorem replay (h : T0.Proves (UniformB.replaySentence c.test A d))
    (H : R.Models 0) (σ : Val D) (p : D) (hp : c.Prf H σ p A) :
    ∃ q, R.le q (FragModal.power H.ring (H.ring.addFn p (H.ring.emb 2)) d) ∧
      c.Prf H σ q (box c.test A) := by
  have g := (c.sat_all H A d σ).mp ((c.matrix_iff A d).mp h R H σ)
  obtain ⟨q,hq,pr⟩ := (FragModal.sat_replay c.test H.ring A d σ).mp g p
    ((c.prf_iff H σ p A).mp hp)
  exact ⟨q,hq,(c.prf_iff H σ q _).mpr pr⟩

theorem external_replay (std : StandardCodes P)
    (h : T0.Proves (UniformB.replaySentence c.test A d))
    (p : Nat) (hp : FragPositive.checkCode 0 p (code A) = true) :
    ∃ q ≤ (p+2)^d, FragPositive.checkCode 0 q (code (box c.test A)) = true := by
  let H := standard_models 0
  have agreed (n : Nat) (B : Fm) :
      FragModal.Certified H.ring.toStandard c.test n B ↔
        FragPositive.checkCode 0 n (code B) = true := by
    have u := (c.reads.certified (.ofModels H) (H.ring.emb n) B).trans (std _ _ _)
    rwa [FragPositive.emb_eq] at u
  have g := (FragModal.sat_replay c.test H.ring A d _).mp
    (FragPositive.valid_standard h (fun _ => 0))
  obtain ⟨q,hq,hb⟩ := g p ((agreed p A).mpr hp)
  refine ⟨q,?_,(agreed q _).mp hb⟩
  have e : H.ring.addFn p (H.ring.emb 2) = H.ring.emb (p+2) := by
    rw [← H.ring.add_emb,FragPositive.emb_eq 0 p]
  rw [e,FragModal.power_emb,FragPositive.emb_eq] at hq
  exact hq

def sentence : Formula :=
  .imp (.neg (.ex 3 (c.checks Form.bot))) (.neg (.ex 3 (c.checks (Con c.test))))

theorem sat_sentence (H : R.Models 0) (σ : Val D) :
    R.sat σ c.sentence ↔ R.graphs.sat σ (SITFormula c.test) := by
  have eq (B : Fm) : R.sat σ (.ex 3 (c.checks B)) ↔ R.graphs.sat σ (box c.test B) := by
    rw [box,FragModal.sat_box H.ring.toStandard]
    simp only [Ops.sat,c.checks_iff H,set_self,FragModal.HasProof]
  rw [SITFormula,Str.sat,Str.sat,Reduction.Presentation.Con,Str.sat]
  exact imp_congr (not_congr (eq Form.bot)) (not_congr (eq (Con c.test)))

theorem sentence_iff : T0.Proves (SITFormula c.test) ↔
    ∀ {X : Type} (O : Ops X), O.Models 0 → ∀ σ, O.sat σ c.sentence := by
  have wf := (Fixed.withChecker c.test).wellFormed
  have w : (SITFormula c.test).WF := ⟨(wf.box _).1,(wf.box _).1⟩
  rw [World.equivalent_models w]
  exact ⟨fun h _ O H σ => (c.sat_sentence H σ).mpr (h O H σ),
    fun h _ O H σ => (c.sat_sentence H σ).mp (h O H σ)⟩

end
end SIT.Sharp.Representation
