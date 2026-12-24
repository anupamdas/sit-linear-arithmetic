import Pair.Bound
import Pair.Separation

/-! # Independence in S and the external consistency conclusion -/
namespace Rank.PairScan
open SIT SIT.Form SIT.Semantics Blocks Blocks.Parser
noncomputable section

/-- All the arithmetic here uses the actual standard model. -/
theorem T_true {a : Fm} (w : a.WF) (h : Proves (T 0) a) : truth a :=
  (T_iff _ w).mp h FragBuss.standard (FragBuss.standard_models 0)

def Independent (a : Fm) := (¬Proves S a) ∧ ¬Proves S (neg a)

theorem independent_of_true {a : Fm} (h : ¬Proves S a) (g : truth a) : Independent a :=
  ⟨h,fun p => sound standard_models p (fun _ => 0) (g _)⟩

theorem sit_true : truth (Flat.goal .pind) :=
  T_true ⟨B_wf _ _,B_wf _ _⟩ (Whole.T_on_S 0)

theorem S_sit_independent : Independent (Flat.goal .pind) :=
  independent_of_true Face.whole_lower sit_true

theorem S_con_independent : Independent (Flat.consistency .pind) := by
  apply independent_of_true _ Whole.correct.con
  intro h
  let σ : Val ℕ := fun _ => 0
  exact sit_true σ (Whole.correct.con σ) ((Whole.correct _ σ).mpr h)

theorem S_comparison_independent : Independent sameChecks :=
  independent_of_true no_comparison.2
    (T_true ⟨(Flat.printed .pind).wf,(printed .pind).wf⟩ (T_compare_pind 0))

theorem standard_box (i : ℕ) (a : Fm) (σ : Val ℕ) :
    FragBuss.standard.graphs.sat σ (Sharp.box (test i) a) ↔ Proves (T i) a := by
  let H := FragBuss.standard_models i
  rw [Sharp.box,FragModal.sat_box H.ring.toStandard, T_same, FragPositive.check_iff]
  apply exists_congr
  intro p
  change FragModal.TestAt (test i) FragBuss.standard.graphs p (H.ring.emb (Words.code a)) ↔ _
  rw [FragPositive.emb_eq]
  exact Functional.witness_iff i p _

theorem T_con_independent (i : ℕ) :
    (¬ Proves (T i) (Sharp.Con (test i))) ∧ ¬Proves (T i) (neg (Sharp.Con (test i))) := by
  let σ : Val ℕ := fun _ => 0
  have h : FragBuss.standard.graphs.sat σ (Sharp.Con (test i)) :=
    fun p => FragPositive.consistent i ((standard_box i bot σ).mp p)
  exact ⟨fun p => FragPositive.valid_standard (T_sit i) σ h ((standard_box i _ σ).mpr p),
    fun p => FragPositive.valid_standard (i:=i) (A := neg (Sharp.Con (test i))) p σ h⟩

end
end Rank.PairScan
