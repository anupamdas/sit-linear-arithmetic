import Bound.Total
import Pair.Bound

/-! # The pair-halving checker at every smash-free MSP successor level -/
namespace SIT.Parikh
open Semantics FragBuss Words Rank.PairScan FragFinite.BussBound
noncomputable section

theorem quota_bound_MSP {D : Type} (R : Ops D) (r : R.Discrete)
    (σ : Val D) (d : ℕ) : R.eval σ (bound d) = quota R.toOps (σ 3) d := by
  have t : R.eval σ (.add (.var 3) (num 2)) =
      R.add (σ 3) (R.add R.one R.one) := by
    change R.add (σ 3) (R.succ (R.succ R.zero)) = _
    rw [r.succ_zero]
    rfl
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [bound,powTerm,Ops.eval,t,← bound,ih]
    rfl

/-- Derivation of a bounded replay *proof* from a D3 proof by semantic bounding. -/
theorem T_local_d3_bound (i : ℕ) (A : Fm)
    (h : (FragPositive.T i).Proves (Form.imp (Blocks.B (test i) A)
      (Blocks.B (test i) (Blocks.B (test i) A)))) :
    ∃ d, (FragPositive.T i).Proves (UniformB.replaySentence (test i) A d) := by
  let B := Blocks.B (test i) A
  have u : LocalGoal (successor i) (Rank.PairScan.Functional.checks i A)
      (Rank.PairScan.Functional.checks i B) := by
    intro D R r p y
    have e := (Rank.PairScan.Functional.equivalent (A := Form.imp B (Blocks.B (test i) B)) i
      ⟨Blocks.B_wf _ _,Blocks.B_wf _ _⟩).mp h R r (fun _ => p)
    have t := (Rank.PairScan.Functional.checks_iff r A _).mp y
    have v := e ((FragModal.sat_box r.ring.toStandard (test i) A _).mpr ⟨p,t⟩)
    obtain ⟨q,g⟩ := (FragModal.sat_box r.ring.toStandard (test i) B _).mp v
    exact ⟨q,(Rank.PairScan.Functional.checks_iff r B _).mpr g⟩
  obtain ⟨d,k⟩ := local_bounding (successor_stable i)
    (Rank.PairScan.Functional.checks_bounded i A)
    (.matrix (Rank.PairScan.Functional.checks_bounded i B)) u
  refine ⟨d,(Rank.PairScan.Functional.matrix_iff ..).mpr ?_⟩
  intro X R r σ
  simp only [Rank.PairScan.Functional.matrix,Ops.sat,bind_sat R r.discrete _ 3 (.var 7)
    (by decide),Ops.eval,quota_bound_MSP R r.discrete,set_self,set_other (by decide : 3 ≠ 7)]
  intro p y
  obtain ⟨q,l,z⟩ := k R r p ((Rank.PairScan.Functional.checks_iff r A _).mpr
    (by simpa only [set_self] using (Rank.PairScan.Functional.checks_iff r A _).mp y))
  refine ⟨q,l,(Rank.PairScan.Functional.checks_iff r B _).mpr ?_⟩
  simpa only [set_self] using (Rank.PairScan.Functional.checks_iff r B _).mp z

theorem T_accept (i n : ℕ) :
    reads standard (arithmetic i) 0 (proofCode [kLine n]) (code (kLine n)) := by
  apply (Rank.PairScan.Functional.test_at (standard_models i) _).mpr
  apply (Rank.PairScan.Functional.witness_iff i _ _).mpr
  exact FragCheck.checkCode_iff.mpr ⟨[],kLine n,rfl,rfl,.snoc .nil (.ax (FragCalc.Ax.k _ _))⟩

def NamesBox (t : Graph.Test) (f : Formula) (j : ℕ) :=
  ∀ n b, reads standard f j (code (kLine n)) b → b = code (Blocks.B t (kLine n))

theorem T_no_uniform (i : ℕ) (f : Formula) (j : ℕ) (g : Sigma f)
    (sound : NamesBox (test i) f j) :
    ¬TotalReplay (successor i) (arithmetic i) f 0 j :=
  unary_obstruction _ (successor_stable i) (standard_models i) (bounded i) g (T_accept i) sound

def Represents (C : Theory) (G : Fm) (f : Formula) (j : ℕ) :=
  ∀ {D : Type} (R : Ops D), C R → AtGraph R.graphs G (reads R f j)

/-- An all-model unprovability criterion for the relational formula. -/
theorem no_valid_total {C : Theory} {P f : Formula} {j : ℕ} {t : Graph.Test} {G : Fm}
    (fail : ¬TotalReplay C P f 0 j)
    (acc : ∀ {D : Type} (R : Ops D), C R → ∀ p x, reads R P 0 p x ↔
      FragModal.TestAt t R.graphs p x)
    (rep : Represents C G f j) :
    ¬∀ {D : Type} (R : Ops D), C R → R.graphs.Valid (totalSentence t G) := by
  intro valid
  apply fail
  intro D R r p a y
  have v := (sat_total _ _ _ (rep R r) (fun _ => p)).mp (valid R r _)
  obtain ⟨b,q,c,w⟩ := v p a ((acc R r _ _).mp y)
  exact ⟨b,q,c,(acc R r _ _).mpr w⟩

theorem total_wf (t : Graph.Test) {G : Fm} (hw : G.WF) : (totalSentence t G).WF :=
  ⟨t.wf,hw,True.intro,t.wf⟩

theorem T_no_total (i : ℕ) (G : Fm) (hw : G.WF)
    (f : Formula) (j : ℕ) (g : Sigma f) (rep : Represents (successor i) G f j)
    (sound : NamesBox (test i) f j) :
    ¬(FragPositive.T i).Proves (totalSentence (test i) G) := by
  intro h
  exact no_valid_total (t := test i) (T_no_uniform i f j g sound)
    (fun R r p x => Rank.PairScan.Functional.test_at r _) rep
    ((Rank.PairScan.Functional.equivalent i (total_wf _ hw)).mp h)

end
end SIT.Parikh
