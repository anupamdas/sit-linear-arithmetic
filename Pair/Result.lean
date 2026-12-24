import Pair.Check
import Pair.Compare

/-! # Internal polynomial replay and second incompleteness at every MSP level -/
namespace Rank.PairScan
open SIT SIT.Form SIT.FragPositive
noncomputable section

/-- Admissible replacements must agree on every assignment of every
relevant model, including internally long proofs. -/
def Implements : ℕ → Graph.Test → Prop
  | 0,t => Sharp.Exact Zero.proof t.check
  | j+1,t => FragU.Exact (Positive.check census (j+1)) t.check

theorem implements (i : ℕ) : Implements i (test i) := by
  cases i with
  | zero => exact Zero.rep.reads
  | succ j => exact (posRep j).reads

theorem transfer {i : ℕ} {t : Graph.Test} (h : Implements i t) :
    (∀ A, ∃ d, (T i).Proves (UniformB.replaySentence t A d)) ∧
    (∀ A, (T i).Proves (imp (Sharp.box t A) (Sharp.box t (Sharp.box t A)))) ∧
    (T i).Proves (SITFormula t) := by
  cases i with
  | zero =>
    change Sharp.Exact Zero.proof t.check at h
    rw [Zero.proof_eq] at h
    exact Sharp.Ordinary.invariant h
  | succ j => exact Positive.invariant census_eq (Nat.succ_pos j) h

theorem T_replay (i : ℕ) (A : Fm) :
    ∃ d, (T i).Proves (UniformB.replaySentence (test i) A d) :=
  (transfer (implements i)).1 A

theorem T_d1 {i : ℕ} {A : Fm} (h : (T i).Proves A) :
    (T i).Proves (Sharp.box (test i) A) := by
  cases i with
  | zero => exact Zero.reads.d1 Sharp.Syntax.standard h
  | succ j =>
    exact FragPresentation.Modal.d1
      (Positive.reads census_eq (Nat.succ_pos j) (posRep j).reads) h

theorem T_d2 (i : ℕ) (A B : Fm) :
    (T i).Proves (imp (Sharp.box (test i) (imp A B))
      (imp (Sharp.box (test i) A) (Sharp.box (test i) B))) := by
  cases i with
  | zero => exact Zero.reads.d2 Sharp.Syntax.combine A B
  | succ j =>
    exact FragPresentation.Modal.d2
      (Positive.reads census_eq (Nat.succ_pos j) (posRep j).reads) A B

theorem T_d3 (i : ℕ) (A : Fm) :
    (T i).Proves (imp (Sharp.box (test i) A) (Sharp.box (test i) (Sharp.box (test i) A))) :=
  (transfer (implements i)).2.1 A

theorem T_sit (i : ℕ) :
    (T i).Proves (imp (Sharp.Con (test i)) (neg (Sharp.box (test i) (Sharp.Con (test i))))) :=
  (transfer (implements i)).2.2

theorem T_checked (i : ℕ) : ∃ p, checkCode i p (Words.code (SITFormula (test i))) = true :=
  (check_iff _).mp (T_sit i)

/-- The old test at zero and the old positive-level tests respectively. -/
def previous : ℕ → Graph.Test
  | 0 => Sharp.Ordinary.checker
  | j+1 => FragPositive.checker (j+1)

theorem T_compare (i : ℕ) :
    (T i).Proves (all 3 (all 2 (iff (test i).check (previous i).check))) := by
  cases i with
  | zero =>
    exact Compare.zero (t := Zero.rep.test) (u := Sharp.Ordinary.checker)
      Zero.reads Sharp.Ordinary.implementation.reads
  | succ j =>
    have r : FragU.Exact (Positive.check census (j+1)) (test (j+1)).check := (posRep j).reads
    rw [Positive.check_eq census_eq] at r
    exact Compare.positive (t := (posRep j).test) (u := FragPositive.checker (j+1))
      (Nat.succ_pos j) r (FragU.ordinary FragLengthGraph.lengthF (j+1)).reads

end
end Rank.PairScan
