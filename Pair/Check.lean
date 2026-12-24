import Pair.Parser
import Pair.Positive

/-!
# Ordinary printed proofs with the pair-and-carry balance algorithm

The zero-level scan and the rank scan are kept separate. Both call the
same census. The bounded definitions are obtained from the two direct
compilations. The comparison with earlier parsers enters at replay.
-/
namespace Rank.PairScan
open SIT SIT.FragBuss SIT.Semantics SIT.FragPositive SIT.FragLengthGraph
noncomputable section

namespace Zero

open SIT.Sharp

def exam : Matcher.Exam := fun m =>
  ⟨census.form m,fun w => w.isName,Syntax.matrix census lengthF m⟩

def proof : Relation := ordinary (Matcher.labels exam)

theorem defined : Matcher.Tests exam :=
  ⟨fun h => census.form_def h,fun h => h.isName,fun h => Syntax.matrix_def census lengthF h⟩

def rep : Representation proof := Classical.choice defined.representation

theorem proof_eq : proof = Syntax.proof := by
  unfold proof exam
  rw [census_eq]
  rfl

theorem reads : Exact Syntax.proof rep.test.check :=
  proof_eq ▸ rep.reads

end Zero

def posRep (j : ℕ) : FragU.Representation (Positive.check census (j+1)) :=
  Classical.choice (Positive.representsDirect census (j+1))

def test : ℕ → Graph.Test
  | 0 => Zero.rep.test
  | j+1 => (posRep j).test

def arithmetic : ℕ → Formula
  | 0 => Zero.rep.functional
  | j+1 => (posRep j).functional

variable {D : Type} {R : Ops D} {i : ℕ}

def algorithm : (i : ℕ) → R.Models i → D → D → Prop
  | 0,H => Zero.proof (.ofModels H)
  | j+1,H => Positive.check census (j+1) (FragCheck.Concrete.model H (Nat.succ_pos j))

theorem bounded (i : ℕ) : (arithmetic i).bounded = true := by
  cases i with
  | zero => exact Zero.rep.bounded
  | succ j => exact (posRep j).bounded

theorem structural (H : R.Models i) : DefinesTwo R (algorithm i H) (arithmetic i) := by
  cases i with
  | zero => exact Zero.rep.correct (.ofModels H)
  | succ j => exact (posRep j).correct (FragCheck.Concrete.model H (Nat.succ_pos j))

theorem relational (H : R.Models i) (σ : Val D) :
    R.graphs.sat σ (test i).check ↔ algorithm i H (σ 3) (σ 2) := by
  cases i with
  | zero => exact Zero.rep.reads (.ofModels H) σ
  | succ j => exact (posRep j).reads (FragCheck.Concrete.model H (Nat.succ_pos j)) σ

theorem agree (H : R.Models i) (σ τ : Val D) (p : τ 0 = σ 3) (a : τ 1 = σ 2) :
    R.graphs.sat σ (test i).check ↔ R.sat τ (arithmetic i) := by
  rw [(structural H).2 τ,p,a]
  exact relational H σ

theorem standard_codes (H : R.Models i) (σ : Val D) {p a : ℕ}
    (ep : σ 3 = H.ring.emb p) (ea : σ 2 = H.ring.emb a) :
    R.graphs.sat σ (test i).check ↔ checkCode i p a = true := by
  cases i with
  | zero =>
    refine (Zero.reads (.ofModels H) σ).trans ?_
    rw [ep,ea]
    exact Sharp.Syntax.standard (.ofModels H) p a
  | succ j =>
    have l := Nat.succ_pos j
    refine (Positive.reads census_eq l (posRep j).reads H (length_meaning H l) σ).trans ?_
    rw [ep,ea]
    exact FragCheck.GuardBridge.standard H l FragU.cleanLength (length_meaning H l) p a

end
end Rank.PairScan
