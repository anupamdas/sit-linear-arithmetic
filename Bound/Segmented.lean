import Bound.Fragments
import Rank.WholeCross

/-! # The obstruction for the literal S checkers F and D

The non-provability proof uses just the T₀ models for S, hence needs no
converse presentation theorem for unrestricted functional sharp PIND.
-/
namespace SIT.Parikh
open Semantics FragBuss Words
noncomputable section

variable {P f : Formula} {j : ℕ} {t : Graph.Test} {G : Fm}

theorem S_accept (e : Blocks.Calibrated P Blocks.S) (n : ℕ) :
    reads standard P 0 (proofCode [kLine n]) (code (kLine n)) := by
  apply (Blocks.calibrated_S.mp e _ _).mpr
  exact Blocks.raw_iff.mpr ⟨_,kLine n,rfl,rfl,Blocks.checks_iff.mpr
    ⟨[],rfl,.snoc .nil (.ax (Or.inl (FragCalc.Ax.k _ _)))⟩⟩

theorem S_no_uniform (t : Graph.Test) {C : Theory} (c : Stable C) (m : C standard)
    (e : Blocks.Calibrated P Blocks.S) (h : P.bounded = true)
    (g : Sigma f) (sound : NamesBox t f j) :
    ¬TotalReplay C P f 0 j :=
  unary_obstruction t c m h g (S_accept e) sound

theorem S_test (i : ℕ) (u : Blocks.Reads P t.check)
    {D : Type} (R : Ops D) (r : R.Models i) (p x : D) :
    reads R P 0 p x ↔ FragModal.TestAt t R.graphs p x :=
  (u.test ⟨D,R,r.toBasic,Sharp.means_length (r.weaken (Nat.zero_le i))⟩ p x).symm

theorem S_no_total (e : Blocks.Calibrated P Blocks.S) (h : P.bounded = true)
    (u : Blocks.Reads P t.check) (g : Sigma f) (rep : Represents (successor 0) G f j)
    (sound : NamesBox t f j) :
    ¬Blocks.Proves Blocks.S (totalSentence t G) := by
  intro valid
  apply no_valid_total (S_no_uniform t (successor_stable 0) (standard_models 0) e h g sound)
    (S_test 0 u) rep
  intro D R r
  exact Blocks.sound ((Blocks.models_iff r.toBasic (Sharp.means_length r)).mpr
    (Blocks.polynomial_of_successor r)) valid

theorem T_on_S_no_total (i : ℕ) (e : Blocks.Calibrated P Blocks.S) (h : P.bounded = true)
    (u : Blocks.Reads P t.check) (hw : G.WF) (g : Sigma f) (rep : Represents (successor i) G f j)
    (sound : NamesBox t f j) :
    ¬(FragPositive.T i).Proves (totalSentence t G) := by
  intro valid
  exact no_valid_total (S_no_uniform t (successor_stable i) (standard_models i) e h g sound)
    (S_test i u) rep ((Rank.PairScan.Functional.equivalent i (total_wf _ hw)).mp valid)

theorem F_no_total (g : Sigma f) (rep : Represents (successor 0) G f j)
    (sound : NamesBox (Blocks.Parser.Flat.printed .pind) f j) :
    ¬Blocks.Proves Blocks.S (totalSentence (Blocks.Parser.Flat.printed .pind) G) :=
  S_no_total Rank.Whole.calibrated (Blocks.Parser.Flat.bounded _) (Blocks.Parser.Flat.reads _)
    g rep sound

theorem D_no_total (g : Sigma f) (rep : Represents (successor 0) G f j)
    (sound : NamesBox (Blocks.Parser.printed .pind) f j) :
    ¬Blocks.Proves Blocks.S (totalSentence (Blocks.Parser.printed .pind) G) :=
  S_no_total Rank.Print.calibrated (Blocks.Parser.bounded _) (Blocks.Parser.reads _) g rep sound

end
end SIT.Parikh
