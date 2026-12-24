import Modal.Global
import Equiv.Comparison
import Bound.Exact
import SIT.OrdinarySIT
import Pair.Bound
import Pair.Trace
import Rank.TwinOutcomes

/-! # Entry points of the article

* `SIT.IDelta0_proves_SIT_H` and `SIT.OrdinaryH.polynomial` concern IΔ₀.
* `Rank.PairScan.T_sit` and `Rank.PairScan.uniform_replay` concern T^i_1.
* `Rank.PairScan.fixed_separation` concerns one S^0_1 consistency sentence
  with the whole-word proof checker. It does not concern the pair checker.
* `Rank.PairScan.test_separation` concerns one universal checker comparison.

* `Rank.PairScan.lower_with_d3` allows all standard D3 and boxed
  generalisation instances as additional premises, keeping the S box fixed.

* `Rank.Segmented.fixed_separation` and `Rank.Segmented.d3_separation`
  keep the segmented S checker fixed as the proving theory varies.
* `Rank.Joint.traces` and `Rank.Joint.boolean_iff` characterise both boxes
  together. `Rank.Joint.incomparable_safe` separates the SIT sentences in
  both directions, even under segmented consistency.
* `Rank.Joint.four_outcomes` checks all four rows of the comparison table.

* `SIT.Parikh.H_local_derivation`, `SIT.Parikh.T_local_d3_bound` extract bounds.
* `SIT.Parikh.H_obstruction` and its counterparts concern unary total replay.
* `SIT.Presentation.h_functional` and `SIT.Presentation.MSP.functional`
  give the functional translations. See `s_exact` and `strict_comparison`.
* `SIT.Modal.joint_logic`, `SIT.Modal.simultaneous` and
  `SIT.Modal.global_realisation` cover arbitrary nesting.

The audit is a separate client of this library.
-/
