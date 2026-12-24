import Delivery
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Diagnostics only. No theorem in Delivery imports this file. -/
open Lean

#check SIT.IDelta0_proves_SIT_H
#check Rank.PairScan.structural
#check Rank.PairScan.uniform_replay
#check Rank.PairScan.T_compare
#check Rank.PairScan.T_sit
#check Rank.PairScan.fixed_separation
#check Rank.PairScan.test_separation
#check Rank.Face.whole_counter
#check Rank.Face.flat_not_d2
#check Rank.PairScan.lower_with_d3

#check Rank.Whole.flat_to_segmented_check
#check Rank.Whole.segmented_not_flat
#check Rank.Segmented.fixed_separation
#check Rank.Segmented.d3_separation
#check Rank.Segmented.traces
#check Rank.Segmented.imp_iff
#check Rank.Joint.traces
#check Rank.Joint.boolean_iff
#check Rank.Joint.common_countermodel
#check Rank.Joint.incomparable_safe
#check Rank.Joint.consistency_strict
#check Rank.Joint.four_outcomes

#check SIT.Modal.uniform
#check SIT.Modal.joint_logic
#check SIT.Modal.flat_logic
#check SIT.Modal.segmented_logic
#check SIT.Modal.simultaneous
#check SIT.Modal.global_realisation
#check SIT.Parikh.parikh
#check SIT.Parikh.H_local_derivation
#check SIT.Parikh.T_local_d3_bound
#check SIT.Parikh.linear_bits
#check SIT.Parikh.quote_length
#check SIT.Parikh.H_no_total
#check SIT.Parikh.H_obstruction
#check SIT.Parikh.T_obstruction
#check SIT.Parikh.S_obstruction
#check SIT.Parikh.BoxGraph.standard_graph
#check SIT.Parikh.BoxGraph.H_actual
#check SIT.Parikh.BoxGraph.T_actual
#check SIT.Parikh.BoxGraph.D_actual
#check SIT.Parikh.H_sigma1_bounding
#check SIT.Parikh.graph_only_obstruction
#check SIT.Parikh.BoxGraph.H_independent
#check SIT.Parikh.BoxGraph.T_independent
#check SIT.Parikh.BoxGraph.D_independent
#check SIT.Parikh.BoxGraph.T_D_independent
#check SIT.Presentation.h_provable_iff
#check SIT.Presentation.h_functional
#check SIT.Presentation.MSP.functional
#check SIT.Presentation.s_exact
#check SIT.Presentation.strict_comparison

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let tests : Array (Name × Array Name) := #[
    (`SIT.Parikh.BoxGraph.H_independent, #[`SIT.Parikh.BoxGraph.H_true, `SIT.Parikh.BoxGraph.H_actual]),
    (`SIT.Parikh.BoxGraph.T_D_independent, #[`SIT.Parikh.BoxGraph.D_true, `SIT.Parikh.BoxGraph.T_segmented]),
    (`SIT.Parikh.BoxGraph.H_actual, #[`SIT.Parikh.BoxGraph.standard_graph, `SIT.Parikh.H_no_total, `SIT.Parikh.parikh]),
    (`SIT.Parikh.BoxGraph.T_segmented, #[`SIT.Parikh.T_on_S_no_total, `SIT.Parikh.BoxGraph.MSP_means, `SIT.Parikh.BoxGraph.literal_MSP]),
    (`SIT.Modal.joint_logic, #[`SIT.Modal.realise, `SIT.Modal.canonical, `SIT.Modal.truth_lemma, `SIT.Modal.star_injective, `SIT.Modal.delta_unprovable, `SIT.Modal.nextY, `Rank.Joint.traces, `Rank.Face.distinguish]),
    (`SIT.Modal.global_realisation, #[`SIT.Modal.realise, `Blocks.Compact.compactness]),
    (`SIT.Modal.simultaneous, #[`SIT.Modal.uniform, `SIT.Modal.downFlat, `SIT.Modal.downSeg]),
    (`SIT.Presentation.h_provable_iff, #[`SIT.Presentation.induction_iff, `SIT.Presentation.interval_matrix, `SIT.Presentation.matrix_sat]),
    (`SIT.Presentation.strict_comparison, #[`SIT.Presentation.counterexample, `SIT.Presentation.means_iff_total, `SIT.Presentation.sound_length, `Rank.Face.no_large_field]),
    (`SIT.Presentation.s_exact, #[`SIT.Presentation.MSP.s_iff, `SIT.Presentation.means_iff_total]),
    (`SIT.Parikh.H_local_derivation, #[`SIT.Parikh.parikh, `SIT.Parikh.local_bounding, `SIT.Presentation.h_provable_iff]),
    (`SIT.Parikh.T_local_d3_bound, #[`SIT.Parikh.parikh, `SIT.Parikh.local_bounding]),
    (`SIT.Parikh.H_obstruction, #[`SIT.Parikh.H_graph, `SIT.Parikh.H_no_total, `SIT.Parikh.unary_gap, `SIT.Parikh.quote_length, `SIT.Parikh.parikh]),
    (`SIT.Parikh.S_obstruction, #[`SIT.Parikh.MSP_graph, `SIT.Parikh.unary_obstruction, `SIT.Parikh.parikh]),
    (`SIT.IDelta0_proves_SIT_H, #[`SIT.OrdinaryH.sit, `SIT.OrdinaryH.polynomial]),
    (`Rank.PairScan.T_sit, #[
      `Rank.PairScan.test, `Rank.PairScan.Zero.rep, `Rank.PairScan.posRep,
      `Rank.PairScan.Positive.representsDirect, `Rank.PairScan.Positive.forms_def,
      `Rank.PairScan.Positive.invariant, `Rank.PairScan.census, `Rank.PairScan.read,
      `Rank.PairScan.value_def, `Rank.PairScan.value_bounds, `Rank.PairScan.value_iff,
      `Rank.PairScan.make_tape, `Rank.PairScan.make_answer, `Rank.PairScan.totals,
      `SIT.Sharp.bitRec, `SIT.Sharp.Ordinary.invariant, `SIT.Sharp.Replay.supply,
      `SIT.FragPositive.T, `Rank.PairScan.Positive.polynomial]),
    (`Rank.PairScan.fixed_separation, #[
      `Rank.Whole.T_on_S, `Rank.Face.whole_lower, `Rank.Face.whole_counter,
      `Rank.Print.witness, `Rank.Print.shortest, `Rank.Face.supply,
      `Rank.Face.flat_necessary, `Rank.Face.whole_export, `SIT.Sharp.Recast.Direct.ambient]),
    (`Rank.Segmented.fixed_separation, #[
      `Rank.Print.T_on_S, `Rank.Face.s_negative, `Rank.Segmented.obstruction,
      `Rank.Gap.Check.ObstructionReady.supply, `Rank.Face.supply, `Rank.Gap.Check.stock,
      `Rank.Gap.Check.standard_spec, `Rank.Gap.Check.specCertified, `Rank.Gap.Check.accepts_spec,
      `Rank.Gap.Check.label_words, `Rank.Gap.Check.win, `Rank.Gap.Check.Diagonal.refute,
      `Rank.Gap.Check.finite_challenges, `Rank.Ultra.clean, `Rank.Gap.Check.catalog,
      `Rank.Gap.Check.prepare, `Rank.Gap.Check.no_short_from, `Rank.Print.slice,
      `Rank.Warp.Trim.prune, `Rank.Face.short_tail]),
    (`Rank.Joint.traces, #[
      `Rank.Joint.twin, `Rank.Joint.simultaneous, `Rank.Joint.extend,
      `Rank.Whole.flat_to_segmented, `Rank.Face.flat_modest, `Rank.Face.Landscape.admit_flat,
      `Rank.Print.from_nil, `Rank.Engine.laws, `Rank.Gap.Check.win,
      `Rank.Gap.Check.no_short_from, `Rank.Face.short_tail]),
    (`Rank.Joint.incomparable_safe, #[`Rank.Joint.flat_only, `Rank.Joint.segmented_only,
      `Rank.Face.distinguish, `Rank.Joint.realize]),
    (`Rank.PairScan.test_separation, #[`Rank.Face.distinguish, `Rank.PairScan.T_compare_pind])]
  for (target, required) in tests do
    unless env.contains target do throwError "Unknown declaration {target}"
    let (_, deps) := ((CollectAxioms.collect target).run env).run {}
    for n in deps.axioms do
      unless allowed.contains n do throwError "Unexpected axiom {n} for {target}"
    for n in required do
      unless deps.visited.contains n do throwError "Missing dependency {n} for {target}"
    logInfo m!"Passed {target} with {deps.axioms}. Verified dependencies {required}"
  let more : Array Name := #[
    `SIT.Modal.soundness,
    `SIT.Modal.extend,
    `SIT.Modal.every,
    `SIT.Modal.canonical,
    `SIT.Modal.witness_sentences,
    `SIT.Modal.arithmetic,
    `SIT.Modal.different,
    `SIT.Modal.recoverBox,
    `SIT.Modal.noTheta,
    `SIT.Modal.noDelta,
    `SIT.Modal.star_injective,
    `SIT.Modal.theta_unprovable,
    `SIT.Modal.delta_unprovable,
    `SIT.Modal.truth_lemma,
    `SIT.Modal.build,
    `SIT.Modal.nextY,
    `SIT.Modal.reflect_next,
    `SIT.Modal.realise,
    `SIT.Modal.uniform,
    `SIT.Modal.joint_logic,
    `SIT.Modal.flat_logic,
    `SIT.Modal.segmented_logic,
    `SIT.Modal.simultaneous,
    `SIT.Modal.global_realisation,
    `SIT.Presentation.matrix_sat,
    `SIT.Presentation.interval_matrix,
    `SIT.Presentation.induction_iff,
    `SIT.Presentation.h_expansion,
    `SIT.Presentation.h_provable_iff,
    `SIT.Presentation.h_functional,
    `SIT.Presentation.MSP.s_iff,
    `SIT.Presentation.MSP.t_iff,
    `SIT.Presentation.MSP.functional,
    `SIT.Presentation.sound_length,
    `SIT.Presentation.means_iff_total,
    `SIT.Presentation.total_iff_rel,
    `SIT.Presentation.counterexample,
    `SIT.Presentation.pind_separation,
    `SIT.Presentation.s_exact,
    `SIT.Presentation.strict_comparison,
    `SIT.Parikh.parikh,
    `SIT.Parikh.successor_stable,
    `SIT.Parikh.polynomial_stable,
    `SIT.Parikh.full_stable,
    `SIT.Parikh.local_bounding,
    `SIT.Parikh.total_bounding,
    `SIT.Parikh.quote_length,
    `SIT.Parikh.unary_gap,
    `SIT.Parikh.linear_bits,
    `SIT.Parikh.unary_obstruction,
    `SIT.Parikh.H_local_d3_bound,
    `SIT.Parikh.H_local_derivation,
    `SIT.Parikh.H_no_uniform,
    `SIT.Parikh.H_no_total,
    `SIT.Parikh.H_graph,
    `SIT.Parikh.H_obstruction,
    `SIT.Parikh.T_local_d3_bound,
    `SIT.Parikh.T_no_uniform,
    `SIT.Parikh.T_no_total,
    `SIT.Parikh.T_obstruction,
    `SIT.Parikh.S_obstruction,
    `SIT.Parikh.F_no_total,
    `SIT.Parikh.D_no_total,
    `SIT.Parikh.T_on_S_no_total,
    `SIT.Parikh.BoxGraph.sigma,
    `SIT.Parikh.BoxGraph.standard_graph,
    `SIT.Parikh.BoxGraph.literal_graph,
    `SIT.Parikh.BoxGraph.literal_MSP,
    `SIT.Parikh.MSP_compilation,
    `SIT.Parikh.BoxGraph.H_standard,
    `SIT.Parikh.BoxGraph.MSP_standard,
    `SIT.Parikh.BoxGraph.H_actual,
    `SIT.Parikh.BoxGraph.T_actual,
    `SIT.Parikh.BoxGraph.F_actual,
    `SIT.Parikh.BoxGraph.D_actual,
    `SIT.Parikh.BoxGraph.T_flat,
    `SIT.Parikh.BoxGraph.T_segmented,
    `SIT.Parikh.BoxGraph.H_true,
    `SIT.Parikh.BoxGraph.T_true,
    `SIT.Parikh.BoxGraph.F_true,
    `SIT.Parikh.BoxGraph.D_true,
    `SIT.Parikh.BoxGraph.H_independent,
    `SIT.Parikh.BoxGraph.T_independent,
    `SIT.Parikh.BoxGraph.F_independent,
    `SIT.Parikh.BoxGraph.D_independent,
    `SIT.Parikh.BoxGraph.T_F_independent,
    `SIT.Parikh.BoxGraph.T_D_independent,
    `SIT.Parikh.sigma1_bounding,
    `SIT.Parikh.H_sigma1_bounding,
    `SIT.Parikh.graph_only_obstruction,
    `SIT.OrdinaryH.functional,
    `SIT.OrdinaryH.check_iff,
    `SIT.OrdinaryH.fixed_point,
    `SIT.OrdinaryH.arbitrary_words,
    `SIT.OrdinaryH.uniform_sit,
    `SIT.OrdinaryH.checked,
    `SIT.OrdinaryH.consistency_unprovable,
    `SIT.Sharp.php,
    `SIT.Sharp.compressedCount,
    `Rank.Segmented.traces,
    `Rank.Segmented.fixed_separation,
    `Rank.Segmented.d3_separation,
    `Rank.Segmented.countermodel,
    `Rank.Segmented.negative,
    `Rank.Segmented.S_sit_independent,
    `Rank.Segmented.S_con_independent,
    `Rank.Segmented.S_d3_independent,
    `Rank.Segmented.boolean_iff,
    `Rank.Segmented.imp_iff,
    `Rank.Segmented.d3_iff,
    `Rank.Segmented.con_no_box,
    `Rank.Whole.flat_to_segmented_check,
    `Rank.Whole.flat_to_segmented,
    `Rank.Whole.segmented_not_flat_check,
    `Rank.Whole.segmented_not_flat,
    `Rank.Joint.traces,
    `Rank.Joint.flat_traces,
    `Rank.Joint.boolean_iff,
    `Rank.Joint.flat_imp_flat,
    `Rank.Joint.segmented_imp_flat,
    `Rank.Joint.flat_imp_segmented,
    `Rank.Joint.flat_d3_iff,
    `Rank.Joint.flat_gen_iff,
    `Rank.Joint.common_countermodel,
    `Rank.Joint.flat_d3_independent,
    `Rank.Joint.flat_only,
    `Rank.Joint.segmented_only,
    `Rank.Joint.incomparable,
    `Rank.Joint.incomparable_safe,
    `Rank.Joint.consistency_strict,
    `Rank.Joint.four_outcomes,
    `Rank.Engine.d2,
    `Rank.Engine.generalization,
    `Rank.Print.T_on_S_d3,
    `Rank.PairScan.trace_with_d3,
    `Rank.PairScan.lower_with_d3,
    `SIT.OrdinaryH.polynomial,
    `SIT.OrdinaryH.d3,
    `SIT.OrdinaryH.bounded_functional,
    `Rank.PairScan.make_tape,
    `Rank.PairScan.totals,
    `Rank.PairScan.make_answer,
    `Rank.PairScan.value_iff,
    `Rank.PairScan.value_def,
    `Rank.PairScan.count_eq,
    `Rank.PairScan.bounded,
    `Rank.PairScan.structural,
    `Rank.PairScan.relational,
    `Rank.PairScan.agree,
    `Rank.PairScan.standard_codes,
    `Rank.PairScan.implements,
    `Rank.PairScan.transfer,
    `Rank.PairScan.T_replay,
    `Rank.PairScan.T_d1,
    `Rank.PairScan.T_d2,
    `Rank.PairScan.T_d3,
    `Rank.PairScan.T_sit,
    `Rank.PairScan.T_checked,
    `Rank.PairScan.T_compare,
    `Rank.PairScan.uniform_replay,
    `Rank.PairScan.functional_sit,
    `Rank.PairScan.T_compare_whole,
    `Rank.PairScan.T_compare_segmented,
    `Rank.PairScan.T_compare_pind,
    `Rank.PairScan.different_model,
    `Rank.PairScan.fixed_separation,
    `Rank.PairScan.test_separation,
    `Rank.Whole.T_sit,
    `Rank.Positive.T_sit,
    `Rank.Whole.T_on_S,
    `Rank.Whole.T_on_S_d3,
    `Rank.Print.T_on_S,
    `Rank.Whole.calibrated,
    `Rank.Whole.d1,
    `Rank.Face.whole_lower,
    `Rank.Face.whole_counter,
    `Rank.Face.flat_trace,
    `Rank.Face.flat_not_d2,
    `Rank.Face.distinguish,
    `Rank.Engine.laws,
    `Rank.PairScan.S_sit_independent,
    `Rank.PairScan.S_con_independent,
    `Rank.PairScan.S_comparison_independent,
    `Rank.PairScan.T_con_independent]
  for n in more do
    unless env.contains n do throwError "Unknown declaration {n}"
  let (_, allDeps) := ((more.forM CollectAxioms.collect).run env).run {}
  for n in allDeps.axioms do
    unless allowed.contains n do throwError "Unexpected axiom {n} in the combined audit"
  logInfo m!"Combined audit of {more.size} targets passed with {allDeps.axioms}"
  logInfo m!"Verified {more}"

#print axioms Rank.PairScan.T_sit
#print axioms Rank.PairScan.uniform_replay
#print axioms Rank.PairScan.fixed_separation
#print axioms Rank.PairScan.test_separation
#print axioms Rank.Segmented.fixed_separation
#print axioms Rank.Segmented.d3_separation
#print axioms Rank.Joint.traces
#print axioms Rank.Joint.boolean_iff
#print axioms Rank.Joint.common_countermodel
#print axioms Rank.Joint.incomparable_safe
#print axioms Rank.Joint.four_outcomes

#print axioms SIT.Parikh.BoxGraph.H_independent
#print axioms SIT.Parikh.BoxGraph.T_D_independent
#print axioms SIT.Parikh.BoxGraph.H_actual
#print axioms SIT.Parikh.BoxGraph.T_segmented
#print axioms SIT.Modal.joint_logic
#print axioms SIT.Modal.global_realisation
#print axioms SIT.Modal.simultaneous
#print axioms SIT.Presentation.h_provable_iff
#print axioms SIT.Presentation.strict_comparison
#print axioms SIT.Presentation.s_exact
#print axioms SIT.Parikh.H_local_derivation
#print axioms SIT.Parikh.T_local_d3_bound
#print axioms SIT.Parikh.H_obstruction
#print axioms SIT.Parikh.S_obstruction
