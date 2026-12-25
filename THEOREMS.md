# From the paper to Lean

[Paper](Article/main.pdf) · [Project overview](README.md) · [Reproduction](REPRODUCING.md) · [Verification](verification/README.md)

This guide follows the numbered results in **research pre-release v0.1**. Page numbers refer to the distributed PDF. To inspect a result, follow its declaration link, or import [Delivery](Delivery.lean) and use `#check` with the full name. The [253-entry index](verification/locations.tsv) lists each declaration, file and starting line as reported by Lean. The [types](verification/types.txt) are in the same order. Some source ranges begin at a documentation comment.

## How to read the statements

* [`SIT.Provable`](SIT/Hilbert.lean#L64) is the existence of an ordinary finite Hilbert derivation. [`SIT.IDelta0Proves`](SIT/Formulation.lean#L8) fixes the axioms. [`SIT.SITFormula`](SIT/Formulation.lean#L10) builds an object-language formula from a proof test. The internal theorem [`SIT.IDelta0_proves_SIT_H`](SIT/OrdinarySIT.lean#L73) combines these with [`SIT.OrdinaryH.checker`](SIT/OrdinaryChecker.lean#L26).
* A statement about all models uses satisfaction. A conclusion saying a formula is derivable uses a syntactic relation. Completeness can prove that such a derivation exists without enumerating its lines. The comparisons with the functional languages are at the level of validity in all their models.
* [`Blocks.S`](Blocks/Calculus.lean#L41) and [`Blocks.T`](Blocks/Calculus.lean#L42) specify the printed theories of Part II. In [`Blocks.Proves`](Blocks/Calculus.lean#L44) the first argument is the **proving theory**. In the proof predicates, `.pind` selects the **theory whose proofs are checked**. The latter remains fixed in Theorem 8.1.

## Part I · The third derivability condition

### Theorem 1.1 and §§5–6, pp. 1 and 16–31

A fixed target $A$ has a standard exponent $d$ for internal replay. The quantifiers over input and output proof codes are inside the theory. The quantifier choosing $d$ is outside it.

| Question | Lean declarations |
| --- | --- |
| What does the ordinary arithmetic test compute? | [`SIT.Checker.checkCode`](SIT/CodeCheck.lean#L18) · [`SIT.OrdinaryH.standard`](SIT/OrdinaryUniform.lean#L15) · [`SIT.OrdinaryH.check_iff`](SIT/OrdinaryChecker.lean#L38) |
| Where is the polynomial bound? | [`SIT.OrdinaryH.polynomial`](SIT/OrdinarySIT.lean#L15) · [`SIT.OrdinaryH.arbitrary_words`](SIT/OrdinarySIT.lean#L19) · [`SIT.OrdinaryH.bounded_functional`](SIT/OrdinarySIT.lean#L27) |
| How do the derivability conditions enter? | [`SIT.OrdinaryH.d1`](SIT/OrdinaryLaws.lean#L53) · [`SIT.OrdinaryH.d2`](SIT/OrdinaryLaws.lean#L56) · [`SIT.OrdinaryH.d3`](SIT/OrdinarySIT.lean#L34) · [`SIT.OrdinaryH.fixed_point`](SIT/OrdinaryChecker.lean#L51) |
| What is the internal conclusion? | [`SIT.OrdinaryH.sit`](SIT/OrdinarySIT.lean#L48) · [`SIT.IDelta0_proves_SIT_H`](SIT/OrdinarySIT.lean#L73) · [`SIT.OrdinaryH.functional_sit`](SIT/OrdinarySIT.lean#L67) |
| Is the result also expressed via the Boolean checker? | [`SIT.OrdinaryH.checked`](SIT/OrdinarySIT.lean#L59) |
| What is the separate external unprovability result? | [`SIT.OrdinaryH.consistency_unprovable`](SIT/OrdinarySIT.lean#L62) |
| Which checker is used for successor induction? | [`Rank.PairScan.test`](Pair/Check.lean#L42) · [`Rank.PairScan.algorithm`](Pair/Check.lean#L52) · [`Rank.PairScan.arithmetic`](Pair/Check.lean#L46) · [`Rank.PairScan.structural`](Pair/Check.lean#L61) · [`Rank.PairScan.relational`](Pair/Check.lean#L66) |
| What is proved at every standard level, including zero? | [`Rank.PairScan.uniform_replay`](Pair/Bound.lean#L132) · [`Rank.PairScan.T_d1`](Pair/Result.lean#L35) · [`Rank.PairScan.T_d2`](Pair/Result.lean#L43) · [`Rank.PairScan.T_d3`](Pair/Result.lean#L52) · [`Rank.PairScan.T_sit`](Pair/Result.lean#L56) |
| How is the successor conclusion read? | [`Rank.PairScan.T_checked`](Pair/Result.lean#L60) · [`Rank.PairScan.functional_sit`](Pair/Bound.lean#L151) |

### Logical and arithmetic presentations, pp. 4–12 and 64–65

| Paper | Formal comparison or construction |
| --- | --- |
| Lemma 2.1 · Completeness and auxiliary predicates | [`SIT.Canon.complete`](SIT/Canonical.lean#L138) · [`SIT.FragCalc.complete_aux`](SIT/FragCalcCanonical.lean#L260) · [`Blocks.Compact.compactness`](Blocks/Compact.lean#L100) |
| Theorem 3.1 · Term bounds and induction | [`SIT.Presentation.interval_matrix`](Equiv/Arithmetic.lean#L53) · [`SIT.Presentation.matrix_sat`](Equiv/Bounded.lean#L57) · [`SIT.Presentation.induction_iff`](Equiv/Arithmetic.lean#L82) |
| Theorem 3.1 · Both readings of $H$ | [`SIT.Presentation.h_expansion`](Equiv/Arithmetic.lean#L107) · [`SIT.Presentation.h_provable_iff`](Equiv/Arithmetic.lean#L117) · [`SIT.Presentation.h_functional`](Equiv/Unbounded.lean#L190) |
| Theorem 3.2 · Correctness and totality of the geometric length relation | [`SIT.Presentation.sound_length`](Equiv/Comparison.lean#L15) · [`SIT.Presentation.means_iff_total`](Equiv/Comparison.lean#L19) · [`SIT.Presentation.total_iff_rel`](Equiv/Comparison.lean#L39) |
| Theorem 3.5 · Comparisons for MSP | [`SIT.Presentation.MSP.t_iff`](Equiv/MSP.lean#L108) · [`SIT.Presentation.MSP.s_iff`](Equiv/MSP.lean#L96) · [`SIT.Presentation.MSP.functional`](Equiv/MSP.lean#L114) · [`SIT.Presentation.s_exact`](Equiv/Comparison.lean#L45) |
| Proposition 3.6 · Positive levels and MSP elimination | [`SIT.FragBuss.Ops.models_iff_shiftRec`](SIT/FragMSPRec.lean#L113) · [`SIT.FragBuss.Elim.sigma`](SIT/FragMSPConservative.lean#L18) · [`SIT.FragBuss.Ops.PlainRecursion.unique_expansion`](SIT/FragMSPConservative.lean#L66) · [`SIT.FragBuss.Ops.conservative`](SIT/FragMSPConservative.lean#L71) |
| Theorem A.1 · Bare functional sharp PIND can lack a length certificate | [`SIT.Presentation.counterexample`](Equiv/SeparateLength.lean#L63) · [`SIT.Presentation.strict_comparison`](Equiv/Comparison.lean#L53) |

### The construction, pp. 12–31

| Paper | Formal ingredients |
| --- | --- |
| Section 4 · Recognition over ordinary arithmetic | [`SIT.Scan.correct`](SIT/ScanCount.lean#L41) · [`SIT.OrdinaryH.functional`](SIT/OrdinaryChecker.lean#L32) · [`SIT.OrdinaryH.check_iff`](SIT/OrdinaryChecker.lean#L38) |
| Lemmas 5.2–5.4 · Safe recursion, counting and small intervals | [`SIT.Sharp.bitRec`](SIT/SharpRec.lean#L204) · [`SIT.Sharp.compressedCount`](SIT/SharpCount.lean#L9) · [`SIT.Sharp.php`](SIT/SharpPHP.lean#L16) |
| Lemma 5.5 and Proposition 5.6 · Pair halving and comparison | [`Rank.PairScan.make_tape`](Pair/Tape.lean#L71) · [`Rank.PairScan.totals`](Pair/Rows.lean#L33) · [`Rank.PairScan.make_answer`](Pair/Answer.lean#L65) · [`Rank.PairScan.value_iff`](Pair/Answer.lean#L105) · [`Rank.PairScan.value_def`](Pair/Define.lean#L29) · [`Rank.PairScan.Positive.representsDirect`](Pair/Positive.lean#L236) · [`Rank.PairScan.T_compare`](Pair/Result.lean#L68) |
| Section 6 · Literal template instantiation | [`SIT.stable_template`](SIT/Stable.lean#L139) · [`SIT.Stable.rewrap_context`](SIT/Stable.lean#L216) · [`SIT.FragCalc.stable_template`](SIT/FragCalcTemplate.lean#L170) |
| Section 6 · Replay, the scale reserve and the positive ranks | [`SIT.Sharp.Replay.supply`](SIT/SharpSIT.lean#L20) · [`SIT.ModelMark.Tree.reserve_step`](SIT/ModelCredits.lean#L137) · [`SIT.ModelTable.construct`](SIT/ModelTable.lean#L226) · [`SIT.FragTable.stageSig`](SIT/FragTableBuild.lean#L53) · [`SIT.FragPositive.polynomial`](SIT/FragPositiveSIT.lean#L30) |

### Bounding and uniformity, pp. 31–35

Theorem 7.3 concerns returning the **literal** code of the boxed conclusion with the fixed unary quotation. In Corollary 7.5 the graph is concrete. In particular the unprovability result is paired with standard truth.

| Paper | Lean declarations |
| --- | --- |
| Lemma 7.1 · Hypotheses, cuts and bounding | [`SIT.Parikh.parikh`](Bound/Bounding.lean#L38) · [`SIT.Parikh.sigma1_bounding`](Bound/Exact.lean#L167) · [`SIT.Parikh.H_sigma1_bounding`](Bound/Exact.lean#L189) |
| Corollary 7.2 · Local D3 forces a polynomial code bound | [`SIT.Parikh.H_local_derivation`](Bound/Derivations.lean#L16) · [`SIT.Parikh.T_local_d3_bound`](Bound/Fragments.lean#L22) · [`SIT.Parikh.linear_bits`](Bound/Unary.lean#L72) |
| Theorem 7.3 · Unary growth and the graph alone | [`SIT.Parikh.quote_length`](Bound/Unary.lean#L22) · [`SIT.Parikh.unary_gap`](Bound/Unary.lean#L58) · [`SIT.Parikh.graph_only_obstruction`](Bound/Exact.lean#L205) |
| Theorem 7.3 · Total replay in the different theories | [`SIT.Parikh.H_no_total`](Bound/Ordinary.lean#L105) · [`SIT.Parikh.T_no_total`](Bound/Fragments.lean#L84) · [`SIT.Parikh.S_no_total`](Bound/Segmented.lean#L32) · [`SIT.Parikh.T_on_S_no_total`](Bound/Segmented.lean#L43) |
| Lemma 7.4 · The graph and its standard meaning | [`SIT.Parikh.BoxGraph.sigma`](Bound/Graph.lean#L102) · [`SIT.Parikh.BoxGraph.standard_graph`](Bound/Graph.lean#L105) |
| Corollary 7.5 · Tests for the proving theories | [`SIT.Parikh.BoxGraph.H_independent`](Bound/Exact.lean#L126) · [`SIT.Parikh.BoxGraph.T_independent`](Bound/Exact.lean#L131) |
| Corollary 7.5 · Fixed tests of $S$ proofs | [`SIT.Parikh.BoxGraph.F_independent`](Bound/Exact.lean#L135) · [`SIT.Parikh.BoxGraph.D_independent`](Bound/Exact.lean#L138) · [`SIT.Parikh.BoxGraph.T_F_independent`](Bound/Exact.lean#L142) · [`SIT.Parikh.BoxGraph.T_D_independent`](Bound/Exact.lean#L146) |

## Part II · Proof checking and provability logic

### Theorem 8.1, Proposition 9.3 and the end of §16, pp. 36–41 and 60

Theorem 8.1 (p. 36) treats the fixed $S=S^0_1(\mathrm{MSP})$ tests. Proposition 9.3 (p. 41) proves the upper bounds in $T_0$ and all $T_i=T^i_1(\mathrm{MSP})$. The proof of independence ends on p. 60. The flat and segmented tests recognise the same standard proof words. Each row below keeps the tested calculus fixed. A name in `Rank.PairScan` can still refer to the flat test, as in `fixed_separation`. Inspect the literal conclusion.

| Claim | Lean declarations |
| --- | --- |
| Flat test $F$ and standard correctness | [`Blocks.Parser.Flat.functional`](Blocks/Flat.lean#L81) · [`Blocks.Parser.Flat.printed`](Blocks/Flat.lean#L84) · [`Blocks.Parser.Flat.box`](Blocks/Flat.lean#L88) · [`Rank.Whole.calibrated`](Rank/WholeCross.lean#L22) |
| Segmented test $D$ and standard correctness | [`Blocks.Parser.functional`](Blocks/Formula.lean#L61) · [`Blocks.Parser.printed`](Blocks/Formula.lean#L69) · [`Blocks.Parser.box`](Blocks/Formula.lean#L77) · [`Rank.Print.calibrated`](Rank/Pind.lean#L44) |
| Inclusion, distribution and generalisation | [`Rank.Whole.flat_to_segmented_check`](Rank/IncludeFlat.lean#L38) · [`Rank.Engine.laws`](Rank/Closure.lean#L50) · [`Rank.Engine.d2`](Rank/Closure.lean#L53) · [`Rank.Engine.generalization`](Rank/Closure.lean#L57) |
| Mixed replay, D3 and the fixed sentences over the successor theories | [`SIT.Sharp.Recast.Direct.mixed`](Bridge/Mixed.lean#L59) · [`Rank.Whole.T_on_S_d3`](Rank/WholeCross.lean#L38) · [`Rank.Print.T_on_S_d3`](Rank/Cross.lean#L25) · [`Rank.Whole.T_on_S`](Rank/WholeCross.lean#L43) · [`Rank.Print.T_on_S`](Rank/Cross.lean#L30) |
| Agreement of the two tests in the stronger theories | [`Rank.PairScan.T_compare_pind`](Pair/Directory.lean#L43) · [`Rank.PairScan.test_separation`](Pair/Separation.lean#L60) |
| Flat SIT and D3 at flat consistency | [`Rank.PairScan.fixed_separation`](Pair/Separation.lean#L9) · [`Rank.PairScan.S_sit_independent`](Pair/Independence.lean#L21) · [`Rank.Joint.flat_d3_independent`](Rank/TwinInstances.lean#L62) |
| Segmented SIT and D3 at segmented consistency | [`Rank.Segmented.fixed_separation`](Rank/SegmentedResult.lean#L42) · [`Rank.Segmented.d3_separation`](Rank/SegmentedResult.lean#L46) · [`Rank.Segmented.S_sit_independent`](Rank/SegmentedResult.lean#L57) · [`Rank.Segmented.S_d3_independent`](Rank/SegmentedResult.lean#L60) |
| One model witnessing both failures | [`Rank.Joint.common_countermodel`](Rank/TwinInstances.lean#L56) |

### Theorems 1.2 and 10.1, pp. 2 and 42–60

A trace records what a model affirms about the provability of each standard formula. The joint classification allows formulas with free variables. For the later modal theorem, propositional variables are assigned sentences.

| Paper | Lean declarations |
| --- | --- |
| Theorem 10.1 · Exact joint classification | [`Rank.Joint.traces`](Rank/TwinTrace.lean#L67) · [`Rank.Joint.flat_traces`](Rank/TwinTrace.lean#L78) · [`Rank.Segmented.traces`](Rank/SegmentedResult.lean#L31) |
| Section 11 · Certificates, choice of threshold and coherent trimming | [`Rank.Gap.Check.standard_spec`](Rank/SourceLaws.lean#L18) · [`Rank.Print.slice`](Rank/Slice.lean#L80) · [`Rank.Warp.Trim.prune`](Rank/Trim.lean#L72) |
| Theorem 11.1 and Sections 12–13 · Diagonal argument and finite requests | [`Rank.Gap.Check.Diagonal.refute`](Rank/CheckRefute.lean#L47) · [`Rank.Gap.Check.win`](Rank/Win.lean#L20) · [`Rank.Gap.Check.finite_challenges`](Rank/WinDeny.lean#L67) · [`Rank.Gap.Check.no_short_from`](Rank/TrimReplay.lean#L21) · [`Rank.Gap.Check.stock`](Rank/Stock.lean#L52) |
| Sections 14–15 · Sparse substructures and logarithmic remainder | [`Rank.Face.supply`](Rank/WholeReduction.lean#L19) · [`Rank.Face.flat_necessary`](Rank/WholeDeny.lean#L36) · [`Rank.Face.flat_modest`](Rank/WholeModest.lean#L30) · [`Rank.Face.short_tail`](Rank/ShortTail.lean#L64) |
| Section 16 · Simultaneous construction and compactness | [`Rank.Joint.twin`](Rank/TwinStock.lean#L13) · [`Rank.Joint.extend`](Rank/TwinLists.lean#L56) · [`Rank.Joint.realize`](Rank/TwinTrace.lean#L33) |
| Corollaries 16.2–16.3 · Boolean criterion and the four implications | [`Rank.Joint.boolean_iff`](Rank/TwinLogic.lean#L43) · [`Rank.Joint.flat_imp_flat`](Rank/TwinLogic.lean#L56) · [`Rank.Joint.flat_imp_segmented`](Rank/TwinLogic.lean#L73) · [`Rank.Joint.segmented_imp_flat`](Rank/TwinLogic.lean#L67) · [`Rank.Segmented.imp_iff`](Rank/SegmentedLogic.lean#L97) |
| Corollary 16.4 · Consistency order, equal traces and all four outcomes | [`Rank.Joint.consistency_strict`](Rank/TwinOutcomes.lean#L11) · [`Rank.Joint.segmented_only`](Rank/TwinSeparation.lean#L25) · [`Rank.Joint.incomparable_safe`](Rank/TwinSeparation.lean#L47) · [`Rank.Joint.four_outcomes`](Rank/TwinOutcomes.lean#L21) |

### Theorem 17.1 and Corollary 17.4, pp. 60–63

For sentence substitutions the full nested logic has a single faithful arithmetic interpretation. Here `L` is syntactic derivability and `PL` quantifies over arithmetic substitutions. The formal language uses falsity, negation, implication and the two boxes.

| Step | Lean declarations |
| --- | --- |
| Calculus, interpretation and soundness | [`SIT.Modal.L`](Modal/System.lean#L39) · [`SIT.Modal.PL`](Modal/Truth.lean#L11) · [`SIT.Modal.soundness`](Modal/Truth.lean#L13) |
| Lemma 17.2 · Maximal extensions and canonical successors | [`SIT.Modal.extend`](Modal/System.lean#L113) · [`SIT.Modal.every`](Modal/System.lean#L133) · [`SIT.Modal.canonical`](Modal/System.lean#L142) |
| Literal substitution | [`SIT.Modal.theta`](Modal/Literal.lean#L17) · [`SIT.Modal.delta`](Modal/Literal.lean#L18) · [`SIT.Modal.witness`](Modal/Literal.lean#L19) · [`SIT.Modal.star`](Modal/Literal.lean#L29) |
| Lemma 17.3 · Separation and injectivity | [`SIT.Modal.different`](Modal/Literal.lean#L58) · [`SIT.Modal.recoverBox`](Modal/Literal.lean#L67) · [`SIT.Modal.star_injective`](Modal/Literal.lean#L105) · [`SIT.Modal.delta_unprovable`](Modal/Literal.lean#L150) |
| Truth lemma and finite depths | [`SIT.Modal.truth_lemma`](Modal/Truth.lean#L83) · [`SIT.Modal.nextY`](Modal/Truth.lean#L120) · [`SIT.Modal.reflect_next`](Modal/Truth.lean#L135) · [`SIT.Modal.realise`](Modal/Truth.lean#L142) |
| Theorem 17.1 · One substitution, all substitutions and global realisation | [`SIT.Modal.uniform`](Modal/Truth.lean#L150) · [`SIT.Modal.joint_logic`](Modal/Truth.lean#L154) · [`SIT.Modal.global_realisation`](Modal/Global.lean#L33) |
| Corollary 17.4 · Individual logics and simultaneous realisation | [`SIT.Modal.N`](Modal/System.lean#L40) · [`SIT.Modal.K`](Modal/System.lean#L41) · [`SIT.Modal.flat_logic`](Modal/Fragments.lean#L81) · [`SIT.Modal.segmented_logic`](Modal/Fragments.lean#L85) · [`SIT.Modal.simultaneous`](Modal/Fragments.lean#L89) |

## Further declarations in the audit and index

Together with the tables above, the links below cover all 253 entries in the index, including the 184 targets in the combined audit. The extra entries separate the steps of several proofs. For example, in Section 7 one can inspect standard truth and unprovability of the same total replay sentence separately.

### Presentations and replay · Sections 2–6 and Appendix A

| Topic | Lean declarations |
| --- | --- |
| Completeness for the fragments and the sharp PIND counterexample | [`SIT.FragCalc.complete`](SIT/FragCalcCanonical.lean#L275) · [`SIT.Presentation.pind_separation`](Equiv/SeparateLength.lean#L89) |
| Definability of a table stage and SIT under the structural reading hypothesis | [`SIT.ModelTable.stage_def`](SIT/ModelTable.lean#L107) · [`SIT.OrdinaryH.uniform_sit`](SIT/OrdinarySIT.lean#L56) |
| Tally and boundedness of the pair test | [`Rank.PairScan.count_eq`](Pair/Tally.lean#L24) · [`Rank.PairScan.bounded`](Pair/Check.lean#L56) |
| Agreement of presentations and standard codes | [`Rank.PairScan.agree`](Pair/Check.lean#L72) · [`Rank.PairScan.standard_codes`](Pair/Check.lean#L77) |
| Implementation, transfer and internal replay | [`Rank.PairScan.implements`](Pair/Result.lean#L15) · [`Rank.PairScan.transfer`](Pair/Result.lean#L20) · [`Rank.PairScan.T_replay`](Pair/Result.lean#L31) |
| Comparison with directories for successor proofs | [`Rank.PairScan.T_compare_whole`](Pair/Directory.lean#L29) · [`Rank.PairScan.T_compare_segmented`](Pair/Directory.lean#L36) |
| SIT with whole and segmented directories for successor proofs | [`Rank.Whole.T_sit`](Rank/WholeUpper.lean#L120) · [`Rank.Positive.T_sit`](Rank/Upper.lean#L89) |
| Consistency independence for the successor theories | [`Rank.PairScan.T_con_independent`](Pair/Independence.lean#L44) |

### Bounding, quotation and total replay · Section 7

| Topic | Lean declarations |
| --- | --- |
| Stability for the three model classes | [`SIT.Parikh.full_stable`](Bound/Reduct.lean#L17) · [`SIT.Parikh.successor_stable`](Bound/Bounding.lean#L84) · [`SIT.Parikh.polynomial_stable`](Bound/Bounding.lean#L92) |
| Local and total forms of the bounding argument | [`SIT.Parikh.local_bounding`](Bound/Queries.lean#L43) · [`SIT.Parikh.total_bounding`](Bound/Queries.lean#L107) · [`SIT.Parikh.H_local_d3_bound`](Bound/Ordinary.lean#L41) |
| Unary growth and uniform replay | [`SIT.Parikh.unary_obstruction`](Bound/Unary.lean#L86) · [`SIT.Parikh.H_no_uniform`](Bound/Ordinary.lean#L90) · [`SIT.Parikh.T_no_uniform`](Bound/Fragments.lean#L59) |
| Translation of the graph into the relational languages | [`SIT.Parikh.H_graph`](Bound/Derivations.lean#L90) · [`SIT.Parikh.MSP_compilation`](Bound/Derivations.lean#L121) |
| Obstruction in the three presentations | [`SIT.Parikh.H_obstruction`](Bound/Derivations.lean#L138) · [`SIT.Parikh.T_obstruction`](Bound/Derivations.lean#L149) · [`SIT.Parikh.S_obstruction`](Bound/Derivations.lean#L156) |
| Separate obstructions for the two tests of $S$ proofs | [`SIT.Parikh.F_no_total`](Bound/Segmented.lean#L51) · [`SIT.Parikh.D_no_total`](Bound/Segmented.lean#L57) |
| Literal box codes | [`SIT.Parikh.BoxGraph.literal_graph`](Bound/Graph.lean#L110) · [`SIT.Parikh.BoxGraph.literal_MSP`](Bound/Graph.lean#L114) |
| The printed graph on standard inputs | [`SIT.Parikh.BoxGraph.H_standard`](Bound/Exact.lean#L32) · [`SIT.Parikh.BoxGraph.MSP_standard`](Bound/Exact.lean#L36) |
| Standard truth for the ordinary and successor tests | [`SIT.Parikh.BoxGraph.H_true`](Bound/Exact.lean#L78) · [`SIT.Parikh.BoxGraph.T_true`](Bound/Exact.lean#L93) |
| Unprovability for the ordinary and successor tests | [`SIT.Parikh.BoxGraph.H_actual`](Bound/Exact.lean#L44) · [`SIT.Parikh.BoxGraph.T_actual`](Bound/Exact.lean#L49) |
| Standard truth for the two tests of $S$ proofs | [`SIT.Parikh.BoxGraph.F_true`](Bound/Exact.lean#L118) · [`SIT.Parikh.BoxGraph.D_true`](Bound/Exact.lean#L121) |
| Unprovability over $S$ for these tests | [`SIT.Parikh.BoxGraph.F_actual`](Bound/Exact.lean#L58) · [`SIT.Parikh.BoxGraph.D_actual`](Bound/Exact.lean#L62) |
| Unprovability over the successor theories for these tests | [`SIT.Parikh.BoxGraph.T_flat`](Bound/Exact.lean#L66) · [`SIT.Parikh.BoxGraph.T_segmented`](Bound/Exact.lean#L72) |

### The two directories and their traces · Sections 8–16

| Topic | Lean declarations |
| --- | --- |
| Flat necessitation and inclusion | [`Rank.Whole.d1`](Rank/WholeCross.lean#L29) · [`Rank.Whole.flat_to_segmented`](Rank/IncludeFlat.lean#L42) |
| Failure of the converse for boxes and proof checks | [`Rank.Whole.segmented_not_flat`](Rank/IncludeFlatStrict.lean#L11) · [`Rank.Whole.segmented_not_flat_check`](Rank/IncludeFlatStrict.lean#L17) |
| A separating model and independence of agreement | [`Rank.PairScan.different_model`](Pair/Separation.lean#L44) · [`Rank.PairScan.S_comparison_independent`](Pair/Independence.lean#L30) |
| Independence of the two consistency statements | [`Rank.PairScan.S_con_independent`](Pair/Independence.lean#L24) · [`Rank.Segmented.S_con_independent`](Rank/SegmentedResult.lean#L63) |
| Countermodel and lower bound for the flat test | [`Rank.Face.whole_counter`](Rank/WholeReduction.lean#L62) · [`Rank.Face.whole_lower`](Rank/WholeReduction.lean#L76) |
| Flat trace omitting only falsity and failure of distribution | [`Rank.Face.flat_trace`](Rank/Split.lean#L38) · [`Rank.Face.flat_not_d2`](Rank/Split.lean#L49) · [`Rank.Face.distinguish`](Rank/Split.lean#L58) |
| Flat SIT with D3 and boxed generalisation as extra premises | [`Rank.PairScan.trace_with_d3`](Pair/Trace.lean#L29) · [`Rank.PairScan.lower_with_d3`](Pair/Trace.lean#L65) |
| Countermodel and lower bounds for the segmented test | [`Rank.Segmented.countermodel`](Rank/SegmentedResult.lean#L35) · [`Rank.Segmented.negative`](Rank/SegmentedResult.lean#L39) |
| Segmented Boolean criterion and D3 at consistency | [`Rank.Segmented.boolean_iff`](Rank/SegmentedLogic.lean#L52) · [`Rank.Segmented.d3_iff`](Rank/SegmentedLogic.lean#L105) · [`Rank.Segmented.con_no_box`](Rank/SegmentedLogic.lean#L108) |
| Criteria for flat D3 and boxed generalisation | [`Rank.Joint.flat_d3_iff`](Rank/TwinInstances.lean#L20) · [`Rank.Joint.flat_gen_iff`](Rank/TwinInstances.lean#L27) |
| Separation and incomparability of the two SIT sentences | [`Rank.Joint.flat_only`](Rank/TwinSeparation.lean#L15) · [`Rank.Joint.incomparable`](Rank/TwinSeparation.lean#L40) |

### The faithful substitution · Section 17

| Topic | Lean declarations |
| --- | --- |
| Closedness of the selected sentences and arithmetic translations | [`SIT.Modal.witness_sentences`](Modal/Literal.lean#L31) · [`SIT.Modal.arithmetic`](Modal/Literal.lean#L34) |
| Disjointness from the translated image | [`SIT.Modal.noTheta`](Modal/Literal.lean#L84) · [`SIT.Modal.noDelta`](Modal/Literal.lean#L96) |
| Unprovability of the auxiliary universal formulas and the realisation step | [`SIT.Modal.theta_unprovable`](Modal/Literal.lean#L146) · [`SIT.Modal.build`](Modal/Truth.lean#L109) |

For the checks on the proof dependencies, see [Audit.lean](Audit.lean) and its [transcript](verification/audit.txt). [Appendix B](Article/verification.tex) explains the use of classical choice and the distinction between syntactic derivations and all-model consequences.
