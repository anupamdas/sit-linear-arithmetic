# IΔ₀ proves second incompleteness:
## Internal Incompleteness and the Complexity of Proof Checking

Prepared for Anupam Das by ChatGPT

**Version 1.2** · [Read the paper](Article/main.pdf) · [Theorem map](THEOREMS.md) · [Lean sources](Delivery.lean) · [Reproduce the checks](REPRODUCING.md) · [Verification record](verification/README.md)

To reproduce this edition, check out the **`v1.2` tag** of [anupamdas/sit-linear-arithmetic](https://github.com/anupamdas/sit-linear-arithmetic) or extract the v1.2 project ZIP into an empty directory. Check [SHA256SUMS](SHA256SUMS) before rebuilding. The source links below follow the selected revision.

How much arithmetic does it take to turn a proof into a proof of its own provability? This repository contains a two-part research paper and its Lean 4 formalisation. Part I gives a positive answer to Buss’s question about the third Hilbert–Bernays–Löb condition, read as a scheme for a specified ordinary proof system. Part II shows how two arithmetic algorithms checking exactly the same finite proofs can have different provability logics.

### Part I · Internal replay

Fix the substitution-free relational Hilbert calculus $H$ presenting $I\Delta_0$. Its proofs are ordinary strings of unshared formulas. For each fixed formula $A$, some standard $d$ satisfies

$$
H\vdash\forall p\left(P_H(p,\ulcorner A\urcorner)
\to \exists q\le (p+2)^d\,P_H(q,\ulcorner\Box_H A\urcorner)\right).
$$

The bound is polynomial in the numerical proof code and linear in its bit length. In particular $H$ proves $\Box_H A\to\Box_H\Box_H A$ and $\mathrm{Con}_H\to\neg\Box_H\mathrm{Con}_H$. The article also treats the specified smash-free successor theories $T^i_1(\mathrm{MSP})$ for all $i\ge 0$.

| Result | Lean source |
| --- | --- |
| Theorem 1.1 · Ordinary replay and internal second incompleteness | [Replay](SIT/OrdinarySIT.lean#L15) · [D3](SIT/OrdinarySIT.lean#L34) · [SIT](SIT/OrdinarySIT.lean#L73) |
| Theorem 1.1 · Successor theories, including level zero | [Uniform replay](Pair/Bound.lean#L132) · [SIT](Pair/Result.lean#L56) |
| Theorems 3.1–3.5 and A.1 · Functional presentations and the length countermodel | [Ordinary arithmetic](Equiv/Unbounded.lean#L190) · [MSP](Equiv/MSP.lean#L114) · [Strict comparison](Equiv/Comparison.lean#L53) |
| Section 7 · Parikh bounding and the obstruction to total unary replay | [Bounding](Bound/Bounding.lean#L38) · [Growth](Bound/Unary.lean#L58) · [Independence](Bound/Exact.lean#L126) |

### Part II · Two proof checkers

The flat test $F$ uses a directory for the whole proof. The segmented test $D$ lets a proof have several directories. These are witnesses to the arithmetic check. Both tests recognise the same standard proof words of the printed polynomial-induction theory $S$.

In any model of $S$, the two traces consist of the standard formulas whose provability the model affirms. The possible pairs are exactly $\mathrm{Th}(S)\subseteq X\subseteq Y$ with $Y$ closed under modus ponens and generalisation. The joint logic for arbitrary nesting has classical propositional logic, modus ponens, both necessitations, distribution for $D$ and inclusion $[F]A\to[D]A$. The individual logics are pure necessitation $\mathsf N$ for $F$ and $\mathsf K$ for $D$.

| Result | Lean source |
| --- | --- |
| Theorem 8.1 · The same segmented $S$ sentence is independent of $S$ and provable in each successor theory | [Separation](Rank/SegmentedResult.lean#L42) · [Independence](Rank/SegmentedResult.lean#L57) |
| Theorem 10.1 · Joint trace classification | [Realisation and converse](Rank/TwinTrace.lean#L67) |
| Section 16 · Both consistency statements hold, with all four outcomes for internal incompleteness | [Four outcomes](Rank/TwinOutcomes.lean#L21) · [Equal traces](Rank/TwinSeparation.lean#L25) |
| Theorem 17.1 and Corollary 17.4 · One faithful substitution and the two fragments | [Joint logic](Modal/Truth.lean#L154) · [All depths](Modal/Global.lean#L33) · [Fragments](Modal/Fragments.lean#L81) |

### Scope

* The positive result uses fixed targets and a particular all-model structural proof test. The negative uniform result concerns a single assertion requiring the output code of the literal box with unary quotation. The argument leaves binary quotation open.
* In Part II, $S$ has the functional interpretation **Basic + sharp polynomial induction + totality of the geometric length relation** for the quotient basis of Section 3. Appendix A shows why the totality clause matters. The boxes still check $S$ proofs when the proving theory changes.
* The direct pair-halving test over $S$, unrestricted substitution and the smash case remain separate questions. See [Section 18](Article/conclusion.tex).

### Check the project

The project uses [Lean 4.19.0](lean-toolchain) and [Mathlib v4.19.0](lakefile.toml), with [locked dependency revisions](lake-manifest.json). From the repository root, with elan, Git and Python 3 available, run

```sh
lake exe cache get
lake env python3 verify.py --jobs 2 --threads 1 --logs run
```

The driver builds all local modules in a fresh directory, runs [Audit.lean](Audit.lean), checks the axiom dependencies of all local theorem constants, and regenerates the declaration index. See the [replication guide](REPRODUCING.md) for the recorded build, a persistent Lake build, Windows guidance and PDF compilation.

The [audit transcript](verification/audit.txt) covers 184 targets and 21 required dependency checks. The [full scan](verification/all.txt) covers 26,954 theorem constants including generated auxiliaries. The only reported axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`. The [source index](verification/locations.tsv) and [printed types](verification/types.txt) give a direct route from the article to Lean.

The [editable manuscript](Article/main.tex), [bibliography](Article/refs.bib) and [build script](Article/build.sh) accompany the PDF. The 1,537 Lean files are byte-identical to version 1.1. Version 1.2 adds repository navigation, expands the declaration guide and records a fresh verification run.

### Research contributions

The human research briefs set the questions and the intended calculus and proof predicates, and supplied the marking strategy and the proposed modal substitution and depth argument. ChatGPT helped develop and check the arguments, implemented and debugged the Lean proofs, and drafted and typeset the paper. Appendix B explains the role of classical choice and the distinction between formal checking and independent mathematical peer review.
