# IΔ₀ proves second incompleteness:
## Internal Incompleteness and the Complexity of Proof Checking

Prepared for Anupam Das by ChatGPT

**[Research pre-release v0.1](https://github.com/anupamdas/sit-linear-arithmetic/releases/tag/v0.1)** · [Read the paper](Article/main.pdf) · [Download the project (ZIP)](https://github.com/anupamdas/sit-linear-arithmetic/raw/release-assets/Internal-Incompleteness-v0.1.zip) · [Theorem map](THEOREMS.md) · [Lean sources](Delivery.lean) · [Reproduce the checks](REPRODUCING.md) · [Verification record](verification/README.md)

How much arithmetic does it take to turn a proof into a proof of its own provability? This repository contains a two-part research paper and its Lean 4 formalisation. Part I gives a positive answer to Buss’s question about the third Hilbert–Bernays–Löb condition, read as a scheme for a specified ordinary proof system. Part II shows how two arithmetic algorithms checking exactly the same finite proofs can have different provability logics.

### The bounded arithmetic hierarchy

**The separation already occurs at level zero.** For each of two explicit proof checkers for $S^0_1(\mathrm{MSP})$, the internal second incompleteness sentence is independent of $S^0_1(\mathrm{MSP})$ and provable in $T^0_1(\mathrm{MSP})$. The proof checker and the sentence stay fixed as the proving theory changes.

The paper uses smash-free arithmetic with MSP (binary right shift). It covers [successor induction](Blocks/Calculus.lean#L42) at **every level** $T_i=T^i_1(\mathrm{MSP})$ for $i\ge 0$. In the $S^i_1(\mathrm{MSP})$ hierarchy it treats **only** $S=S^0_1(\mathrm{MSP})$, the printed calculus for [sharp polynomial induction](Blocks/Calculus.lean#L41). The higher $S^i_1$ levels are outside the scope of these results.

For a proof checker $P$, write $C_P=\neg\Box_P\bot$. D3 at $A$ means $\Box_P A\to\Box_P\Box_P A$. Internal second incompleteness (SIT) means $C_P\to\neg\Box_P C_P$.

**Each successor theory checks its own proofs.** For every fixed $A$, $T_i$ proves [replay](Pair/Bound.lean#L132) for its [pair-halving checker](Pair/Check.lean#L42) $P_i$ with a bound polynomial in the proof code, hence linear in bits. This gives [D3](Pair/Result.lean#L52) and [SIT](Pair/Result.lean#L56) for $P_i$. See [Theorem 1.1](https://github.com/anupamdas/sit-linear-arithmetic/blob/v0.1/Article/intro.tex#L18) (p. 1) and §§5–6 (pp. 16–31). Lean also verifies [D1](Pair/Result.lean#L35) and [D2](Pair/Result.lean#L43) and proves that [the consistency statement](Pair/Independence.lean#L44) $C_{P_i}$ is independent of $T_i$.

**Two fixed checkers for the polynomial-induction theory.** The flat test $F$ and the segmented test $D$ recognise the same standard $S$-proofs. For each checker $P$, both SIT and D3 at $A=C_P$ are independent of $S$. Every $T_i$, starting at $T_0$, proves those same sentences and D3 for every fixed $A$.

| Checker for $S$ proofs | Independent of $S$ | Proved by every $T_i$ |
| --- | --- | --- |
| [Flat $F$](Blocks/Flat.lean#L81) | [SIT](Pair/Independence.lean#L21) · [D3 at $C_F$](Rank/TwinInstances.lean#L62) | [SIT](Rank/WholeCross.lean#L43) · [D3](Rank/WholeCross.lean#L38) |
| [Segmented $D$](Blocks/Formula.lean#L61) | [SIT](Rank/SegmentedResult.lean#L57) · [D3 at $C_D$](Rank/SegmentedResult.lean#L60) | [SIT](Rank/Cross.lean#L30) · [D3](Rank/Cross.lean#L25) |

[Theorem 8.1](https://github.com/anupamdas/sit-linear-arithmetic/blob/v0.1/Article/second.tex#L17) (p. 36) states the separation. [Proposition 9.3](https://github.com/anupamdas/sit-linear-arithmetic/blob/v0.1/Article/second.tex#L461) (p. 41) proves the upper bound. The [end of §16](https://github.com/anupamdas/sit-linear-arithmetic/blob/v0.1/Article/second.tex#L1986) (p. 60) gives a [common countermodel](Rank/TwinInstances.lean#L56). Every $T_i$ proves [universal agreement](Pair/Directory.lean#L43), $\forall p,a\,(F(p,a)\leftrightarrow D(p,a))$, which is [independent of $S$](Pair/Independence.lean#L30). Even assuming both consistency statements, models of $S+C_F+C_D$ realise [all four truth-value pairs](Rank/TwinOutcomes.lean#L21) for the two SIT sentences ([Corollary 16.4](https://github.com/anupamdas/sit-linear-arithmetic/blob/v0.1/Article/second.tex#L1950), pp. 59–60).

**Length.** On the quotient basis for MSP, [printed $S$](Equiv/Comparison.lean#L45) corresponds to Basic plus sharp polynomial induction and [totality of the geometric length relation](Equiv/Comparison.lean#L19). Every [successor level](Equiv/MSP.lean#L108) proves this totality. Basic with sharp polynomial induction alone [can fail it](Equiv/Comparison.lean#L53). See Theorems [3.2](https://github.com/anupamdas/sit-linear-arithmetic/blob/v0.1/Article/presentation.tex#L248), [3.5](https://github.com/anupamdas/sit-linear-arithmetic/blob/v0.1/Article/presentation.tex#L432) and [A.1](https://github.com/anupamdas/sit-linear-arithmetic/blob/v0.1/Article/bands.tex#L11) (pp. 8, 11 and 64).

**MSP at positive levels.** For $i\ge 1$, the quotient and [shift-recursion](SIT/FragMSPRec.lean#L113) presentations have the same functional $T_i$ models even if the recursion basis omits length monotonicity and $\lvert 1\rvert=1$. Each model of the corresponding MSP-free basis with level-$i$ successor induction restricted to that language [expands uniquely](SIT/FragMSPConservative.lean#L66). Thus adding MSP is [conservative for all MSP-free formulas](SIT/FragMSPConservative.lean#L71). [Proposition 3.6](https://github.com/anupamdas/sit-linear-arithmetic/blob/v0.1/Article/presentation.tex#L503) (pp. 11–12) makes no such claim at level zero.

### Part I · Internal replay

Fix the substitution-free relational Hilbert calculus $H$ presenting $I\Delta_0$. Its proofs are ordinary strings of unshared formulas. For each fixed formula $A$, some standard $d$ satisfies

$$
H\vdash\forall p\left(P_H(p,\ulcorner A\urcorner)
\to \exists q\le (p+2)^d\,P_H(q,\ulcorner\Box_H A\urcorner)\right).
$$

The bound is polynomial in the numerical proof code and linear in its bit length. In particular $H$ proves $\Box_H A\to\Box_H\Box_H A$ and $\mathrm{Con}_H\to\neg\Box_H\mathrm{Con}_H$.

| Result | Lean source |
| --- | --- |
| Theorem 1.1 · Ordinary replay and internal second incompleteness | [Replay](SIT/OrdinarySIT.lean#L15) · [D3](SIT/OrdinarySIT.lean#L34) · [SIT](SIT/OrdinarySIT.lean#L73) |
| Theorems 3.1–3.5 and A.1 · Functional presentations and the length countermodel | [Ordinary arithmetic](Equiv/Unbounded.lean#L190) · [MSP](Equiv/MSP.lean#L114) · [Strict comparison](Equiv/Comparison.lean#L53) |
| Section 7 · Parikh bounding and the obstruction to total unary replay | [Bounding](Bound/Bounding.lean#L38) · [Growth](Bound/Unary.lean#L58) · [Independence](Bound/Exact.lean#L126) |

### Part II · Two proof checkers

The flat test $F$ uses a directory for the whole proof. The segmented test $D$ lets a proof have several directories. These are witnesses to the arithmetic check. Both tests recognise the same standard proof words of $S$. The theory $S$ proves [inclusion from $F$ to $D$](Rank/IncludeFlat.lean#L38).

In any model of $S$, the two traces consist of the standard formulas whose provability the model affirms. The possible pairs are exactly $\mathrm{Th}(S)\subseteq X\subseteq Y$ with $Y$ closed under modus ponens and generalisation. The joint logic for arbitrary nesting has classical propositional logic, modus ponens, both necessitations, distribution for $D$ and inclusion $[F]A\to[D]A$. The individual logics are pure necessitation $\mathsf N$ for $F$ and $\mathsf K$ for $D$.

| Result | Lean source |
| --- | --- |
| Theorem 8.1 · Fixed sentences separating the two induction principles | [Flat SIT](Pair/Separation.lean#L9) · [Segmented SIT](Rank/SegmentedResult.lean#L42) · [Segmented D3](Rank/SegmentedResult.lean#L46) |
| Theorem 10.1 · Joint trace classification | [Realisation and converse](Rank/TwinTrace.lean#L67) |
| Section 16 · Both consistency statements hold, with all four outcomes for internal incompleteness | [Four outcomes](Rank/TwinOutcomes.lean#L21) · [Equal traces](Rank/TwinSeparation.lean#L25) |
| Theorem 17.1 and Corollary 17.4 · One faithful substitution and the two fragments | [Joint logic](Modal/Truth.lean#L154) · [All depths](Modal/Global.lean#L33) · [Fragments](Modal/Fragments.lean#L81) |

### Scope

* The positive result uses fixed targets and a particular all-model structural proof test. The negative uniform result concerns a single assertion requiring the output code of the literal box with unary quotation. The argument leaves binary quotation open.
* The separation uses the printed $S$ with the length condition above. Agreement on standard proof words alone does not determine the behaviour of the checks in arbitrary models.
* The direct pair-halving test over $S$, unrestricted substitution and the smash case remain separate questions. See [Section 18](Article/conclusion.tex).

### Check the project

To reproduce this pre-release, unpack the [project ZIP](https://github.com/anupamdas/sit-linear-arithmetic/raw/release-assets/Internal-Incompleteness-v0.1.zip) into an empty directory or check out the [`v0.1` tag](https://github.com/anupamdas/sit-linear-arithmetic/tree/v0.1). Check [SHA256SUMS](SHA256SUMS) before rebuilding.

The [recorded verification](verification/README.md) applies to all 1,537 Lean files here. We checked them byte for byte against the verified inputs and reused the transcripts. No new Lean build was run for v0.1. The [pre-release checks](verification/checks.txt) record the hashes, paper rebuild and link checks.

The project uses [Lean 4.19.0](lean-toolchain) and [Mathlib v4.19.0](lakefile.toml), with [locked dependency revisions](lake-manifest.json). From the repository root, with elan, Git and Python 3 available, run

```sh
lake exe cache get
lake env python3 verify.py --jobs 2 --threads 1 --logs run
```

The driver builds all local modules in a fresh directory, runs [Audit.lean](Audit.lean), checks the axiom dependencies of all local theorem constants, and regenerates the declaration index. See the [replication guide](REPRODUCING.md) for the recorded build, a persistent Lake build, Windows guidance and PDF compilation.

The [audit transcript](verification/audit.txt) covers 184 targets and 21 required dependency checks. The [full scan](verification/all.txt) covers 26,954 theorem constants including generated auxiliaries. The only reported axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`. The [source index](verification/locations.tsv) and [printed types](verification/types.txt) give a direct route from the article to Lean.

The [editable manuscript](Article/main.tex), [bibliography](Article/refs.bib) and [build script](Article/build.sh) accompany the PDF.

### Research contributions

The human research briefs set the questions and the intended calculus and proof predicates, and supplied the marking strategy and the proposed modal substitution and depth argument. ChatGPT helped develop and check the arguments, implemented and debugged the Lean proofs, and drafted and typeset the paper. Appendix B explains the role of classical choice and the distinction between formal checking and independent mathematical peer review.
