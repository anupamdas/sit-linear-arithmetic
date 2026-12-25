# Verification record · research pre-release v0.1

[Project](../README.md) · [Reproduction steps](../REPRODUCING.md) · [Theorem guide](../THEOREMS.md) · [Paper](../Article/main.pdf)

The source distribution contains 1,535 library modules in eight directories and the two top-level files [Delivery.lean](../Delivery.lean) and [Audit.lean](../Audit.lean). The pre-release reuses the recorded Lean build and audits. No new Lean build was run for v0.1.

## Provenance

We verified the input archive against its manifest, then compared all 1,537 Lean files, the three diagnostic inputs, the build driver, the toolchain and the dependency manifest byte for byte. We retained the seven Lean transcripts unchanged. The package version in `lakefile.toml` is `0.1.0` and the dependency pins are unchanged.

The [pre-release checks](checks.txt) identify the input archive by SHA-256. To compare a group of files, sort its relative paths lexicographically with forward slashes. For each file write its lowercase SHA-256 digest, two spaces, its path and an LF. Hash the resulting UTF-8 bytes with SHA-256. The [offline checker](check_release.py) repeats this comparison for the Lean sources, the six supporting files and the seven transcripts.

We rebuilt the PDF and bibliography and checked the pre-release files and their links locally. Links to the tagged sources use `v0.1`. The PDF, TeX and BibTeX logs, packaging results and checksums reflect this pre-release.

## Reading the record

| File | What it records |
| --- | --- |
| [Environment](environment.txt) | Tool versions, external dependency revisions and build settings |
| [Complete run](run.log) · [Build order](build.txt) | Recorded clean local compilation and diagnostics, with module completion order and exit summary |
| [Warnings](warnings.txt) | The compiler's 18 unused-section-variable warnings, all in Bridge |
| [Principal audit](audit.txt) | Printed types, 21 checks for required transitive dependencies, a combined check for 184 distinct targets, and selected `#print axioms` results |
| [All theorem constants](all.txt) | Axiom dependencies of all 26,954 local theorem constants, including generated auxiliaries |
| [Source locations](locations.tsv) · [Types](types.txt) | Lean's source ranges and printed types for 253 declarations, in matching order |
| [Paper checks](checks.txt) · [TeX](tex.log) · [BibTeX](bibtex.log) | File, annotation and typesetting checks and the final compiler logs |
| [References](references.md) | Bibliographic identifiers, editions and passages used for comparison |

The recorded run used the supplied [driver](../verify.py) on Linux with four processes and one thread per process. Project objects started in a new temporary directory. The run reused the prepared external dependencies, with Lean 4.19.0 and Mathlib v4.19.0. This run used the direct `--mathlib` route in the replication guide. The Lake manifest pins the same revisions. The logs do not document a separate network installation or a native Windows build.

The [full scan](All.lean.txt) traverses the 1,536 local modules in the environment of `Delivery`. The remaining source, `Audit.lean`, imports that library and performs checks. No safe local axiom was found. The 244 unsafe compiler records of kind `axiomInfo` are excluded from the dependency closure of the checked theorems. The only axiom dependencies returned by the scan are `propext`, `Classical.choice` and `Quot.sound`.

The [declaration query](Index.lean.txt) and [source query](Locations.lean.txt) are Lean input for `--stdin`. Source positions are one-based and can include a declaration's preceding documentation comment. The [pre-release checker](check_release.py) verifies the files against [SHA256SUMS](../SHA256SUMS) and checks the links in the guides. Its optional `--pdf` mode checks the paper's internal destinations and maps repository URLs to files in the pre-release tree.

## Interpretation

The verification trusts Lean's kernel, the toolchain and the environment in which it runs. The proofs use classical mathematics in the metatheory. For example, choice is used to select maximal extensions, ultrafilters and fixed defining formulas whose interpretations have been proved on the indicated classes of models. A theorem asserting Hilbert provability may use completeness to prove that a finite derivation exists.

The checks establish the formal statements in the sources. The mathematical exposition, comparison with the literature and fit to a particular reading of an open question remain matters for scholarly review. See Appendix B of the paper for the contribution statement and the formalisation's scope.
