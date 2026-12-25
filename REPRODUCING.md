# Reproducing research pre-release v0.1

[Overview](README.md) · [Paper](Article/main.pdf) · [Theorem map](THEOREMS.md) · [Recorded checks](verification/README.md)

The paper and distribution were rebuilt for v0.1. We reused the verified Lean transcripts after comparing every Lean source, diagnostic input and dependency pin byte for byte. There was no new Lean run for this pre-release. The [verification record](verification/README.md) separates these checks. Sections 2–4 explain how to repeat the recorded Lean build independently.

## 1. Select the pre-release and check the files

Unpack `Internal-Incompleteness-v0.1.zip` into an empty directory or use the [`v0.1` tag](https://github.com/anupamdas/sit-linear-arithmetic/tree/v0.1). The archive puts `README.md`, `lakefile.toml`, `Delivery.lean` and the source directories directly at the root. Run the commands below from that root. In a clean Git checkout, select this revision with `git switch --detach v0.1`.

Before rebuilding, use either command below. The Python check uses only the standard library. On Windows, `py -3` can replace `python3`.

```sh
python3 verification/check_release.py
```

```sh
sha256sum -c SHA256SUMS
```

[SHA256SUMS](SHA256SUMS) covers each distributed file except itself. The [Git attributes](.gitattributes) keep text files in LF format and PDFs binary. The Python checker also verifies portable names, documentation links, source line references and the recorded hashes of the Lean sources, build inputs and transcripts. Generated local files outside the manifest do not affect its result. The hashes check integrity relative to that manifest.

For an optional offline inspection of the PDF annotations, install the Python package `pypdf` in your environment and run `python3 verification/check_release.py --pdf`. The pre-release test used pypdf 6.21.4. It checks the PDF metadata, internal destinations and source links pinned to `v0.1` against this tree. The check does not require network access.

## 2. Prepare Lean and dependencies

Use Git, Python 3.9 or later and the Lean toolchain selected by [lean-toolchain](lean-toolchain). With elan installed, running Lean in this directory selects **Lean 4.19.0**. [lakefile.toml](lakefile.toml) requests Mathlib v4.19.0. [lake-manifest.json](lake-manifest.json) records the exact Mathlib revision and eight transitive dependencies. Leave the manifest in place for replication. Its JSON version field identifies the Lake schema. The project version is `0.1.0` in `lakefile.toml`.

For a new Lake checkout with network access, run

```sh
lean --version
lake exe cache get
```

This retrieves dependencies and the community build cache. If you have a local Mathlib checkout already prepared at the pinned revision, you can instead use the direct build below. The project ZIP contains the project's sources and logs. It does not vendor Lean, Mathlib or compiled objects.

## 3. Rebuild and audit

`python3 verify.py --list` lists the 1,537 local modules after checking the import closure. It requires no Lean installation and does not elaborate any proofs. For a full check, use **one** of the next two routes.

**With Lake dependencies prepared in step 2**

```sh
lake env python3 verify.py --jobs 2 --threads 1 --logs run
```

**With an existing compiled Mathlib checkout** (the route used for the recorded Lean run)

Set `MATHLIB_DIR` to the checkout containing `.lake/build/lib/lean/Mathlib` and the built packages under `.lake/packages`. Run

```sh
python3 verify.py --mathlib "$MATHLIB_DIR" --jobs 4 --threads 1 --logs run
```

The direct route uses only a new temporary directory and the external dependency paths. The working directory can contain a previous Lake build. The verifier constructs every local object in its new tree and runs [Audit.lean](Audit.lean) after [Delivery.lean](Delivery.lean). It then runs the full axiom scan, declaration checks and location query before discarding the temporary objects.

Use a new directory name for each `--logs` run. Without this option, the driver still performs the checks and prints the audit. It exits unsuccessfully on compilation or diagnostic errors. Reduce `--jobs` for machines with limited memory. Four jobs means four concurrent Lean processes, each with the specified thread count.

A successful run ends with `Source verification and audits passed.` Compare the [recorded outputs](verification/README.md) with the files in `run`. For example, on a POSIX system with the same toolchain and settings, use

```sh
for f in audit.txt all.txt types.txt locations.tsv
do
  diff -u "verification/$f" "run/$f" || exit 1
done
```

Parallel builds may finish modules in different orders. Warning order and path separators can also differ. Compare the module set and warning content in that case.

## 4. Inspect the proofs interactively

To keep project objects for the editor, build the public library with Lake. The separate audit is a client of that library.

```sh
lake build Delivery
lake env lean -j1 Audit.lean
lake env lean -j1 --stdin < verification/All.lean.txt
lake env lean -j1 --stdin < verification/Index.lean.txt
lake env lean -j1 --stdin < verification/Locations.lean.txt
```

The three `--stdin` examples use POSIX shell redirection. The Python driver runs these same diagnostics without shell redirection. For a small inspection after the persistent build, open a Lean file in the project with

```lean
import Delivery

#check SIT.IDelta0_proves_SIT_H
#check Rank.PairScan.uniform_replay
#check Rank.Segmented.fixed_separation
#check Rank.Joint.traces
#check SIT.Modal.joint_logic
#print axioms SIT.Modal.joint_logic
```

The [theorem guide](THEOREMS.md) relates each of these statements to the paper. The [types](verification/types.txt) are available even without a local compiler.

## 5. Rebuild the paper

The article is a single amsart document. [Article/main.tex](Article/main.tex) includes the section sources and [Article/setup.tex](Article/setup.tex). The figures are drawn in TikZ. Both the [editable BibTeX file](Article/refs.bib) and the [compiled bibliography](Article/main.bbl) are tracked, as is the [pre-release PDF](Article/main.pdf).

Use a TeX Live installation with pdfLaTeX, BibTeX, amsart, amsplain, Latin Modern, geometry, amssymb, mathtools, microtype, booktabs, longtable, array, enumitem, xcolor, graphicx, TikZ and hyperref. Run

```sh
sh Article/build.sh
```

The [script](Article/build.sh) sets a fixed build epoch, runs pdfLaTeX once, BibTeX once and pdfLaTeX three more times. It checks the final TeX log and writes `Article/main.pdf` and `Article/main.bbl`. Use a disposable checkout if you wish to keep the distributed files untouched. A different TeX distribution, format or font set can change the bytes or pagination. The [TeX](verification/tex.log) and [BibTeX](verification/bibtex.log) logs identify the versions used for this pre-release.

## Platform notes

The recorded Lean build and the v0.1 paper and packaging checks ran on Linux. On Windows, a short checkout path helps with tools that impose a path limit. Use a UTF-8 capable terminal. For example, in PowerShell with Python's launcher and prepared Lake dependencies, use

```powershell
py -3 verification/check_release.py
lake env py -3 verify.py --jobs 2 --threads 1 --logs run
```

For the shell commands and the TeX script, a Linux environment such as WSL is an alternative. The recorded portability tests cover file names and Git checkout bytes. They do not certify a native Windows compilation.
