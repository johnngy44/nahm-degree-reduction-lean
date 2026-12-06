# Lean proof of Theorem 2.2 (degree reduction from 24 to 4)

This repository contains a Lean 4 proof, using Mathlib, of Theorem 2.2 of
*Classification of symmetric rank-two modular Nahm sums*
([arXiv:2611.12868](https://arxiv.org/abs/2611.12868); page and section numbers refer to the
version of 8 November 2026). The proof is complete: `lake build` finishes without errors and
without `sorry`.

Theorem 2.2 is the step from degree 24 to degree 4 in the paper's classification. In the paper
its hypotheses are supplied by Theorem 4.1 and Lemma 3.1. Those results, and the rest of the
classification, are not formalized here.

## The theorem

In the paper (pp. 10–11):

> Let *A* be a rational positive-definite symmetric 2 × 2 matrix, let the two linear shifts be
> rational, and let (*x*, *y*) ∈ (0, 1)² be its distinguished Nahm point. Put *K* = ℚ(*x*, *y*).
> If [*K* : ℚ] ≤ 24 and λ₁ ∈ ℚ, λ₂ = λ₃ = λ₄ = λ₅ = 0, then [*K* : ℚ] ≤ 4.

In Lean ([`NahmDR/StatementProp.lean`](NahmDR/StatementProp.lean)):

```lean
def DegreeReductionStatement : Prop :=
  ∀ (a b d B C : ℚ), 0 < a → 0 < a * d - b ^ 2 →
  ∀ (x y : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 →
    1 - x = x ^ (a : ℝ) * y ^ (b : ℝ) →
    1 - y = x ^ (b : ℝ) * y ^ (d : ℝ) →
    FiniteDimensional ℚ (jointField x y) →
    Module.finrank ℚ (jointField x y) ≤ 24 →
    (∃ r : ℚ, lamAt a b d B C x y 1 = (r : ℝ)) →
    (∀ j ∈ ({2, 3, 4, 5} : Finset ℕ), lamAt a b d B C x y j = 0) →
    Module.finrank ℚ (jointField x y) ≤ 4
```

How to read it:

* The matrix is *A* = (a b; b d). For a symmetric 2 × 2 matrix, positive definite means
  0 < a and 0 < ad − b². `B` and `C` are the two shifts.
* The Nahm equations 1 − x = x^a y^b and 1 − y = x^b y^d use real powers.
* `jointField x y` is the field ℚ(x, y) inside ℝ. Lean's `Module.finrank` is defined to be 0 for
  an infinite-dimensional space, so finite dimension is a separate hypothesis.
* `lamAt a b d B C x y j` is the coefficient λⱼ of Section 3, evaluated at X = x/(1 − x),
  Y = y/(1 − y).

The statement depends on only three files, about 200 lines in all. They import each other and
Mathlib, and nothing from the proof:

* [`NahmDR/Coefficients.lean`](NahmDR/Coefficients.lean): the coefficients λⱼ of Section 3;
* [`NahmDR/StatementDefs.lean`](NahmDR/StatementDefs.lean): `jointField` and `lamAt`;
* [`NahmDR/StatementProp.lean`](NahmDR/StatementProp.lean): the statement above.

[`docs/freeze_review.md`](docs/freeze_review.md) is the author's line-by-line comparison of the
statement with Theorem 2.2 and Section 3 of the paper. It also records the SHA-256 fingerprints of
these files.

## The proof and what it relies on

[`NahmDR/StatementCheck.lean`](NahmDR/StatementCheck.lean) proves

```lean
theorem degree_reduction_holds : DegreeReductionStatement
```

from the main proof (`NahmDR/DegreeReduction.lean` and the files it imports), and ends with
`#print axioms NahmDR.degree_reduction_holds`. The build prints:

```
'NahmDR.degree_reduction_holds' depends on axioms: [propext,
 Classical.choice,
 Lean.ofReduceBool,
 Lean.trustCompiler,
 Quot.sound]
```

* `propext`, `Classical.choice` and `Quot.sound` are Lean's standard axioms. There is no
  `sorryAx`.
* `Lean.ofReduceBool` and `Lean.trustCompiler` come from `native_decide`. 415 finite computations
  are run as compiled code and are not re-checked by the kernel, so the proof trusts the Lean
  compiler as well as the kernel. [`docs/native_decide.md`](docs/native_decide.md) lists every one.
* Independent re-checkers (`lean4checker`, `lake comparator` with `--paranoid`) cannot verify the
  `native_decide` computations, so they have not been run.
* A text scan of all files ([`docs/scan_constructs.md`](docs/scan_constructs.md)) finds no
  `sorry`, no `axiom`, and no `unsafe`, `extern` or `implemented_by`.

The proof follows the paper's case division: the entry argument of Section 19 and the 29 rows of
Table 6. [`docs/proof_map.md`](docs/proof_map.md) says where each step is, and
[`docs/paper_vs_lean.md`](docs/paper_vs_lean.md) lists the places where the Lean proof takes a
different route from the written one.

## Building

You need [elan](https://github.com/leanprover/elan), which installs Lean 4.24.0 from
`lean-toolchain`, and git. The Mathlib version is pinned in `lake-manifest.json`.

```
lake exe cache get    # downloads Mathlib's compiled files
lake build            # builds the proof and prints the axioms above
```

A build from scratch takes many hours, because the finite computations run during the build, and
some files need several GB of memory each. On 5 December 2026 a fresh clone of this repository
(commit `0710e54`, whose Lean files are identical to this version) was built this way on a home
Windows PC, compiling about eight files at a time. It took about 16 hours in two runs: one file
(`NahmDR/Con24D4.lean`) ran out of memory in the first run, and running `lake build` again, which
keeps every file already built, finished with `Build completed successfully (7986 jobs)` and the
axioms shown above. If a file runs out of memory, close other programs and run `lake build` again.

Since the build runs compiled code, a reviewer who does not want to trust the authors' code should
build in a virtual machine or a container.

## Contents

* `NahmDR/`: the Lean files. `lake build` builds `NahmDR.lean` and everything it imports (635
  modules). The 43 other files (audits, probes and benchmarks used during development) are not part
  of the proof and are not built by default.
* `docs/`: the documents linked above, and
  [`docs/development_notes.md`](docs/development_notes.md), a detailed record of how each part of
  the proof was formalized.
* `blueprint.json`: the dependency graph of the proof.
* `tools/`: Python scripts: reference implementations, checks of finite claims, the generators of
  the data files, and the audit scans.

Python checks of the paper's finite claims, written separately from the Lean code, are in the
release
[degree-reduction-checks-2026-11-14](https://github.com/johnngy44/math/releases/tag/degree-reduction-checks-2026-11-14);
`blueprint.json` names the check for each step.
