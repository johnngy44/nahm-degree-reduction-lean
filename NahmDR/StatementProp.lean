import NahmDR.StatementDefs

/-!
# Theorem 2.2 as a proposition: the file to read

"Classification of symmetric rank-two modular Nahm sums" (arXiv:2611.12868, version of
8 November 2026), Theorem 2.2, pp. 10–11:

> Let `A` be a rational positive-definite symmetric `2 × 2` matrix, let the two linear shifts be
> rational, and let `(x, y) ∈ (0, 1)²` be its distinguished Nahm point. Put `K = ℚ(x, y)`.
> If `[K : ℚ] ≤ 24` and `λ₁ ∈ ℚ`, `λ₂ = λ₃ = λ₄ = λ₅ = 0`, then `[K : ℚ] ≤ 4`.

This file states the theorem as the proposition `NahmDR.DegreeReductionStatement` and proves
nothing. It imports only `StatementDefs.lean`, which imports only `Coefficients.lean`, which
imports only Mathlib. No file of the proof is imported, so nothing in the proof (a notation, an
instance, a declaration with a clashing name) can change the meaning of the lines below. To know
what has been proved it is enough to read three files: `Coefficients.lean` (the coefficients
`λ_j` of Section 3), `StatementDefs.lean` (`jointField` and `lamAt`) and this one.

`StatementCheck.lean` imports this file and the proof, and shows
`NahmDR.degree_reduction_holds : NahmDR.DegreeReductionStatement`.

The hypotheses and the conclusion are those of the statement frozen on 15 November 2026 after a
row-by-row comparison with Theorem 2.2 (`docs/freeze_review.md`), in the same order and with the
same text; only the names of the hypotheses are dropped.

Formalization choices (reviewed; notes A–F of `docs/freeze_review.md`):
* `A` is written `(a b; b d)`; positive definiteness of a symmetric `2 × 2` matrix is `0 < a` and
  `0 < ad - b²`.
* The Nahm equations `1 - x = x^a y^b`, `1 - y = x^b y^d` use real powers (`Real.rpow`); for
  `x, y ∈ (0, 1)` these are the paper's powers. The solution in `(0, 1)²` is unique (the paper's
  "distinguished" point), so no extra uniqueness hypothesis is needed.
* `K` is the intermediate field `ℚ(x, y) ⊆ ℝ`. `Module.finrank` is `0` for an infinite-dimensional
  space, so `FiniteDimensional` is a separate hypothesis; without it `finrank ≤ 24` would be
  vacuous for a transcendental point.
* `λ_j` is evaluated at `X = x/(1 - x)`, `Y = y/(1 - y)` with the rational data cast to `ℝ`.
* The hypotheses are exactly those of the theorem: the modular application (Theorem 2.1) supplies
  them through Theorem 4.1 and Lemma 3.1, which are outside this project.
-/

noncomputable section

namespace NahmDR

/-- **Theorem 2.2** (reduction from degree twenty-four), as a proposition. -/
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

end NahmDR
