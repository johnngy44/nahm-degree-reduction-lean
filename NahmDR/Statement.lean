import NahmDR.DegreeReduction

/-!
# Theorem 2.2: reduction from degree twenty-four

"Classification of symmetric rank-two modular Nahm sums" (arXiv:2611.12868, version of
8 November 2026), Theorem 2.2, pp. 10–11:

> Let `A` be a rational positive-definite symmetric `2 × 2` matrix, let the two linear shifts be
> rational, and let `(x, y) ∈ (0, 1)²` be its distinguished Nahm point. Put `K = ℚ(x, y)`.
> If `[K : ℚ] ≤ 24` and `λ₁ ∈ ℚ`, `λ₂ = λ₃ = λ₄ = λ₅ = 0`, then `[K : ℚ] ≤ 4`.

STATUS: the statement was frozen on 15 November 2026, after a row-by-row comparison with
Theorem 2.2 checked by the author (`docs/freeze_review.md`). It is unchanged. On 4 December 2026
the proof was added: the two definitions `jointField` and `lamAt` were moved, without change, to
`StatementDefs.lean`, this file now imports the proof, and `sorry` was replaced by
`degree_reduction_proved` (`DegreeReduction.lean`). The addendum of `docs/freeze_review.md` records
the change and the kernel check that `degree_reduction_proved` has the type of the frozen
statement. Do not edit the statement without a new review.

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

/-- **Theorem 2.2** (Reduction from degree twenty-four). -/
theorem degree_reduction (a b d B C : ℚ) (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2)
    (x y : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hN₁ : 1 - x = x ^ (a : ℝ) * y ^ (b : ℝ))
    (hN₂ : 1 - y = x ^ (b : ℝ) * y ^ (d : ℝ))
    (hfin : FiniteDimensional ℚ (jointField x y))
    (h24 : Module.finrank ℚ (jointField x y) ≤ 24)
    (hlam₁ : ∃ r : ℚ, lamAt a b d B C x y 1 = (r : ℝ))
    (hlam : ∀ j ∈ ({2, 3, 4, 5} : Finset ℕ), lamAt a b d B C x y j = 0) :
    Module.finrank ℚ (jointField x y) ≤ 4 :=
  degree_reduction_proved a b d B C ha hΔ x y hx hy hN₁ hN₂ hfin h24 hlam₁ hlam

end NahmDR
