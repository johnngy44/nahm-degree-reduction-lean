import NahmDR.StatementDefs

/-!
# Theorems 4.1 and 2.1 as propositions: the file to read

"Classification of symmetric rank-two modular Nahm sums" (arXiv:2611.12868, second version).

**Theorem 4.1** (initial symmetric degree bound), in the form in which its proof uses the
modularity hypothesis, namely through the coefficients `λⱼ` of Section 3 (Lemma 3.1 gives
`λ₁ = c₀ + 1/12 ∈ ℚ` and `λⱼ = 0` for `j ≥ 2`):

> Let `A` be a rational positive-definite symmetric `2 × 2` matrix, let the two linear shifts be
> rational, and let `(x, y) ∈ (0, 1)²` be its distinguished Nahm point. Put `K = ℚ(x, y)`.
> If `λ₁ ∈ ℚ` and `λ₂ = λ₃ = λ₄ = 0`, then `K` is a number field and `[K : ℚ] ≤ 24`.

**Theorem 2.1** (degree-four bound) in the same form. In the paper it is Theorem 4.1 followed by
Theorem 2.2:

> With the same data, if `λ₁ ∈ ℚ` and `λ₂ = λ₃ = λ₄ = λ₅ = 0`, then `K` is a number field and
> `[K : ℚ] ≤ 4`.

This file states the two theorems as the propositions `NahmDR.InitialBoundStatement` and
`NahmDR.DegreeFourStatement` and proves nothing. Like `StatementProp.lean`, it imports only
`StatementDefs.lean`, which imports only `Coefficients.lean`, which imports only Mathlib. No file
of a proof is imported, so nothing in a proof can change the meaning of the lines below.
`jointField`, `lamAt` and the coefficients `λⱼ` are the definitions frozen on 15 November 2026;
they are not changed, and neither is the statement of Theorem 2.2 in `StatementProp.lean`.

Formalization choices, the same as for Theorem 2.2 (notes A–F of `docs/freeze_review.md`):
* `A` is written `(a b; b d)`; positive definiteness of a symmetric `2 × 2` matrix is `0 < a` and
  `0 < ad - b²`.
* The Nahm equations `1 - x = x^a y^b`, `1 - y = x^b y^d` use real powers (`Real.rpow`); for
  `x, y ∈ (0, 1)` these are the paper's powers. The solution in `(0, 1)²` is unique (the paper's
  "distinguished" point), so no extra uniqueness hypothesis is needed.
* `K` is the intermediate field `ℚ(x, y) ⊆ ℝ`, and `λⱼ` is evaluated at `X = x/(1 - x)`,
  `Y = y/(1 - y)` with the rational data cast to `ℝ`.
* Both conclusions contain `FiniteDimensional ℚ K`: here the algebraicity of `x` and `y` is part
  of what is proved, whereas in Theorem 2.2 it is a hypothesis. (`Module.finrank` is `0` for an
  infinite-dimensional space, so a degree bound alone would say nothing.)
-/

noncomputable section

namespace NahmDR

/-- **Theorem 4.1** (initial symmetric degree bound), as a proposition. -/
def InitialBoundStatement : Prop :=
  ∀ (a b d B C : ℚ), 0 < a → 0 < a * d - b ^ 2 →
  ∀ (x y : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 →
    1 - x = x ^ (a : ℝ) * y ^ (b : ℝ) →
    1 - y = x ^ (b : ℝ) * y ^ (d : ℝ) →
    (∃ r : ℚ, lamAt a b d B C x y 1 = (r : ℝ)) →
    (∀ j ∈ ({2, 3, 4} : Finset ℕ), lamAt a b d B C x y j = 0) →
    FiniteDimensional ℚ (jointField x y) ∧ Module.finrank ℚ (jointField x y) ≤ 24

/-- **Theorem 2.1** (degree-four bound), with modularity replaced by the conditions on `λⱼ`, as a
proposition. -/
def DegreeFourStatement : Prop :=
  ∀ (a b d B C : ℚ), 0 < a → 0 < a * d - b ^ 2 →
  ∀ (x y : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 →
    1 - x = x ^ (a : ℝ) * y ^ (b : ℝ) →
    1 - y = x ^ (b : ℝ) * y ^ (d : ℝ) →
    (∃ r : ℚ, lamAt a b d B C x y 1 = (r : ℝ)) →
    (∀ j ∈ ({2, 3, 4, 5} : Finset ℕ), lamAt a b d B C x y j = 0) →
    FiniteDimensional ℚ (jointField x y) ∧ Module.finrank ℚ (jointField x y) ≤ 4

end NahmDR
