# Freeze review: the Lean statements of Theorems 4.1 and 2.1

Paper: *Classification of symmetric rank-two modular Nahm sums*, arXiv:2611.12868, second
version (source of 6 December 2026, 271 pages). Theorems 2.1 and 2.2 are on p. 12, Section 3 on
p. 12, Lemma 3.1 on p. 13 and Theorem 4.1 on p. 14.
Lean: `NahmDR/StatementInitialProp.lean` (new, 6 December 2026). It imports only
`NahmDR/StatementDefs.lean`, which imports only `NahmDR/Coefficients.lean`; both are the files
frozen with Theorem 2.2 and are unchanged (their fingerprints at the end of this file are those
recorded in `docs/freeze_review.md`, Addendum B).

**Result of the comparison:** every item matches. The formalization choices are those of the
review of Theorem 2.2 (`docs/freeze_review.md`, notes A–D and F), together with notes G–I below.
**Status: prepared on 6 December 2026, awaiting the author's sign-off.** Until then the statement
is a draft.

## Theorem 4.1 (p. 14) and `InitialBoundStatement`

> Let `A ∈ M₂(ℚ)` be symmetric and positive definite, and let the two linear shifts and scalar
> shift be rational. If the associated Nahm sum is modular, its distinguished solution satisfies
> `[ℚ(x, y) : ℚ] ≤ 24`.

| # | Paper | Lean (`StatementInitialProp.lean`, line) | Match |
|--|----------------|------------------------|----------|
| 1 | `A` rational, symmetric, positive definite, `2 × 2` | `a b d : ℚ` with `A = (a b; b d)`; `0 < a`, `0 < a * d - b ^ 2` (48) | yes, as row 1 of the first review |
| 2 | the two linear shifts and the scalar shift are rational | `B C : ℚ` (48); the scalar shift `c₀` does not occur | yes, see note G |
| 3 | the distinguished solution `(x, y)` of the Nahm equations | `x y : ℝ` in `(0, 1)`, `1 - x = x ^ a * y ^ b`, `1 - y = x ^ b * y ^ d` with real powers (49–51) | yes, see note A of the first review |
| 4 | the Nahm sum is modular | `∃ r : ℚ, λ₁ = r` and `λ₂ = λ₃ = λ₄ = 0` (52–53) | yes, see note G |
| 5 | conclusion `[ℚ(x, y) : ℚ] ≤ 24` | `FiniteDimensional ℚ K ∧ finrank ℚ K ≤ 24`, `K = jointField x y` (54) | yes, see note H |
| 6 | `λⱼ` at `X = x/(1 − x)`, `Y = y/(1 − y)` (Section 3) | `lamAt` (frozen, `StatementDefs.lean`) | yes, as row 9 of the first review |

## Theorem 2.1 (p. 12) and `DegreeFourStatement`

> Let `A ∈ M₂(ℚ)` be symmetric and positive definite, let `β ∈ ℚ²` and `c₀ ∈ ℚ`, and let `(x, y)`
> be the distinguished Nahm point of `A`. If `f_{A,β,c₀}` is modular, then `[ℚ(x, y) : ℚ] ≤ 4`.

| # | Paper | Lean (`StatementInitialProp.lean`, line) | Match |
|--|----------------|------------------------|----------|
| 1 | `A` rational, symmetric, positive definite, `2 × 2` | `a b d : ℚ`; `0 < a`, `0 < a * d - b ^ 2` (59) | yes |
| 2 | `β ∈ ℚ²`, `c₀ ∈ ℚ` | `B C : ℚ` (59); `c₀` does not occur | yes, see note G |
| 3 | the distinguished Nahm point `(x, y)` | `x y : ℝ` in `(0, 1)` with the two Nahm equations (60–62) | yes |
| 4 | `f_{A,β,c₀}` is modular | `∃ r : ℚ, λ₁ = r` and `λ₂ = λ₃ = λ₄ = λ₅ = 0` (63–64) | yes, see note G |
| 5 | conclusion `[ℚ(x, y) : ℚ] ≤ 4` | `FiniteDimensional ℚ K ∧ finrank ℚ K ≤ 4` (65) | yes, see note H |

## Notes

**G. Modularity enters through the coefficients `λⱼ`.** The paper states Theorems 2.1 and 4.1
for modular Nahm sums. Their proofs use modularity only through Lemma 3.1 (p. 13):
`λ₁ = c₀ + 1/12` and `λⱼ = 0` for every `j ≥ 2`. The proof of Theorem 4.1 uses `λ₁ = r ∈ ℚ` and
`λ₂ = λ₃ = λ₄ = 0` ("The argument uses only `λ₁ = r ∈ ℚ` and `λ₂ = λ₃ = λ₄ = 0`, together with
the Nahm equations in the rational exceptional families", p. 14), and Theorem 2.1 is deduced from
Theorems 4.1 and 2.2 (p. 12), which also uses `λ₅ = 0`. The Lean statements take these conditions
as hypotheses, as the statement of Theorem 2.2 does (note E of the first review). Every modular
datum satisfies them by Lemma 3.1, so the Lean theorems give the paper's theorems once Lemma 3.1
is granted. Lemma 3.1 is not formalized. The scalar shift `c₀` enters only through
`λ₁ = c₀ + 1/12`, which is the rational number `r`.

**H. Algebraicity is proved, not assumed.** The paper's conclusions `[ℚ(x, y) : ℚ] ≤ 24` and
`≤ 4` include that this degree is finite, that is, that `x` and `y` are algebraic. In Theorem 4.1
this is part of what is proved: the Nahm point lies in a finite intersection of two curves. The
Lean conclusions therefore state finiteness explicitly, as `FiniteDimensional ℚ K`, because
`Module.finrank` is `0` for an infinite-dimensional space and the bound alone would then hold
trivially. (In Theorem 2.2 finite degree is a hypothesis; see note B of the first review.)

**I. What is new and what is unchanged.** `StatementInitialProp.lean` states the two theorems as
the propositions `NahmDR.InitialBoundStatement` and `NahmDR.DegreeFourStatement` and proves
nothing. It imports only `StatementDefs.lean`, so no file of a proof can change the meaning of its
lines. `jointField`, `lamAt` and the coefficients `λⱼ` are the frozen definitions, and the
statement of Theorem 2.2 (`StatementProp.lean`) is unchanged. `NahmDR/DegreeFour.lean`, which is
not part of the statement, proves `degree_four_of_initial : InitialBoundStatement →
DegreeFourStatement` from `degree_reduction_holds` (Theorem 2.2 with its frozen statement). This
is the deduction of Theorem 2.1 on p. 12; Lemma 3.1 is not needed there, because the hypotheses
are already the conditions on `λⱼ`. It has no `sorry`. When Theorem 4.1 is proved, a check file in
the style of `StatementCheck.lean` will prove `InitialBoundStatement` and `DegreeFourStatement`
and print their axioms.

## Sign-off

- Checked against the paper by: (pending)
- Date: (pending)
- Changes requested: (pending)

Fingerprints at the time of this review (SHA-256):

- `NahmDR/StatementInitialProp.lean`: `fdf7bd13d82d8dd7c1a7b6779f8e7f0569e1ef0bc2834fa6b649cedb8f5cbada` (new)
- `NahmDR/StatementDefs.lean`: `9f9ee35bac27ec1337273508d217571b2425773e2f422ea2a9700b2f7a679e8e` (unchanged)
- `NahmDR/Coefficients.lean`: `532a082d56ec9dad060a9fe297281e0a90df1c4ed92aeae3ffd449be983e5a5c` (unchanged)
- `NahmDR/StatementProp.lean`: `56fd4701673f01e570f79ed64c1b23beea7a0c947af8aa93fff5e2fe6ab726ad` (unchanged)
