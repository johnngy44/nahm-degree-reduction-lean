import NahmDR.Coefficients

/-!
# Theorem 2.2: the two definitions of the statement

`jointField` and `lamAt`, exactly as frozen on 15 November 2026 together with the statement of
Theorem 2.2 (`docs/freeze_review.md`). On 4 December 2026 they were moved from `Statement.lean` to
this file, without change, so that `Statement.lean` can import the proof
(`DegreeReduction.lean`). The files that need only the definitions import this file.
-/

noncomputable section

namespace NahmDR

/-- The joint field `K = ℚ(x, y)` inside `ℝ`. -/
abbrev jointField (x y : ℝ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ ({x, y} : Set ℝ)

/-- `λ_j` at the Nahm point: `X = x/(1 - x)`, `Y = y/(1 - y)`, rational data cast to `ℝ`. -/
def lamAt (a b d B C : ℚ) (x y : ℝ) (j : ℕ) : ℝ :=
  lam (a : ℝ) (b : ℝ) (d : ℝ) (B : ℝ) (C : ℝ) (x / (1 - x)) (y / (1 - y)) j

end NahmDR
