import NahmDR.FamilyHOrb

/-!
# Family H: `[K : ℚ] ≤ 4`

Row E1a.H of Table 6 (Section 7 of "A complete classification of modular Nahm sums of rank two",
arXiv:2611.12868): the matrix `(1, -1; -1, τ)` with `τ > 1`, rational shifts `B, C`, `λ₁ = r`
rational and `λ₂ = λ₃ = 0`. This combines `famH_finrank_le_four_of` (`FamilyHAsm.lean`: the pole
of `τ`, the integral chart, and Case I of the shift pole up to the two orbit classes) with
`orbFalse` (`FamilyHOrb.lean`: the orbit classes).
-/

namespace NahmDR

namespace FamilyH

open scoped IntermediateField in
/-- **Family H: `[K : ℚ] ≤ 4`.** -/
theorem famH_finrank_le_four (τ B C r : ℚ) (hτ : 1 < τ)
    (x y : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hN₁ : 1 - x = x ^ ((1 : ℚ) : ℝ) * y ^ ((-1 : ℚ) : ℝ))
    (hN₂ : 1 - y = x ^ ((-1 : ℚ) : ℝ) * y ^ ((τ : ℚ) : ℝ))
    (hlam₁ : lamAt 1 (-1) τ B C x y 1 = r)
    (hlam : ∀ j ∈ ({2, 3} : Finset ℕ), lamAt 1 (-1) τ B C x y j = 0) :
    FiniteDimensional ℚ (jointField x y) ∧ Module.finrank ℚ (jointField x y) ≤ 4 :=
  famH_finrank_le_four_of orbFalse τ B C r hτ x y hx hy hN₁ hN₂ hlam₁ hlam

end FamilyH

end NahmDR
