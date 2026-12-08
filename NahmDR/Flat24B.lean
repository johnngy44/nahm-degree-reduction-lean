import NahmDR.Con24C
import NahmDR.Flat24U
import NahmDR.Flat24E

/-!
# The flat fibres: from conic places to the normalised chart

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 15.3.1. A
conic place `Pl` (`a = tα`, `b = 1 + tβ`, `d = tγ`, `D = tδ`, `Ψ₁ = r̃ D³`, `Ψ₂ = Ψ₃ = Ψ₄ = 0`)
with `γ` a unit is a zero of the four equations `Fⱼ` of the normalised chart `γ = 1`
(`flat_eqs`), with

  `t′ = tγ`, `α′ = α/γ`, `β′ = β/γ`, `δ′ = δ/γ`, `ρ = t′ r̃`, `h = tα + X`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Deriv7 NahmDR.Cen22 NahmDR.Cusp24 NahmDR.FPoly NahmDR.Res22

namespace NahmDR.Con24

namespace Pl

variable {a b g B0 C0 r : ℕ} {t α β γ B C rr X Y δ : C7}

/-- `Y` in the normalised chart. -/
theorem flat_Y (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) (hγ : γ ≠ 0) :
    ((1 + t * γ * (β * γ⁻¹)) ^ 2 + t * γ * (δ * γ⁻¹)) * (t * α + X)⁻¹ - t * γ = Y := by
  have hgi : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ
  have hhi : (t * α + X) * (t * α + X)⁻¹ = 1 := mul_inv_cancel₀ P.h0
  have hD := P.hD
  unfold hessDet at hD
  have e2 : 1 + t * γ * (β * γ⁻¹) = 1 + t * β := by linear_combination t * β * hgi
  have e3 : t * γ * (δ * γ⁻¹) = t * δ := by linear_combination t * δ * hgi
  rw [e2, e3]
  linear_combination (-(t * α + X)⁻¹) * hD + (t * γ + Y) * hhi

/-- **The normalised equations** at a conic place with `γ` a unit. -/
theorem flat_eqs (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) (hγ : γ ≠ 0) {j : ℕ}
    (hj : j ∈ [1, 2, 3, 4]) :
    Flat.Fv j (t * γ) (t * α + X) (δ * γ⁻¹) (α * γ⁻¹) (β * γ⁻¹) B C (t * γ * rr) = 0 := by
  have hgi : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ P.ht0
  have hY := P.flat_Y hγ
  have e1 : t * γ * (α * γ⁻¹) = t * α := by linear_combination t * α * hgi
  have e2 : 1 + t * γ * (β * γ⁻¹) = 1 + t * β := by linear_combination t * β * hgi
  have eX : t * α + X - t * α = X := by ring
  unfold Flat.Fv
  rw [hY, e1, e2, eX]
  by_cases hj1 : j = 1
  · subst hj1
    rw [if_pos rfl, P.e1, P.hD]
    linear_combination ((t * α + X) ^ 3 * rr * δ ^ 3 * t * γ⁻¹ ^ 2 * (t * t⁻¹ + 1)) * htt -
      ((t * α + X) ^ 3 * rr * δ ^ 3 * t * γ⁻¹ ^ 2) * hgi
  · have hPsi : Psi (t * α) (1 + t * β) (t * γ) B C X Y j = 0 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with e | e | e | e
      · exact absurd e hj1
      · rw [e]
        exact P.e2
      · rw [e]
        exact P.e3
      · rw [e]
        exact P.e4
    rw [if_neg hj1, hPsi, mul_zero, zero_mul, sub_zero]

end Pl

end NahmDR.Con24
