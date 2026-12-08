import NahmDR.TPoleGauss

/-!
# Principal valuations of the τ-pole chart and the integral regime (Section 11.24)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.24. The
three principal terms of the first-coefficient equation (11.4) on the disc `v(1-y) ≥ ρ = 7/24`
carry the valuations

  `P₁ = min(0, 2b) + 3ρ - 3T`,  `P₂ = s + 2c + 3ρ - 3T`,  `P₃ = c_R + s + 4ρ - 3T`

(`s = v₇(h)`, `T = -v₇(τ)`, `b = v₇(J)`, `c = v₇(K)`, `c_R = v₇(R)`). `TPoleGauss.norm_E24_lt`
bounds the error by `7^{-min(P₁, P₂, P₃)}`. In the **integral regime** (`b, c, c_R ≥ 0`, `s ≥ 1`)
the first term `P₁ = 3ρ - 3T` is the strict minimum (`Pmin_integral`), so the error is bounded by
`7^{-(3ρ - 3T)}` (`norm_E24_lt_integral`) — the Strassmann degree is `3`. The `R`-pole regime
(degree `4`) and the balanced/shift-pole regime (degree `5`, excluded by Proposition 11.20) follow
the same pattern and are developed in later files.
-/

open NahmDR.Strassmann NahmDR.Gauss7

namespace NahmDR.Shift11

/-- In the integral regime the first principal term `P₁ = 3ρ - 3T` is the minimum of the three. -/
theorem Pmin_integral {s T b c cR : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hcR : 0 ≤ cR) (hs : 1 ≤ s) :
    min (min (min 0 (2 * b)) (s + 2 * c) + 3 * (7 / 24) - 3 * T)
      (cR + s + 4 * (7 / 24) - 3 * T) = 3 * (7 / 24) - 3 * T := by
  have h1 : min 0 (2 * b) = 0 := min_eq_left (by linarith)
  have h2 : min (min 0 (2 * b)) (s + 2 * c) = 0 := by
    rw [h1]; exact min_eq_left (by linarith)
  rw [h2, zero_add]
  exact min_eq_left (by linarith)

/-- **The error bound on the disc, integral regime.** On `v(v) ≥ 7/24`, with `J, K, R` integral and
`‖τ‖ = 7^T` a pole, the error is strictly smaller than the degree-3 principal term. -/
theorem norm_E24_lt_integral {v U h τ J K R : C7} {s T b c cR : ℝ} (hs : 1 ≤ s) (hT : 1 ≤ T)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hcR : 0 ≤ cR)
    (hv : ‖v‖ = (7 : ℝ) ^ (-(7 / 24 : ℝ))) (hU : ‖U‖ ≤ 1) (hh : ‖h‖ = (7 : ℝ) ^ (-s))
    (hτ : ‖τ‖ = (7 : ℝ) ^ (-(-T))) (hJ : ‖J‖ ≤ (7 : ℝ) ^ (-b)) (hK : ‖K‖ ≤ (7 : ℝ) ^ (-c))
    (hR : ‖R‖ ≤ (7 : ℝ) ^ (-cR)) :
    ‖E24 v U h τ J K R‖ < (7 : ℝ) ^ (-(3 * (7 / 24 : ℝ) - 3 * T)) := by
  have hlt := norm_E24_lt hs hT hv hU hh hτ hJ hK hR
  rwa [Pmin_integral hb hc hcR hs] at hlt

end NahmDR.Shift11
