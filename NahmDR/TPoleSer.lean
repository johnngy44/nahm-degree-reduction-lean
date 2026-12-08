import NahmDR.TPolePr

/-!
# The branch series `U(c·t)` over `ℂ₇` and its powers (Section 11.24, Strassmann setup)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.24. To
count the nonunit places by Strassmann we expand the first-coefficient equation (11.4) along the
rescaled disc `v = c·t`, `‖c‖ = 7^{-7/24}`. The only non-constant factor is the principal branch
`U(c·t)`, here `USerC` over `ℂ₇`. The power-series coefficients of every power `USerC^u` have norm
`≤ 1`, and norm `< 1` in positive degree (`norm_coeff_USerC_pow_le`, `norm_coeff_USerC_pow_lt`).
This is exactly the input that makes a degree-`n` coefficient of a monomial `κ · vⁱ · Uᵘ` carry the
full weight of `κ` and be strictly smaller once `n > i` — the mechanism behind the Strassmann
degree bound.
-/

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7

namespace NahmDR.Shift11

variable (h : ℤ_[7]) (c : C7)

/-- The branch series `U(c·t) = Σ uₙ cⁿ tⁿ` over `ℂ₇`. -/
noncomputable def USerC : PowerSeries C7 := PowerSeries.mk fun n => ιQ (uCoeff h n) * c ^ n

@[simp] theorem coeff_USerC (n : ℕ) :
    (PowerSeries.coeff n) (USerC h c) = ιQ (uCoeff h n) * c ^ n := coeff_mk _ _

theorem coeff_USerC_zero : (PowerSeries.coeff 0) (USerC h c) = 1 := by
  rw [coeff_USerC, uCoeff_zero, pow_zero, mul_one, map_one]

/-- Every coefficient of `U(c·t)` has norm `≤ 1`. -/
theorem norm_coeff_USerC_le (hc : 7 * ‖c‖ ^ 6 < 1) (n : ℕ) :
    ‖(PowerSeries.coeff n) (USerC h c)‖ ≤ 1 := by
  rw [coeff_USerC]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [uCoeff_zero, pow_zero, mul_one, map_one, norm_one]
  · exact (norm_uCoeff_mul_lt h hc hn).le

/-- Positive-degree coefficients of `U(c·t)` have norm `< 1`. -/
theorem norm_coeff_USerC_lt (hc : 7 * ‖c‖ ^ 6 < 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖(PowerSeries.coeff n) (USerC h c)‖ < 1 := by
  rw [coeff_USerC]; exact norm_uCoeff_mul_lt h hc hn

/-- Every coefficient of `U(c·t)^u` has norm `≤ 1`. -/
theorem norm_coeff_USerC_pow_le (hc : 7 * ‖c‖ ^ 6 < 1) (u : ℕ) :
    ∀ n, ‖(PowerSeries.coeff n) (USerC h c ^ u)‖ ≤ 1 := by
  induction u with
  | zero =>
    intro n
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ u ih =>
    intro n
    rw [pow_succ, coeff_mul]
    obtain ⟨p, -, hle⟩ := IsUltrametricDist.exists_norm_finset_sum_le_of_nonempty
      (⟨(0, n), by simp⟩ : (Finset.antidiagonal n).Nonempty)
      (fun p : ℕ × ℕ => (PowerSeries.coeff p.1) (USerC h c ^ u) * (PowerSeries.coeff p.2) (USerC h c))
    refine hle.trans ?_
    rw [norm_mul]
    exact mul_le_one₀ (ih p.1) (norm_nonneg _) (norm_coeff_USerC_le h c hc p.2)

/-- Positive-degree coefficients of `U(c·t)^u` have norm `< 1`. -/
theorem norm_coeff_USerC_pow_lt (hc : 7 * ‖c‖ ^ 6 < 1) (u : ℕ) :
    ∀ {n : ℕ}, 1 ≤ n → ‖(PowerSeries.coeff n) (USerC h c ^ u)‖ < 1 := by
  induction u with
  | zero =>
    intro n hn
    rw [pow_zero, coeff_one, if_neg (by omega), norm_zero]
    exact one_pos
  | succ u ih =>
    intro n hn
    rw [pow_succ, coeff_mul]
    obtain ⟨p, hp, hle⟩ := IsUltrametricDist.exists_norm_finset_sum_le_of_nonempty
      (⟨(0, n), by simp⟩ : (Finset.antidiagonal n).Nonempty)
      (fun p : ℕ × ℕ => (PowerSeries.coeff p.1) (USerC h c ^ u) * (PowerSeries.coeff p.2) (USerC h c))
    have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    refine hle.trans_lt ?_
    rw [norm_mul]
    rcases Nat.eq_zero_or_pos p.2 with hp2 | hp2
    · -- second factor degree 0, first factor positive degree
      have hp1 : 1 ≤ p.1 := by omega
      rw [hp2, coeff_USerC_zero, norm_one, mul_one]
      exact ih hp1
    · exact mul_lt_one_of_nonneg_of_lt_one_right (norm_coeff_USerC_pow_le h c hc u p.1)
        (norm_nonneg _) (norm_coeff_USerC_lt h c hc hp2)

end NahmDR.Shift11
