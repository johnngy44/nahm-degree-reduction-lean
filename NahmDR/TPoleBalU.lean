import NahmDR.TPoleSer
import NahmDR.TCount
import NahmDR.Geom7

/-!
# The branch series on the disc of radius `7^{-7/24}`: graded bounds (Section 11.28)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 11.24 and
11.28. In the balanced case `A = E` the cubic coefficient of the first-coefficient equation can
cancel, and the Weierstrass degree on the disc `v(1 - y) ≥ ρ = 7/24` is read off from the quartic
and quintic coefficients. This needs more of the branch series `U(c·t) = Σ uₙ cⁿ tⁿ`,
`‖c‖ = 7^{-7/24}`, than `‖uₙ cⁿ‖ < 1`:

* `‖uₙ cⁿ‖ ≤ ‖c‖` for `n ≥ 1`, `≤ ‖c‖²` for `n ≥ 2`, and `< ‖c‖²` for `n ≥ 3`
  (`norm_coeff_USerC_le_c`, `…_le_c2`, `…_lt_c2`), from `v₇(n + 1) ≤ n/6`;
* the same three bounds for every power `U(c·t)^u` (`norm_coeff_USerC_pow_le_c`, …);
* the linear and quadratic coefficients of `U²` and `U³` (`coeff_one_USerC_pow`,
  `coeff_two_USerC_sq`, `coeff_two_USerC_cube`);
* `u₂ - u₁² = (1 - h²)/12`, a unit when `v₇(h) > 0` (`uCoeff_two_sub_sq`,
  `norm_coeff_two_sub_sq`). This is the coefficient `-(u₁² - u₂)` of `v²` in `1/U(v)` that keeps
  the quintic coefficient from cancelling together with the quartic one.
-/

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Chart1 NahmDR.Depth11

namespace NahmDR.Shift11

/-! ## One coefficient -/

/-- `7^v = 7^{-(-v)}` as a real power. -/
theorem seven_pow_eq_rpow (v : ℕ) : (7 : ℝ) ^ v = (7 : ℝ) ^ (-(-(v : ℝ))) := by
  rw [neg_neg, Real.rpow_natCast]

/-- `‖uₖ cᵏ‖ ≤ ‖c‖ᵉ` whenever `24 v₇(k + 1) + 7e ≤ 7k`. -/
theorem norm_uc_le (hp : ℤ_[7]) {c : C7} (hc : ‖c‖ = (7 : ℝ) ^ (-(7 / 24 : ℝ))) {k e : ℕ}
    (h : 24 * padicValNat 7 (k + 1) + 7 * e ≤ 7 * k) :
    ‖(PowerSeries.coeff k) (USerC hp c)‖ ≤ ‖c‖ ^ e := by
  rw [coeff_USerC, norm_mul, norm_ιQ, norm_pow]
  have h1 : ‖uCoeff hp k‖ * ‖c‖ ^ k ≤ (7 : ℝ) ^ padicValNat 7 (k + 1) * ‖c‖ ^ k :=
    mul_le_mul_of_nonneg_right (norm_uCoeff_le hp k) (pow_nonneg (norm_nonneg _) k)
  refine h1.trans ?_
  rw [hc, rpow7_npow, rpow7_npow, seven_pow_eq_rpow, rpow7_mul]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h' : (24 * (padicValNat 7 (k + 1) : ℝ) + 7 * (e : ℝ) ≤ 7 * (k : ℝ)) := by exact_mod_cast h
  linarith

/-- `‖uₖ cᵏ‖ < ‖c‖ᵉ` whenever `24 v₇(k + 1) + 7e < 7k`. -/
theorem norm_uc_lt (hp : ℤ_[7]) {c : C7} (hc : ‖c‖ = (7 : ℝ) ^ (-(7 / 24 : ℝ))) {k e : ℕ}
    (h : 24 * padicValNat 7 (k + 1) + 7 * e < 7 * k) :
    ‖(PowerSeries.coeff k) (USerC hp c)‖ < ‖c‖ ^ e := by
  rw [coeff_USerC, norm_mul, norm_ιQ, norm_pow]
  have h1 : ‖uCoeff hp k‖ * ‖c‖ ^ k ≤ (7 : ℝ) ^ padicValNat 7 (k + 1) * ‖c‖ ^ k :=
    mul_le_mul_of_nonneg_right (norm_uCoeff_le hp k) (pow_nonneg (norm_nonneg _) k)
  refine h1.trans_lt ?_
  rw [hc, rpow7_npow, rpow7_npow, seven_pow_eq_rpow, rpow7_mul]
  refine rpow7_lt_rpow7.mpr ?_
  have h' : (24 * (padicValNat 7 (k + 1) : ℝ) + 7 * (e : ℝ) < 7 * (k : ℝ)) := by exact_mod_cast h
  linarith

theorem norm_coeff_USerC_le_c (hp : ℤ_[7]) {c : C7} (hc : ‖c‖ = (7 : ℝ) ^ (-(7 / 24 : ℝ)))
    {k : ℕ} (hk : 1 ≤ k) : ‖(PowerSeries.coeff k) (USerC hp c)‖ ≤ ‖c‖ := by
  have h6 := six_mul_padicValNat_le k
  have h := norm_uc_le hp hc (k := k) (e := 1) (by omega)
  rwa [pow_one] at h

theorem norm_coeff_USerC_le_c2 (hp : ℤ_[7]) {c : C7} (hc : ‖c‖ = (7 : ℝ) ^ (-(7 / 24 : ℝ)))
    {k : ℕ} (hk : 2 ≤ k) : ‖(PowerSeries.coeff k) (USerC hp c)‖ ≤ ‖c‖ ^ 2 := by
  have h6 := six_mul_padicValNat_le k
  exact norm_uc_le hp hc (by omega)

theorem norm_coeff_USerC_lt_c2 (hp : ℤ_[7]) {c : C7} (hc : ‖c‖ = (7 : ℝ) ^ (-(7 / 24 : ℝ)))
    {k : ℕ} (hk : 3 ≤ k) : ‖(PowerSeries.coeff k) (USerC hp c)‖ < ‖c‖ ^ 2 := by
  have h6 := six_mul_padicValNat_le k
  exact norm_uc_lt hp hc (by omega)

/-! ## Powers -/

/-- Positive-degree coefficients of `U(c·t)^u` have norm `≤ ‖c‖`. -/
theorem norm_coeff_USerC_pow_le_c (hp : ℤ_[7]) {c : C7} (hc6 : 7 * ‖c‖ ^ 6 < 1)
    (hc : ‖c‖ = (7 : ℝ) ^ (-(7 / 24 : ℝ))) (u : ℕ) :
    ∀ {k : ℕ}, 1 ≤ k → ‖(PowerSeries.coeff k) (USerC hp c ^ u)‖ ≤ ‖c‖ := by
  induction u with
  | zero =>
    intro k hk
    rw [pow_zero, coeff_one, if_neg (by omega), norm_zero]
    exact norm_nonneg _
  | succ u ih =>
    intro k hk
    rw [pow_succ, coeff_mul]
    obtain ⟨p, hmem, hle⟩ := IsUltrametricDist.exists_norm_finset_sum_le_of_nonempty
      (⟨(0, k), by simp⟩ : (Finset.antidiagonal k).Nonempty)
      (fun p : ℕ × ℕ =>
        (PowerSeries.coeff p.1) (USerC hp c ^ u) * (PowerSeries.coeff p.2) (USerC hp c))
    have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hmem
    refine hle.trans ?_
    rw [norm_mul]
    rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
    · rw [h0, coeff_USerC_zero, norm_one, mul_one]
      exact ih (by omega)
    · calc ‖(PowerSeries.coeff p.1) (USerC hp c ^ u)‖ * ‖(PowerSeries.coeff p.2) (USerC hp c)‖
          ≤ 1 * ‖c‖ :=
            mul_le_mul (norm_coeff_USerC_pow_le hp c hc6 u p.1) (norm_coeff_USerC_le_c hp hc hpos)
              (norm_nonneg _) zero_le_one
        _ = ‖c‖ := one_mul _

/-- Coefficients of `U(c·t)^u` of degree at least two have norm `≤ ‖c‖²`. -/
theorem norm_coeff_USerC_pow_le_c2 (hp : ℤ_[7]) {c : C7} (hc6 : 7 * ‖c‖ ^ 6 < 1)
    (hc : ‖c‖ = (7 : ℝ) ^ (-(7 / 24 : ℝ))) (u : ℕ) :
    ∀ {k : ℕ}, 2 ≤ k → ‖(PowerSeries.coeff k) (USerC hp c ^ u)‖ ≤ ‖c‖ ^ 2 := by
  induction u with
  | zero =>
    intro k hk
    rw [pow_zero, coeff_one, if_neg (by omega), norm_zero]
    exact pow_nonneg (norm_nonneg _) 2
  | succ u ih =>
    intro k hk
    rw [pow_succ, coeff_mul]
    obtain ⟨p, hmem, hle⟩ := IsUltrametricDist.exists_norm_finset_sum_le_of_nonempty
      (⟨(0, k), by simp⟩ : (Finset.antidiagonal k).Nonempty)
      (fun p : ℕ × ℕ =>
        (PowerSeries.coeff p.1) (USerC hp c ^ u) * (PowerSeries.coeff p.2) (USerC hp c))
    have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hmem
    refine hle.trans ?_
    rw [norm_mul]
    rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
    · rw [h0, coeff_USerC_zero, norm_one, mul_one]
      exact ih (by omega)
    · rcases Nat.lt_or_ge p.2 2 with hlt | hge
      · calc ‖(PowerSeries.coeff p.1) (USerC hp c ^ u)‖ * ‖(PowerSeries.coeff p.2) (USerC hp c)‖
            ≤ ‖c‖ * ‖c‖ :=
              mul_le_mul (norm_coeff_USerC_pow_le_c hp hc6 hc u (by omega))
                (norm_coeff_USerC_le_c hp hc hpos) (norm_nonneg _) (norm_nonneg _)
          _ = ‖c‖ ^ 2 := (sq ‖c‖).symm
      · calc ‖(PowerSeries.coeff p.1) (USerC hp c ^ u)‖ * ‖(PowerSeries.coeff p.2) (USerC hp c)‖
            ≤ 1 * ‖c‖ ^ 2 :=
              mul_le_mul (norm_coeff_USerC_pow_le hp c hc6 u p.1)
                (norm_coeff_USerC_le_c2 hp hc hge) (norm_nonneg _) zero_le_one
          _ = ‖c‖ ^ 2 := one_mul _

/-- Coefficients of `U(c·t)^u` of degree at least three have norm `< ‖c‖²`. -/
theorem norm_coeff_USerC_pow_lt_c2 (hp : ℤ_[7]) {c : C7} (hc6 : 7 * ‖c‖ ^ 6 < 1)
    (hc : ‖c‖ = (7 : ℝ) ^ (-(7 / 24 : ℝ))) (u : ℕ) :
    ∀ {k : ℕ}, 3 ≤ k → ‖(PowerSeries.coeff k) (USerC hp c ^ u)‖ < ‖c‖ ^ 2 := by
  have hcpos : 0 < ‖c‖ := by
    rw [hc]
    exact rpow7_pos _
  have hc1 : ‖c‖ < 1 := norm_lt_one_of_seven hc6
  have hc2pos : 0 < ‖c‖ ^ 2 := pow_pos hcpos 2
  induction u with
  | zero =>
    intro k hk
    rw [pow_zero, coeff_one, if_neg (by omega), norm_zero]
    exact hc2pos
  | succ u ih =>
    intro k hk
    rw [pow_succ, coeff_mul]
    obtain ⟨p, hmem, hle⟩ := IsUltrametricDist.exists_norm_finset_sum_le_of_nonempty
      (⟨(0, k), by simp⟩ : (Finset.antidiagonal k).Nonempty)
      (fun p : ℕ × ℕ =>
        (PowerSeries.coeff p.1) (USerC hp c ^ u) * (PowerSeries.coeff p.2) (USerC hp c))
    have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hmem
    refine hle.trans_lt ?_
    rw [norm_mul]
    rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
    · rw [h0, coeff_USerC_zero, norm_one, mul_one]
      exact ih (by omega)
    · rcases Nat.lt_or_ge p.2 3 with hlt3 | hge3
      · rcases Nat.lt_or_ge p.2 2 with hlt2 | hge2
        · -- `p.2 = 1`, `p.1 ≥ 2`
          calc ‖(PowerSeries.coeff p.1) (USerC hp c ^ u)‖ *
                ‖(PowerSeries.coeff p.2) (USerC hp c)‖
              ≤ ‖c‖ ^ 2 * ‖c‖ :=
                mul_le_mul (norm_coeff_USerC_pow_le_c2 hp hc6 hc u (by omega))
                  (norm_coeff_USerC_le_c hp hc hpos) (norm_nonneg _) hc2pos.le
            _ < ‖c‖ ^ 2 * 1 := mul_lt_mul_of_pos_left hc1 hc2pos
            _ = ‖c‖ ^ 2 := mul_one _
        · -- `p.2 = 2`, `p.1 ≥ 1`
          calc ‖(PowerSeries.coeff p.1) (USerC hp c ^ u)‖ *
                ‖(PowerSeries.coeff p.2) (USerC hp c)‖
              ≤ ‖c‖ * ‖c‖ ^ 2 :=
                mul_le_mul (norm_coeff_USerC_pow_le_c hp hc6 hc u (by omega))
                  (norm_coeff_USerC_le_c2 hp hc hge2) (norm_nonneg _) hcpos.le
            _ < 1 * ‖c‖ ^ 2 := mul_lt_mul_of_pos_right hc1 hc2pos
            _ = ‖c‖ ^ 2 := one_mul _
      · calc ‖(PowerSeries.coeff p.1) (USerC hp c ^ u)‖ * ‖(PowerSeries.coeff p.2) (USerC hp c)‖
            ≤ 1 * ‖(PowerSeries.coeff p.2) (USerC hp c)‖ :=
              mul_le_mul_of_nonneg_right (norm_coeff_USerC_pow_le hp c hc6 u p.1) (norm_nonneg _)
          _ = ‖(PowerSeries.coeff p.2) (USerC hp c)‖ := one_mul _
          _ < ‖c‖ ^ 2 := norm_coeff_USerC_lt_c2 hp hc hge3

/-! ## The linear and quadratic coefficients of `U²` and `U³` -/

theorem coeff_one_USerC_sq (hp : ℤ_[7]) (c : C7) :
    (PowerSeries.coeff 1) (USerC hp c ^ 2) = 2 * (PowerSeries.coeff 1) (USerC hp c) := by
  have h := (NahmDR.TCount.coeff_pow_of_one (USerC hp c) (coeff_USerC_zero hp c) 2).2.1
  exact_mod_cast h

theorem coeff_one_USerC_cube (hp : ℤ_[7]) (c : C7) :
    (PowerSeries.coeff 1) (USerC hp c ^ 3) = 3 * (PowerSeries.coeff 1) (USerC hp c) := by
  have h := (NahmDR.TCount.coeff_pow_of_one (USerC hp c) (coeff_USerC_zero hp c) 3).2.1
  exact_mod_cast h

theorem coeff_two_USerC_sq (hp : ℤ_[7]) (c : C7) :
    (PowerSeries.coeff 2) (USerC hp c ^ 2) =
      2 * (PowerSeries.coeff 2) (USerC hp c) + (PowerSeries.coeff 1) (USerC hp c) ^ 2 := by
  have h := (NahmDR.TCount.coeff_pow_of_one (USerC hp c) (coeff_USerC_zero hp c) 2).2.2
  rw [show Nat.choose 2 2 = 1 from by decide, Nat.cast_one, one_mul] at h
  exact_mod_cast h

theorem coeff_two_USerC_cube (hp : ℤ_[7]) (c : C7) :
    (PowerSeries.coeff 2) (USerC hp c ^ 3) =
      3 * (PowerSeries.coeff 2) (USerC hp c) + 3 * (PowerSeries.coeff 1) (USerC hp c) ^ 2 := by
  have h := (NahmDR.TCount.coeff_pow_of_one (USerC hp c) (coeff_USerC_zero hp c) 3).2.2
  rw [show Nat.choose 3 2 = 3 from by decide] at h
  exact_mod_cast h

/-! ## `u₂ - u₁²` is a unit -/

/-- `u₂ - u₁² = (1 - h²)/12`. -/
theorem uCoeff_two_sub_sq (h : ℤ_[7]) :
    uCoeff h 2 - uCoeff h 1 ^ 2 = (1 - (h : ℚ_[7]) ^ 2) / 12 := by
  have e : (((1 : ℕ) : ℤ_[7]) + 1) * Ring.choose (h - 1) 2 =
      (h - 1) * Ring.choose (h - 1 - 1) 1 := choose_absorb (h - 1) 1
  rw [Ring.choose_one_right, Nat.cast_one] at e
  have e2 := congrArg (fun z : ℤ_[7] => (z : ℚ_[7])) e
  simp only [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_one] at e2
  have h1 : uCoeff h 1 = (1 - (h : ℚ_[7])) / 2 := by
    rw [uCoeff, Ring.choose_one_right]
    push_cast
    ring
  rw [h1, uCoeff]
  push_cast
  linear_combination (1 / 6 : ℚ_[7]) * e2

/-- `‖[t²]U - ([t¹]U)²‖ = ‖c‖²` when `v₇(h) > 0`. -/
theorem norm_coeff_two_sub_sq (hp : ℤ_[7]) (hh : ‖hp‖ < 1) (c : C7) :
    ‖(PowerSeries.coeff 2) (USerC hp c) - (PowerSeries.coeff 1) (USerC hp c) ^ 2‖ = ‖c‖ ^ 2 := by
  have e : (PowerSeries.coeff 2) (USerC hp c) - (PowerSeries.coeff 1) (USerC hp c) ^ 2 =
      (1 - ιC hp ^ 2) / 12 * c ^ 2 := by
    have e1 := congrArg ιQ (uCoeff_two_sub_sq hp)
    rw [map_sub, map_pow, map_div₀, map_sub, map_pow, map_one, map_ofNat] at e1
    have e2 : ιQ (hp : ℚ_[7]) = ιC hp := rfl
    rw [e2] at e1
    rw [coeff_USerC, coeff_USerC, ← e1]
    ring
  have hsmall : ‖ιC hp ^ 2‖ < 1 := by
    rw [norm_pow, norm_ιC]
    exact pow_lt_one₀ (norm_nonneg _) hh (by norm_num)
  have hne : ‖(1 : C7)‖ ≠ ‖-(ιC hp ^ 2)‖ := by
    rw [norm_one, norm_neg]
    exact hsmall.ne'
  have h1 : ‖(1 : C7) - ιC hp ^ 2‖ = 1 := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one, norm_neg,
      max_eq_left hsmall.le]
  rw [e, norm_mul, norm_div, h1, C7.norm_twelve, div_one, one_mul, norm_pow]

end NahmDR.Shift11
