import NahmDR.Branch7

/-!
# The coefficient bound for `U` on the nonunit disc (Section 10.1, Lemma 11.11)

On a nonunit place of the canonical chart the principal branch is
`X = −(1 − v)ʰ = −1 + h v U(v)` with

  `U(v) = ∑ₙ (−1)ⁿ C(h − 1, n)/(n + 1) · vⁿ`.

Part 1 of the formalisation of Lemma 11.11 (row E1b.n.pole):

* `six_mul_padicValNat_le`: `6 v₇(n + 1) ≤ n`, the estimate `v₇(n + 1) ≤ n/6` of Section 10.1;
* `choose_absorb`: `(n + 1) C(r, n + 1) = r C(r − 1, n)` in `ℤ₇`;
* `uCoeff`, with `h · uₙ = (−1)ⁿ C(h, n + 1)` (`h_mul_uCoeff`) and `‖uₙ‖ ≤ 7^{v₇(n+1)}`
  (`norm_uCoeff_le`);
* `norm_uCoeff_mul_lt`: on a disc of radius `‖c‖` with `7‖c‖⁶ < 1` (that is `ρ > 1/6`), every
  coefficient of `U(c t)` beyond the constant one has norm `< 1`;
* `one_sub_br`: `1 − (1 + ξ)ʰ = h · (−ξ) · U(−ξ)`, so with `ξ = −v` the branch gives
  `1 + X = h v U(v)`.
-/

open PowerSeries

namespace NahmDR.Gauss7

open NahmDR.Strassmann NahmDR.Branch7

/-- `v₇(n + 1) ≤ n/6`. -/
theorem six_mul_padicValNat_le (n : ℕ) : 6 * padicValNat 7 (n + 1) ≤ n := by
  have h7 : 7 ^ padicValNat 7 (n + 1) ≤ n + 1 :=
    Nat.le_of_dvd (Nat.succ_pos n) pow_padicValNat_dvd
  have hb : ∀ k : ℕ, 1 + 6 * k ≤ 7 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : 1 ≤ 7 ^ k := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ]
      omega
  have := hb (padicValNat 7 (n + 1))
  omega

/-- `‖m‖⁻¹ = 7^{v₇(m)}` in `ℚ₇`. -/
theorem norm_natCast_inv (m : ℕ) (hm : m ≠ 0) :
    ‖(m : ℚ_[7])‖⁻¹ = (7 : ℝ) ^ padicValNat 7 m := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hm), Padic.valuation_natCast,
    zpow_neg, inv_inv, zpow_natCast]
  norm_num

/-- **Absorption.** `(n + 1) C(r, n + 1) = r C(r − 1, n)` in `ℤ₇`. -/
theorem choose_absorb (r : ℤ_[7]) (n : ℕ) :
    ((n : ℤ_[7]) + 1) * Ring.choose r (n + 1) = r * Ring.choose (r - 1) n := by
  have hf : ((n.factorial : ℕ) : ℤ_[7]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hf
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r (n + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose (r - 1) n
  rw [← Polynomial.aeval_eq_smeval, nsmul_eq_mul] at h1 h2
  rw [descPochhammer_succ_left, map_mul, Polynomial.aeval_X, Polynomial.aeval_comp, map_sub,
    Polynomial.aeval_X, map_one, h2, Nat.factorial_succ, Nat.cast_mul] at h1
  push_cast at h1
  linear_combination -h1

/-- The coefficients `uₙ = (−1)ⁿ C(h − 1, n)/(n + 1)` of `U`. -/
noncomputable def uCoeff (h : ℤ_[7]) (n : ℕ) : ℚ_[7] :=
  (-1) ^ n * ((Ring.choose (h - 1) n : ℤ_[7]) : ℚ_[7]) / ((n : ℚ_[7]) + 1)

theorem uCoeff_zero (h : ℤ_[7]) : uCoeff h 0 = 1 := by
  simp [uCoeff]

/-- `h uₙ = (−1)ⁿ C(h, n + 1)`: `h v U(v)` is `1 − (1 − v)ʰ`. -/
theorem h_mul_uCoeff (h : ℤ_[7]) (n : ℕ) :
    (h : ℚ_[7]) * uCoeff h n = (-1) ^ n * ((Ring.choose h (n + 1) : ℤ_[7]) : ℚ_[7]) := by
  have hab := congrArg (fun z : ℤ_[7] => (z : ℚ_[7])) (choose_absorb h n)
  simp only [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_natCast, PadicInt.coe_one] at hab
  have hn : ((n : ℚ_[7]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have e : (h : ℚ_[7]) * ((-1) ^ n * ((Ring.choose (h - 1) n : ℤ_[7]) : ℚ_[7])) =
      ((n : ℚ_[7]) + 1) * ((-1) ^ n * ((Ring.choose h (n + 1) : ℤ_[7]) : ℚ_[7])) := by
    linear_combination -(-1 : ℚ_[7]) ^ n * hab
  rw [uCoeff, mul_div_assoc', e, mul_div_cancel_left₀ _ hn]

/-- `‖uₙ‖ ≤ 7^{v₇(n+1)}`. -/
theorem norm_uCoeff_le (h : ℤ_[7]) (n : ℕ) : ‖uCoeff h n‖ ≤ (7 : ℝ) ^ padicValNat 7 (n + 1) := by
  rw [uCoeff, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    ← Nat.cast_succ, div_eq_mul_inv, norm_natCast_inv (n + 1) (Nat.succ_ne_zero n)]
  exact mul_le_of_le_one_left (by positivity) (Ring.choose (h - 1) n).2

/-- **The all-orders estimate.** On a disc of radius `‖c‖` with `7‖c‖⁶ < 1` (i.e. `ρ > 1/6`),
`‖uₙ cⁿ‖ < 1` for every `n ≥ 1`. -/
theorem norm_uCoeff_mul_lt (h : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖ιQ (uCoeff h n) * c ^ n‖ < 1 := by
  rw [norm_mul, norm_ιQ, norm_pow]
  have h6 : 6 * padicValNat 7 (n + 1) ≤ n := six_mul_padicValNat_le n
  have hx : ‖uCoeff h n‖ * ‖c‖ ^ n ≤ (7 : ℝ) ^ padicValNat 7 (n + 1) * ‖c‖ ^ n :=
    mul_le_mul_of_nonneg_right (norm_uCoeff_le h n) (by positivity)
  refine hx.trans_lt ?_
  have hpos : 0 ≤ (7 : ℝ) ^ padicValNat 7 (n + 1) * ‖c‖ ^ n := by positivity
  have key : ((7 : ℝ) ^ padicValNat 7 (n + 1) * ‖c‖ ^ n) ^ 6 < 1 := by
    calc ((7 : ℝ) ^ padicValNat 7 (n + 1) * ‖c‖ ^ n) ^ 6
        = (7 : ℝ) ^ (6 * padicValNat 7 (n + 1)) * (‖c‖ ^ 6) ^ n := by ring
      _ ≤ (7 : ℝ) ^ n * (‖c‖ ^ 6) ^ n :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h6) (by positivity)
      _ = (7 * ‖c‖ ^ 6) ^ n := (mul_pow _ _ _).symm
      _ < 1 := pow_lt_one₀ (by positivity) hc (by omega)
  exact (pow_lt_one_iff_of_nonneg hpos (by norm_num)).mp key

/-- **The branch and `U`.** `1 − (1 + ξ)ʰ = h (−ξ) U(−ξ)`; with `ξ = −v`, `1 + X = h v U(v)`. -/
theorem one_sub_br (h : ℤ_[7]) {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) :
    1 - ((br h hξ : O7) : C7) =
      ιQ (h : ℚ_[7]) * (-(ξ : C7)) * StrassmannC.ev (fun n => ιQ (uCoeff h n)) (-(ξ : C7)) := by
  have hpow : StrassmannC.Null fun n => (ξ : C7) ^ n := by
    unfold StrassmannC.Null
    simpa [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hξ
  have hs : Summable fun n => ιC (Ring.choose h n) * (ξ : C7) ^ n :=
    (hpow.of_le fun n => by
      rw [norm_mul, norm_ιC]
      exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).summable
  have e1 : ((br h hξ : O7) : C7) = ∑' n, ιC (Ring.choose h n) * (ξ : C7) ^ n := by
    rw [br, coe_eval₂Hom_eq_ev _ hξ, StrassmannC.ev]
    refine tsum_congr fun n => ?_
    rw [binomialSeries_coeff, smul_eq_mul, mul_one]
  have e2 : ∑' n, ιC (Ring.choose h n) * (ξ : C7) ^ n =
      1 + ∑' n, ιC (Ring.choose h (n + 1)) * (ξ : C7) ^ (n + 1) := by
    rw [hs.tsum_eq_zero_add, pow_zero, mul_one, Ring.choose_zero_right, map_one]
  have hterm : ∀ n : ℕ, ιQ (h : ℚ_[7]) * (-(ξ : C7)) * (ιQ (uCoeff h n) * (-(ξ : C7)) ^ n) =
      -(ιC (Ring.choose h (n + 1)) * (ξ : C7) ^ (n + 1)) := fun n => by
    have hu := congrArg ιQ (h_mul_uCoeff h n)
    simp only [map_mul, map_pow, map_neg, map_one] at hu
    have hp : (-(ξ : C7)) ^ n = (-1) ^ n * (ξ : C7) ^ n := neg_pow _ n
    have e : ((-1 : C7) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hC : ιC (Ring.choose h (n + 1)) = ιQ ((Ring.choose h (n + 1) : ℤ_[7]) : ℚ_[7]) := rfl
    rw [hC]
    linear_combination (ιQ (h : ℚ_[7]) * ιQ (uCoeff h n) * -(ξ : C7)) * hp +
      (-(-1 : C7) ^ n * (ξ : C7) ^ (n + 1)) * hu +
      (-(ιQ ((Ring.choose h (n + 1) : ℤ_[7]) : ℚ_[7]) * (ξ : C7) ^ (n + 1))) * e
  rw [e1, e2, StrassmannC.ev, ← tsum_mul_left]
  simp_rw [hterm]
  rw [tsum_neg]
  ring

end NahmDR.Gauss7
