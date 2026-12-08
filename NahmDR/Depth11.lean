import NahmDR.Geom7

/-!
# Theorem 11.14, first step: the two coordinate ranges

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.20,
"Reduction to two coordinate ranges".

At a nonunit place put `z = 1 + X`, `v = 1 - y`, `u = v(z)`, `w = v(v)`, with the canonical
valuation relation `w = h u`, `h = M/N`, `M = 7ˢ M₀`, `s ≥ 1`, `7 ∤ M₀ N`. The principal branch
gives `-X = ξ^{7ˢ}` with `ξ = y^{h₀}`, `h₀ = M₀/N`, and `v(ξ - 1) = w` (`norm_br_sub_one_eq`).

**The seventh-power step (`pow7_val_lt`, `pow7_val_gt`).** For a principal unit `a` with
`v(a - 1) = t`: `v(a⁷ - 1) = 7t` if `t < 1/6`, and `= 1 + t` if `t > 1/6`. In every case
`‖a⁷ - 1‖ < ‖a - 1‖` (`norm_pow_seven_sub_one_lt`). The proof is
`a⁷ - 1 = 7 e q + e⁷` with `e = a - 1` and `‖q‖ = 1`.

**`depth_cases`.** If `w ≤ 1/6`, then either
* `0 < u - w < 2s` and `u`, `u + w`, `w` are not integers, or
* `u - w > 2s` and `u - 2w`, `u - w`, `u`, `u + w`, `w` are not integers.

Each excluded case forces `7 ∣ N`:
* if all `s` steps multiply by seven, then `u = 7ˢ w` and `N = 7^{2s} M₀`;
* with no tie, `u = 7ʲ w + (s - j)`, and an integral `u` or `u + w` forces `7ʲ w = 1` or
  `(7ʲ + 1) w = 1`;
* in a tie, `w = 1/(6 · 7ʲ)` and `u + c w = (N + c M)/(6 · 7ʲ M)`.

The two ranges are excluded by the chart identities of Sections 11.21 and 11.22 (parts 4b, 4c).
-/

open PowerSeries Filter Topology

namespace NahmDR.Depth11

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7

/-! ## The seventh power of a principal unit -/

/-- `a⁷ - 1 = 7 e q(e) + e⁷` with `e = a - 1`. -/
noncomputable def q7 (e : C7) : C7 := 1 + 3 * e + 5 * e ^ 2 + 5 * e ^ 3 + 3 * e ^ 4 + e ^ 5

theorem pow_seven_sub_one_eq (a : C7) : a ^ 7 - 1 = 7 * (a - 1) * q7 (a - 1) + (a - 1) ^ 7 := by
  unfold q7
  ring

theorem norm_q7 {e : C7} (he : ‖e‖ < 1) : ‖q7 e‖ = 1 := by
  apply norm_eq_one_of_norm_sub_one_lt
  have heO : e ∈ O7 := mem_O7.mpr he.le
  have hm : ((3 : ℕ) : C7) + (5 : ℕ) * e + (5 : ℕ) * e ^ 2 + (3 : ℕ) * e ^ 3 + e ^ 4 ∈ O7 :=
    add_mem (add_mem (add_mem (add_mem (natCast_mem O7 3) (mul_mem (natCast_mem O7 5) heO))
      (mul_mem (natCast_mem O7 5) (pow_mem heO 2))) (mul_mem (natCast_mem O7 3) (pow_mem heO 3)))
      (pow_mem heO 4)
  have e1 : q7 e - 1 =
      e * (((3 : ℕ) : C7) + (5 : ℕ) * e + (5 : ℕ) * e ^ 2 + (3 : ℕ) * e ^ 3 + e ^ 4) := by
    unfold q7
    push_cast
    ring
  rw [e1, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mem_O7.mp hm)).trans_lt he

theorem norm_seven_term {a : C7} (ha : ‖a - 1‖ < 1) :
    ‖7 * (a - 1) * q7 (a - 1)‖ = ‖a - 1‖ / 7 := by
  rw [norm_mul, norm_mul, C7.norm_seven, norm_q7 ha]
  ring

/-- `t > 1/6`: `‖a⁷ - 1‖ = ‖a - 1‖ / 7`. -/
theorem norm_pow_seven_sub_one_of_lt {a : C7} (ha : ‖a - 1‖ < 1) (h6 : 7 * ‖a - 1‖ ^ 6 < 1) :
    ‖a ^ 7 - 1‖ = ‖a - 1‖ / 7 := by
  rcases (norm_nonneg (a - 1)).eq_or_lt with h0 | hpos
  · have ha1 : a = 1 := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
    rw [ha1, one_pow, sub_self, norm_zero, zero_div]
  · rw [pow_seven_sub_one_eq]
    have hlt : ‖(a - 1) ^ 7‖ < ‖7 * (a - 1) * q7 (a - 1)‖ := by
      rw [norm_seven_term ha, norm_pow]
      nlinarith [pow_pos hpos 6]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le,
      norm_seven_term ha]

/-- `t < 1/6`: `‖a⁷ - 1‖ = ‖a - 1‖⁷`. -/
theorem norm_pow_seven_sub_one_of_gt {a : C7} (ha : ‖a - 1‖ < 1) (h6 : 1 < 7 * ‖a - 1‖ ^ 6) :
    ‖a ^ 7 - 1‖ = ‖a - 1‖ ^ 7 := by
  have hpos : 0 < ‖a - 1‖ := by
    rcases (norm_nonneg (a - 1)).eq_or_lt with h0 | h0
    · rw [← h0] at h6
      norm_num at h6
    · exact h0
  rw [pow_seven_sub_one_eq]
  have hlt : ‖7 * (a - 1) * q7 (a - 1)‖ < ‖(a - 1) ^ 7‖ := by
    rw [norm_seven_term ha, norm_pow]
    nlinarith [pow_pos hpos 6]
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le, norm_pow]

theorem norm_pow_seven_sub_one_le {a : C7} (ha : ‖a - 1‖ < 1) :
    ‖a ^ 7 - 1‖ ≤ max (‖a - 1‖ / 7) (‖a - 1‖ ^ 7) := by
  rw [pow_seven_sub_one_eq, ← norm_seven_term ha, ← norm_pow]
  exact IsUltrametricDist.norm_add_le_max _ _

/-- The seventh power strictly shrinks a nontrivial principal unit. -/
theorem norm_pow_seven_sub_one_lt {a : C7} (ha : ‖a - 1‖ < 1) (h0 : 0 < ‖a - 1‖) :
    ‖a ^ 7 - 1‖ < ‖a - 1‖ := by
  refine (norm_pow_seven_sub_one_le ha).trans_lt (max_lt (by linarith) ?_)
  calc ‖a - 1‖ ^ 7 = ‖a - 1‖ * ‖a - 1‖ ^ 6 := by ring
    _ < ‖a - 1‖ * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ (norm_nonneg _) ha (by norm_num)) h0
    _ = ‖a - 1‖ := mul_one _

/-! ## Valuations as exponents -/

theorem rpow7_inj {x y : ℝ} (h : (7 : ℝ) ^ x = 7 ^ y) : x = y := by
  have := congrArg (Real.logb 7) h
  rwa [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_rpow (by norm_num) (by norm_num)]
    at this

theorem rpow7_npow (t : ℝ) (n : ℕ) : ((7 : ℝ) ^ (-t)) ^ n = 7 ^ (-(n * t)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

theorem rpow7_div7 (t : ℝ) : (7 : ℝ) ^ (-t) / 7 = 7 ^ (-(t + 1)) := by
  rw [neg_add, Real.rpow_add (by norm_num), Real.rpow_neg_one, div_eq_mul_inv]

theorem seven_mul_rpow7_pow6 (t : ℝ) : 7 * ((7 : ℝ) ^ (-t)) ^ 6 = 7 ^ (1 - 6 * t) := by
  rw [rpow7_npow, sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
  norm_num

/-- `v(a - 1) = t < 1/6` gives `v(a⁷ - 1) = 7t`. -/
theorem pow7_val_lt {a : C7} {t : ℝ} (ht : 0 < t) (hat : ‖a - 1‖ = (7 : ℝ) ^ (-t))
    (h6 : t < 1 / 6) : ‖a ^ 7 - 1‖ = (7 : ℝ) ^ (-(7 * t)) := by
  have ha : ‖a - 1‖ < 1 := by
    rw [hat]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgt : 1 < 7 * ‖a - 1‖ ^ 6 := by
    rw [hat, seven_mul_rpow7_pow6]
    exact Real.one_lt_rpow (by norm_num) (by linarith)
  rw [norm_pow_seven_sub_one_of_gt ha hgt, hat, rpow7_npow]
  norm_num

/-- `v(a - 1) = t > 1/6` gives `v(a⁷ - 1) = t + 1`. -/
theorem pow7_val_gt {a : C7} {t : ℝ} (ht : 0 < t) (hat : ‖a - 1‖ = (7 : ℝ) ^ (-t))
    (h6 : 1 / 6 < t) : ‖a ^ 7 - 1‖ = (7 : ℝ) ^ (-(t + 1)) := by
  have ha : ‖a - 1‖ < 1 := by
    rw [hat]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hlt : 7 * ‖a - 1‖ ^ 6 < 1 := by
    rw [hat, seven_mul_rpow7_pow6]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  rw [norm_pow_seven_sub_one_of_lt ha hlt, hat, rpow7_div7]

/-! ## Iterating the seventh power -/

/-- While `7ⁱ w < 1/6`, each step multiplies the valuation by seven. -/
theorem iter_mul {ξ : C7} {w : ℝ} (hw : 0 < w) (hξ : ‖ξ - 1‖ = (7 : ℝ) ^ (-w)) :
    ∀ k : ℕ, (∀ i < k, (7 : ℝ) ^ i * w < 1 / 6) → ‖ξ ^ 7 ^ k - 1‖ = (7 : ℝ) ^ (-(7 ^ k * w)) := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa using hξ
  | succ k ih =>
    intro hk
    have h1 := ih fun i hi => hk i (by omega)
    have ht : 0 < (7 : ℝ) ^ k * w := mul_pos (by positivity) hw
    rw [pow_succ (7 : ℕ) k, pow_mul, pow7_val_lt ht h1 (hk k (by omega))]
    congr 1
    ring

/-- Once the valuation exceeds `1/6`, each step adds one. -/
theorem iter_add {ξ : C7} {j : ℕ} {t : ℝ} (ht : 1 / 6 < t)
    (hj : ‖ξ ^ 7 ^ j - 1‖ = (7 : ℝ) ^ (-t)) :
    ∀ m : ℕ, ‖ξ ^ 7 ^ (j + m) - 1‖ = (7 : ℝ) ^ (-(t + m)) := by
  intro m
  induction m with
  | zero => simpa using hj
  | succ m ih =>
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [show j + (m + 1) = (j + m) + 1 by omega, pow_succ (7 : ℕ) (j + m), pow_mul,
      pow7_val_gt (by linarith) ih (by linarith)]
    congr 1
    push_cast
    ring

/-! ## The principal branch at a nonunit place -/

/-- For a `7`-adic unit `h`, `‖(1 + ξ)ʰ - 1‖ = ‖ξ‖`: the linear term `h ξ` dominates. -/
theorem norm_br_sub_one_eq (h : ℤ_[7]) (hh : ‖h‖ = 1) {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) :
    ‖((br h hξ : O7) : C7) - 1‖ = ‖(ξ : C7)‖ := by
  rcases (norm_nonneg (ξ : C7)).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact le_antisymm ((norm_br_sub_one_le h hξ).trans h0.symm.le) (norm_nonneg _)
  obtain ⟨Q, hQ⟩ : X ^ 2 ∣ binomialSeries ℤ_[7] h - 1 - C h * X := by
    rw [X_pow_dvd_iff]
    intro m hm
    interval_cases m
    · simp [binomialSeries_constantCoeff]
    · simp [binomialSeries_coeff, coeff_one]
  have hC : PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ) (C h) = ιZ h := by
    rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]
  have h1 : br h hξ - 1 - ιZ h * ξ =
      ξ ^ 2 * PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ) Q := by
    have := congrArg (PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ)) hQ
    rw [map_sub, map_sub, map_one, map_mul, map_mul, map_pow, eval₂Hom_X hξ, hC] at this
    exact this
  have h2 : ((br h hξ : O7) : C7) - 1 - ((ιZ h : O7) : C7) * ξ =
      (ξ : C7) ^ 2 * ((PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ) Q : O7) : C7) := by
    have := congrArg (fun z : O7 => (z : C7)) h1
    simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, OneMemClass.coe_one,
      SubmonoidClass.coe_pow] at this
    exact this
  have hιh : ‖((ιZ h : O7) : C7)‖ = 1 := by
    show ‖ιC h‖ = 1
    rw [norm_ιC, hh]
  have h3 : ((br h hξ : O7) : C7) - 1 = ((ιZ h : O7) : C7) * ξ +
      (ξ : C7) ^ 2 * ((PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ) Q : O7) : C7) := by
    rw [← h2]
    ring
  have hn1 : ‖((ιZ h : O7) : C7) * ξ‖ = ‖(ξ : C7)‖ := by rw [norm_mul, hιh, one_mul]
  have hn2 : ‖(ξ : C7) ^ 2 *
      ((PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ) Q : O7) : C7)‖ < ‖(ξ : C7)‖ := by
    rw [norm_mul, norm_pow]
    calc ‖(ξ : C7)‖ ^ 2 *
          ‖((PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ) Q : O7) : C7)‖
        ≤ ‖(ξ : C7)‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left
            (mem_O7.mp (PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ) Q).2) (by positivity)
      _ = ‖(ξ : C7)‖ * ‖(ξ : C7)‖ := by ring
      _ < ‖(ξ : C7)‖ * 1 := mul_lt_mul_of_pos_left hξ hpos
      _ = ‖(ξ : C7)‖ := mul_one _
  rw [h3, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hn1]; exact hn2.ne'), hn1,
    max_eq_left hn2.le]

/-! ## Arithmetic -/

/-- `N = 7ˢ K` with `s ≥ 1` forces `7 ∣ N`. -/
theorem seven_dvd_of_eq {N s : ℕ} (hs : 1 ≤ s) {K : ℤ} (h : (N : ℝ) = 7 ^ s * (K : ℝ)) :
    7 ∣ N := by
  have h' : (N : ℤ) = 7 ^ s * K := by exact_mod_cast h
  have h7 : (7 : ℤ) ∣ N := by
    rw [h']
    exact Dvd.dvd.mul_right (dvd_pow_self 7 (by omega)) K
  exact_mod_cast h7

theorem not_int_of_lt {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : ∀ k : ℤ, x ≠ k := by
  intro k hk
  have a : (0 : ℝ) < k := by rw [← hk]; exact h0
  have b : (k : ℝ) < 1 := by rw [← hk]; exact h1
  have a' : 0 < k := by exact_mod_cast a
  have b' : k < 1 := by exact_mod_cast b
  omega

/-! ## The two ranges -/

/-- **Section 11.20, reduction to two coordinate ranges.** At a nonunit place with
`v(1 - y) = w ≤ 1/6`, the pair `(u, w)` lies in one of the two outer ranges, with the stated
combinations nonintegral. -/
theorem depth_cases {s M0 N : ℕ} (hs : 1 ≤ s) (hM0 : Nat.Coprime 7 M0) (hN : Nat.Coprime 7 N)
    {v X : C7} {u w : ℝ} (hvw : ‖v‖ = (7 : ℝ) ^ (-w)) (hXu : ‖1 + X‖ = (7 : ℝ) ^ (-u))
    (hw0 : 0 < w) (hX1 : ‖1 + X‖ < 1) (hbr : (-X) ^ N = (1 - v) ^ (7 ^ s * M0))
    (hrel : (N : ℝ) * w = (7 : ℝ) ^ s * M0 * u) (hw6 : w ≤ 1 / 6) :
    (0 < u - w ∧ u - w < 2 * s ∧ (∀ k : ℤ, u ≠ k) ∧ (∀ k : ℤ, u + w ≠ k) ∧ (∀ k : ℤ, w ≠ k)) ∨
      (2 * s < u - w ∧ (∀ k : ℤ, u - 2 * w ≠ k) ∧ (∀ k : ℤ, u - w ≠ k) ∧ (∀ k : ℤ, u ≠ k) ∧
        (∀ k : ℤ, u + w ≠ k) ∧ (∀ k : ℤ, w ≠ k)) := by
  have hN7 : ¬ 7 ∣ N := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mp hN
  -- the unit `h₀ = M₀/N`
  have hNn : ‖(N : ℤ_[7])‖ = 1 := by
    rw [← norm_ιC, map_natCast]
    exact C7.norm_natCast_eq_one hN
  have hMn : ‖(M0 : ℤ_[7])‖ = 1 := by
    rw [← norm_ιC, map_natCast]
    exact C7.norm_natCast_eq_one hM0
  obtain ⟨uN, huN⟩ : IsUnit (N : ℤ_[7]) := PadicInt.isUnit_iff.mpr hNn
  obtain ⟨h0, hNh0⟩ : ∃ h0 : ℤ_[7], (N : ℤ_[7]) * h0 = M0 :=
    ⟨↑uN⁻¹ * (M0 : ℤ_[7]), by rw [← huN, Units.mul_inv_cancel_left]⟩
  have hh0 : ‖h0‖ = 1 := by
    have := congrArg norm hNh0
    rwa [norm_mul, hNn, hMn, one_mul] at this
  -- the branch `ξ = (1 - v)^{h₀}`
  have hv1 : ‖v‖ < 1 := by
    rw [hvw]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨ξin, hξin⟩ : ∃ ξin : O7, (ξin : C7) = -v :=
    ⟨⟨-v, mem_O7.mpr (by rw [norm_neg]; exact hv1.le)⟩, rfl⟩
  have hξ : ‖(ξin : C7)‖ < 1 := by rw [hξin, norm_neg]; exact hv1
  set ξ : C7 := ((br h0 hξ : O7) : C7) with hξdef
  have hξ1 : ‖ξ - 1‖ = ‖v‖ := by rw [hξdef, norm_br_sub_one_eq h0 hh0 hξ, hξin, norm_neg]
  have hξN : ξ ^ N = (1 - v) ^ M0 := by
    have := congrArg (fun z : O7 => (z : C7)) (br_pow h0 hξ hNh0)
    simp only [SubmonoidClass.coe_pow, AddMemClass.coe_add, OneMemClass.coe_one] at this
    rw [hξin, ← sub_eq_add_neg] at this
    exact this
  have hξ1' : ‖ξ - 1‖ < 1 := by rw [hξ1]; exact hv1
  -- `-X = ξ^{7ˢ}`
  have hXξ : -X = ξ ^ 7 ^ s := by
    refine eq_of_pow_eq_pow (C7.norm_natCast_eq_one hN) ?_
      ((norm_pow_sub_one_le hξ1' _).trans_lt hξ1') ?_
    · rw [show -X - 1 = -(1 + X) by ring, norm_neg]
      exact hX1
    · calc (-X) ^ N = (1 - v) ^ (7 ^ s * M0) := hbr
        _ = ((1 - v) ^ M0) ^ 7 ^ s := by rw [← pow_mul, mul_comm]
        _ = (ξ ^ N) ^ 7 ^ s := by rw [hξN]
        _ = (ξ ^ 7 ^ s) ^ N := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hu_norm : ‖ξ ^ 7 ^ s - 1‖ = (7 : ℝ) ^ (-u) := by
    rw [← hXu, show (1 : C7) + X = -(ξ ^ 7 ^ s - 1) by rw [← hXξ]; ring, norm_neg]
  have hξw : ‖ξ - 1‖ = (7 : ℝ) ^ (-w) := hξ1.trans hvw
  -- `u > w`
  have huw : w < u := by
    have hpos : 0 < ‖ξ - 1‖ := by rw [hξw]; positivity
    have h1 : ‖ξ ^ 7 - 1‖ < ‖ξ - 1‖ := norm_pow_seven_sub_one_lt hξ1' hpos
    have h2 : ‖ξ ^ 7 ^ s - 1‖ ≤ ‖ξ ^ 7 - 1‖ := by
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      rw [pow_succ (7 : ℕ) s', mul_comm (7 ^ s') 7, pow_mul]
      exact norm_pow_sub_one_le (h1.trans hξ1') _
    have h3 : (7 : ℝ) ^ (-u) < 7 ^ (-w) := by
      rw [← hu_norm, ← hξw]
      exact h2.trans_lt h1
    have := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 7)).mp h3
    linarith
  have hwnz : ∀ k : ℤ, w ≠ k := not_int_of_lt hw0 (by linarith)
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  by_cases hall : ∀ i < s, (7 : ℝ) ^ i * w < 1 / 6
  · -- all `s` steps multiply by seven: `u = 7ˢ w`, so `N = 7^{2s} M₀`
    exfalso
    have h1 := iter_mul hw0 hξw s hall
    have hu : u = 7 ^ s * w := by
      have := rpow7_inj (hu_norm.symm.trans h1)
      linarith
    apply hN7
    refine seven_dvd_of_eq hs (K := 7 ^ s * M0) ?_
    push_cast
    have hz : ((N : ℝ) - 7 ^ s * (7 ^ s * M0)) * w = 0 := by
      rw [hu] at hrel
      linear_combination hrel
    rcases mul_eq_zero.mp hz with h | h
    · linarith
    · exact absurd h hw0.ne'
  push_neg at hall
  obtain ⟨i, his, hi⟩ := hall
  classical
  have hex : ∃ k : ℕ, (1 / 6 : ℝ) ≤ 7 ^ k * w := ⟨i, hi⟩
  set j := Nat.find hex
  have hj : (1 / 6 : ℝ) ≤ 7 ^ j * w := Nat.find_spec hex
  have hjmin : ∀ k < j, (7 : ℝ) ^ k * w < 1 / 6 := fun k hk => by
    have := Nat.find_min hex hk
    push_neg at this
    exact this
  have hjs : j < s := lt_of_le_of_lt (Nat.find_min' hex hi) his
  rcases hj.eq_or_lt with htie | hgt
  · -- a tie: `w = 1/(6 · 7ʲ)`, and `u + c w` has `7^{s+j}` in its denominator
    have hw' : (7 : ℝ) ^ j * w = 1 / 6 := htie.symm
    have key : ∀ c k : ℤ, u + c * w ≠ k := by
      intro c k hk
      apply hN7
      refine seven_dvd_of_eq hs (K := 6 * 7 ^ j * M0 * k - M0 * c) ?_
      push_cast
      linear_combination (-6 * (N : ℝ)) * hw' + 6 * (7 : ℝ) ^ j * hrel +
        6 * (7 : ℝ) ^ j * 7 ^ s * (M0 : ℝ) * hk + (-6 * (7 : ℝ) ^ s * (M0 : ℝ) * (c : ℝ)) * hw'
    have hu_nz : ∀ k : ℤ, u ≠ k := fun k hk => key 0 k (by simp [hk])
    have hupw : ∀ k : ℤ, u + w ≠ k := fun k hk => key 1 k (by simpa using hk)
    have humw : ∀ k : ℤ, u - w ≠ k := fun k hk => key (-1) k (by push_cast; linarith)
    have hum2w : ∀ k : ℤ, u - 2 * w ≠ k := fun k hk => key (-2) k (by push_cast; linarith)
    have hα : u - w ≠ 2 * s := by
      intro h
      exact humw (2 * s) (by push_cast; linarith)
    rcases lt_or_gt_of_ne hα with hlt | hgt'
    · exact Or.inl ⟨by linarith, hlt, hu_nz, hupw, hwnz⟩
    · exact Or.inr ⟨hgt', hum2w, humw, hu_nz, hupw, hwnz⟩
  · -- no tie: the switch happens at `j ≥ 1`, and `u = 7ʲ w + (s - j)`
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · exfalso
        rw [h0, pow_zero, one_mul] at hgt
        linarith
      · exact h0
    have hxlt : (7 : ℝ) ^ j * w < 7 / 6 := by
      have h1 := hjmin (j - 1) (by omega)
      have e : (7 : ℝ) ^ j = 7 * 7 ^ (j - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [e]
      linarith
    have h_j := iter_mul hw0 hξw j hjmin
    have h_s := iter_add hgt h_j (s - j)
    rw [show j + (s - j) = s by omega] at h_s
    have hu : u = 7 ^ j * w + ((s - j : ℕ) : ℝ) := by
      have := rpow7_inj (hu_norm.symm.trans h_s)
      linarith
    have hsj : ((s - j : ℕ) : ℝ) = (s : ℝ) - j := by rw [Nat.cast_sub hjs.le]
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    refine Or.inl ⟨by linarith, by linarith, ?_, ?_, hwnz⟩
    · -- `u` integral would force `7ʲ w = 1`
      intro k hk
      have hx : (7 : ℝ) ^ j * w = ((k - (s - j : ℕ) : ℤ) : ℝ) := by
        push_cast
        linarith
      have h1 : (0 : ℝ) < ((k - (s - j : ℕ) : ℤ) : ℝ) := by rw [← hx]; linarith
      have h2 : ((k - (s - j : ℕ) : ℤ) : ℝ) < 2 := by rw [← hx]; linarith
      have hm1 : k - ((s - j : ℕ) : ℤ) = 1 := by
        have a : 0 < k - ((s - j : ℕ) : ℤ) := by exact_mod_cast h1
        have b : k - ((s - j : ℕ) : ℤ) < 2 := by exact_mod_cast h2
        omega
      have hx1 : (7 : ℝ) ^ j * w = 1 := by
        rw [hx, hm1]
        norm_num
      apply hN7
      refine seven_dvd_of_eq hs (K := 7 ^ j * M0 * k) ?_
      push_cast
      linear_combination (-(N : ℝ)) * hx1 + (7 : ℝ) ^ j * hrel +
        (7 : ℝ) ^ j * 7 ^ s * (M0 : ℝ) * hk
    · -- `u + w` integral would force `(7ʲ + 1) w = 1`
      intro k hk
      have hy : ((7 : ℝ) ^ j + 1) * w = ((k - (s - j : ℕ) : ℤ) : ℝ) := by
        push_cast
        linarith
      have h1 : (0 : ℝ) < ((k - (s - j : ℕ) : ℤ) : ℝ) := by
        rw [← hy]
        exact mul_pos (by positivity) hw0
      have h2 : ((k - (s - j : ℕ) : ℤ) : ℝ) < 2 := by rw [← hy]; linarith
      have hm1 : k - ((s - j : ℕ) : ℤ) = 1 := by
        have a : 0 < k - ((s - j : ℕ) : ℤ) := by exact_mod_cast h1
        have b : k - ((s - j : ℕ) : ℤ) < 2 := by exact_mod_cast h2
        omega
      have hy1 : ((7 : ℝ) ^ j + 1) * w = 1 := by
        rw [hy, hm1]
        norm_num
      apply hN7
      refine seven_dvd_of_eq hs (K := M0 * ((7 ^ j + 1) * k - 1)) ?_
      push_cast
      linear_combination (-(N : ℝ)) * hy1 + ((7 : ℝ) ^ j + 1) * hrel +
        ((7 : ℝ) ^ j + 1) * 7 ^ s * (M0 : ℝ) * hk + (-(7 : ℝ) ^ s * (M0 : ℝ)) * hy1

end NahmDR.Depth11
