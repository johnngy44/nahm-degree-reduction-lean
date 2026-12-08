import NahmDR.End24b

/-!
# The five flat pairs: the extra Nahm order

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.20:
"the exact logarithmic identity is `log(1 − σ/y) − z_m log(1 − σ/x) = tε log x`. At `G₁`, the
linear coefficient of `σ` is a unit … Since the completion is `ℚ₇`, it follows that
`v(σ) ≥ k + ν + 1`."

Here the statement is multiplicative, in the setting `End24.Deep` of the endpoint files (the
matrix `a = t(z² + ε)`, `b = 1 + tz`, `d = t`, a solution `(x, y)` of the Nahm equations with unit
letters, `0 ≠ σ = x + y − 1`, `‖σ‖ < ‖t‖`), at a point where `w = x/(1 − x) − z` is a **unit**
(a flat place, not the deep endpoint):

* `norm_G_flat`: `‖G − 1‖ = ‖σ‖ ‖w‖` for `G = (1 − σ/y)^{mN₂} (1 − σ/x)^{−mN₁}` whenever
  `‖σ‖ < ‖w‖` (the proof of `End24.norm_G`);
* `second_pow` (`End24b`): `G^{7^k} = x^E`, `E = αδ − (β − m)² = m² t² ε`;
* `norm_pow_lin_eq`: `‖(1 + u)^{N 7^j} − 1‖ = 7^{−j} ‖u‖` for `‖u‖ ≤ 1/7` and `N` prime to `7`;
* `padic_pow_six`, `norm_pow_six_of_padic`: Fermat, `‖ξ⁶ − 1‖ ≤ 1/7` for a unit `ξ` of `ℚ₇`;
* `log_step`: if `‖x⁶ − 1‖ ≤ 1/7` (the completion is `ℚ₇`), then `‖σ‖ ≤ ‖t‖ ‖ε‖ / 7`. Indeed
  `‖t‖ ‖σ‖ = ‖x^E − 1‖ = ‖(x⁶)^E − 1‖ = ‖E‖ ‖x⁶ − 1‖ ≤ ‖t‖² ‖ε‖ / 7`.

The first lemma is generated from `End24b.lean` by `tools/fp24/genlog.py`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.FlatExtra NahmDR.ProdExtra NahmDR.Gauss7

open NahmDR.Cubic22 (i_add i_neg i_sub i_mul i_pow i_one n2 n3)

namespace NahmDR.End24

variable {tq zq εq : ℚ} {m : ℕ} {α β δ : ℤ} {x y : C7}

/-- The linear term of the second identity, `‖G - 1‖ = ‖σ‖ ‖w‖`, whenever `‖σ‖ < ‖w‖` (the
proof of `norm_G`, which is the case `7⁻¹ < ‖w‖² `, `‖w‖ < 1`). -/
theorem norm_G_flat (D : Deep tq zq εq m α β δ x y) {N1 N2 : ℤ} (uN2 : ‖(N2 : C7)‖ = 1)
    (hN : (N1 : C7) = (N2 : C7) * (zq : C7))
    (hw : ‖x + y - 1‖ < ‖x / (1 - x) - (zq : C7)‖) :
    ‖((1 - (x + y - 1) / y) ^ m) ^ N2 * ((1 - (x + y - 1) / x) ^ m) ^ (-N1) - 1‖ =
      ‖x + y - 1‖ * ‖x / (1 - x) - (zq : C7)‖ := by
  have hx0 : x ≠ 0 := Val7.ne_zero_of_unit D.ux
  have hy0 : y ≠ 0 := Val7.ne_zero_of_unit D.uy
  have h1x : 1 - x ≠ 0 := Val7.ne_zero_of_unit D.u1x
  have um : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one D.hm
  obtain ⟨z, hz⟩ : ∃ z : C7, z = (zq : C7) := ⟨_, rfl⟩
  have uz : ‖z‖ = 1 := by
    rw [hz]
    exact D.uz
  obtain ⟨σ, hσ⟩ : ∃ σ : C7, σ = x + y - 1 := ⟨_, rfl⟩
  obtain ⟨w, hw'⟩ : ∃ w : C7, w = x / (1 - x) - z := ⟨_, rfl⟩
  rw [← hz] at hN hw ⊢
  rw [← hw'] at hw ⊢
  rw [← hσ] at hw ⊢
  have hσ0 : σ ≠ 0 := by
    rw [hσ]
    exact D.hσ0
  have nσ7 : ‖σ‖ < 7⁻¹ := by
    rw [hσ]
    exact lt_of_lt_of_le D.hσ (Val7.rat_small D.ht)
  have nσ1 : ‖σ‖ < 1 := lt_trans nσ7 (by norm_num)
  have hX : (w + z) * (1 - x) = x := by
    rw [hw']
    have h := div_mul_cancel₀ x h1x
    linear_combination h
  -- the inverses
  obtain ⟨xi, hxi'⟩ : ∃ xi : C7, xi = x⁻¹ := ⟨_, rfl⟩
  obtain ⟨yi, hyi'⟩ : ∃ yi : C7, yi = y⁻¹ := ⟨_, rfl⟩
  have hxi : x * xi = 1 := by
    rw [hxi']
    exact mul_inv_cancel₀ hx0
  have hyi : y * yi = 1 := by
    rw [hyi']
    exact mul_inv_cancel₀ hy0
  have uxi : ‖xi‖ = 1 := by rw [hxi', norm_inv, D.ux, inv_one]
  have uyi : ‖yi‖ = 1 := by rw [hyi', norm_inv, D.uy, inv_one]
  have e2 : 1 - σ / y = 1 + -(σ * yi) := by
    rw [hyi']
    ring
  have e1 : 1 - σ / x = 1 + -(σ * xi) := by
    rw [hxi']
    ring
  have na : ‖-(σ * yi)‖ < 1 := by
    rw [norm_neg, norm_mul, uyi, mul_one]
    exact nσ1
  have nb : ‖-(σ * xi)‖ < 1 := by
    rw [norm_neg, norm_mul, uxi, mul_one]
    exact nσ1
  -- the two powers
  obtain ⟨Sa, hSa, eA⟩ := binom_zpow na ((m : ℤ) * N2)
  obtain ⟨Sb, hSb, eB⟩ := binom_zpow nb ((m : ℤ) * (-N1))
  rw [Int.cast_mul, Int.cast_natCast] at eA
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_neg] at eB
  have hA : ((1 - σ / y) ^ m) ^ N2 = (1 + -(σ * yi)) ^ ((m : ℤ) * N2) := by
    rw [e2, ← zpow_natCast, ← zpow_mul]
  have hB : ((1 - σ / x) ^ m) ^ (-N1) = (1 + -(σ * xi)) ^ ((m : ℤ) * (-N1)) := by
    rw [e1, ← zpow_natCast, ← zpow_mul]
  rw [hA, hB]
  obtain ⟨A, hAdef⟩ : ∃ A : C7, A = (1 + -(σ * yi)) ^ ((m : ℤ) * N2) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : C7, B = (1 + -(σ * xi)) ^ ((m : ℤ) * (-N1)) := ⟨_, rfl⟩
  rw [← hAdef] at eA
  rw [← hBdef] at eB
  rw [← hAdef, ← hBdef]
  -- the remainder
  have im : ‖(m : C7)‖ ≤ 1 := um.le
  have iN1 : ‖(N1 : C7)‖ ≤ 1 := norm_int_le N1
  have iN2 : ‖(N2 : C7)‖ ≤ 1 := norm_int_le N2
  have ixi : ‖xi‖ ≤ 1 := uxi.le
  have iyi : ‖yi‖ ≤ 1 := uyi.le
  have iz : ‖z‖ ≤ 1 := uz.le
  have iσ : ‖σ‖ ≤ 1 := nσ1.le
  have t0 : ‖(m : C7) * (N2 : C7) * xi * yi * z‖ ≤ 1 :=
    i_mul (i_mul (i_mul (i_mul im iN2) ixi) iyi) iz
  have t1 : ‖yi ^ 2 * Sa‖ ≤ 1 := i_mul (i_pow iyi 2) hSa
  have t2 : ‖xi ^ 2 * Sb‖ ≤ 1 := i_mul (i_pow ixi 2) hSb
  have t3 : ‖(m : C7) ^ 2 * (N1 : C7) * (N2 : C7) * xi * yi‖ ≤ 1 :=
    i_mul (i_mul (i_mul (i_mul (i_pow im 2) iN1) iN2) ixi) iyi
  have t4 : ‖(m : C7) * (N1 : C7) * xi * σ * yi ^ 2 * Sa‖ ≤ 1 :=
    i_mul (i_mul (i_mul (i_mul (i_mul im iN1) ixi) iσ) (i_pow iyi 2)) hSa
  have t5 : ‖(m : C7) * (N2 : C7) * yi * σ * xi ^ 2 * Sb‖ ≤ 1 :=
    i_mul (i_mul (i_mul (i_mul (i_mul im iN2) iyi) iσ) (i_pow ixi 2)) hSb
  have t6 : ‖σ ^ 2 * yi ^ 2 * xi ^ 2 * Sa * Sb‖ ≤ 1 :=
    i_mul (i_mul (i_mul (i_mul (i_pow iσ 2) (i_pow iyi 2)) (i_pow ixi 2)) hSa) hSb
  have iR : ‖(m : C7) * (N2 : C7) * xi * yi * z +
      (yi ^ 2 * Sa + xi ^ 2 * Sb - (m : C7) ^ 2 * (N1 : C7) * (N2 : C7) * xi * yi +
        (m : C7) * (N1 : C7) * xi * σ * yi ^ 2 * Sa -
        (m : C7) * (N2 : C7) * yi * σ * xi ^ 2 * Sb +
        σ ^ 2 * yi ^ 2 * xi ^ 2 * Sa * Sb)‖ ≤ 1 :=
    i_add t0 (i_add (i_sub (i_add (i_sub (i_add t1 t2) t3) t4) t5) t6)
  obtain ⟨R, hR⟩ : ∃ R : C7, R = (m : C7) * (N2 : C7) * xi * yi * z +
      (yi ^ 2 * Sa + xi ^ 2 * Sb - (m : C7) ^ 2 * (N1 : C7) * (N2 : C7) * xi * yi +
        (m : C7) * (N1 : C7) * xi * σ * yi ^ 2 * Sa -
        (m : C7) * (N2 : C7) * yi * σ * xi ^ 2 * Sb +
        σ ^ 2 * yi ^ 2 * xi ^ 2 * Sa * Sb) := ⟨_, rfl⟩
  rw [← hR] at iR
  have key : A * B - 1 =
      -((m : C7) * (N2 : C7) * xi * yi * (1 - x) * w * σ) + σ ^ 2 * R := by
    rw [hR]
    linear_combination B * eA +
      (1 + (m : C7) * (N2 : C7) * -(σ * yi) + (-(σ * yi)) ^ 2 * Sa) * eB +
      ((m : C7) * σ * xi) * hN + ((m : C7) * (N2 : C7) * xi * yi * σ) * hX +
      ((N2 : C7) * (m : C7) * σ * yi) * hxi + (-((N2 : C7) * (m : C7) * σ * z * xi)) * hyi +
      (-((N2 : C7) * (m : C7) * σ * z * xi * yi)) * hσ
  -- the sizes
  have hσw : ‖σ‖ < ‖w‖ := hw
  have hσpos : 0 < ‖σ‖ := norm_pos_iff.mpr hσ0
  have nM : ‖-((m : C7) * (N2 : C7) * xi * yi * (1 - x) * w * σ)‖ = ‖σ‖ * ‖w‖ := by
    rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, um, uN2, uxi, uyi,
      D.u1x]
    ring
  have nC : ‖σ ^ 2 * R‖ < ‖σ‖ * ‖w‖ := by
    rw [norm_mul, norm_pow]
    have h1 := mul_le_mul_of_nonneg_left iR (pow_nonneg (norm_nonneg σ) 2)
    rw [mul_one] at h1
    have h3 := mul_lt_mul_of_pos_left hσw hσpos
    have e3 : ‖σ‖ ^ 2 = ‖σ‖ * ‖σ‖ := by ring
    rw [e3] at h1 ⊢
    exact lt_of_le_of_lt h1 h3
  have hlt : ‖σ ^ 2 * R‖ < ‖-((m : C7) * (N2 : C7) * xi * yi * (1 - x) * w * σ)‖ := by
    rw [nM]
    exact nC
  rw [key, nadd_of_lt hlt, nM]

/-! ## Powers of principal units -/

/-- `‖(1 + u)^{N 7^j} − 1‖ = 7^{−j} ‖u‖` for `‖u‖ ≤ 1/7` and `N` prime to `7`. -/
theorem norm_pow_lin_eq {u : C7} (hu : ‖u‖ ≤ 7⁻¹) (j : ℕ) {N : ℤ} (hN : ‖(N : C7)‖ = 1) :
    ‖((1 + u) ^ 7 ^ j) ^ N - 1‖ = (7⁻¹ : ℝ) ^ j * ‖u‖ := by
  have h := Val7.pow_lin hu j N
  have nL : ‖(7 : C7) ^ j * (N : C7) * u‖ = (7⁻¹ : ℝ) ^ j * ‖u‖ := by
    rw [norm_mul, norm_mul, Val7.norm_seven_pow, hN, mul_one]
  by_cases h0 : u = 0
  · rw [h0]
    simp
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr h0
  have hlt : ‖((1 + u) ^ 7 ^ j) ^ N - 1 - (7 : C7) ^ j * (N : C7) * u‖ <
      ‖(7 : C7) ^ j * (N : C7) * u‖ := by
    rw [nL]
    refine lt_of_le_of_lt h ?_
    have h7 : (0 : ℝ) < (7⁻¹ : ℝ) ^ j := by positivity
    have hu1 : ‖u‖ < 1 := lt_of_le_of_lt hu (by norm_num)
    have hsq : ‖u‖ ^ 2 < ‖u‖ := by
      have h2 := mul_lt_mul_of_pos_left hu1 hpos
      rw [mul_one] at h2
      rw [sq]
      exact h2
    exact mul_lt_mul_of_pos_left hsq h7
  have e : ((1 + u) ^ 7 ^ j) ^ N - 1 = (7 : C7) ^ j * (N : C7) * u +
      (((1 + u) ^ 7 ^ j) ^ N - 1 - (7 : C7) ^ j * (N : C7) * u) := by ring
  rw [e, nadd_of_lt hlt, nL]

/-! ## Fermat in `ℚ₇` -/

/-- `‖ξ⁶ − 1‖ ≤ 1/7` for a unit `ξ` of `ℚ₇`. -/
theorem padic_pow_six {ξ : ℚ_[7]} (hξ : ‖ξ‖ = 1) : ‖ξ ^ 6 - 1‖ ≤ 7⁻¹ := by
  obtain ⟨z, hz⟩ : ∃ z : ℤ_[7], (z : ℚ_[7]) = ξ := ⟨⟨ξ, hξ.le⟩, rfl⟩
  have hzu : ‖z‖ = 1 := by
    rw [PadicInt.norm_def, hz]
    exact hξ
  have hne : PadicInt.toZMod z ≠ 0 := by
    intro h0
    have hm : z ∈ IsLocalRing.maximalIdeal ℤ_[7] := by
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
      exact h0
    have hlt : ‖z‖ < 1 := PadicInt.mem_nonunits.mp ((IsLocalRing.mem_maximalIdeal _).mp hm)
    rw [hzu] at hlt
    exact lt_irrefl _ hlt
  have hmem : z ^ 6 - 1 ∈ IsLocalRing.maximalIdeal ℤ_[7] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, map_one]
    have key : ∀ w : ZMod 7, w ≠ 0 → w ^ 6 - 1 = 0 := by decide
    exact key _ hne
  have hlt : ‖z ^ 6 - 1‖ < 1 :=
    PadicInt.mem_nonunits.mp ((IsLocalRing.mem_maximalIdeal _).mp hmem)
  obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp hlt
  have e : ξ ^ 6 - 1 = ((z ^ 6 - 1 : ℤ_[7]) : ℚ_[7]) := by
    rw [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_one, hz]
  have h1 := PadicInt.norm_le_one c
  have e7 : ((7 : ℕ) : ℝ)⁻¹ = 7⁻¹ := by norm_num
  rw [e, ← PadicInt.norm_def, hc, norm_mul, PadicInt.norm_p, e7]
  calc (7⁻¹ : ℝ) * ‖c‖ ≤ 7⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = 7⁻¹ := mul_one _

/-- Fermat at a point of `ℚ̄₇` that lies in `ℚ₇`. -/
theorem norm_pow_six_of_padic {a : PadicAlgCl 7}
    (ha : a ∈ (algebraMap ℚ_[7] (PadicAlgCl 7)).range) (hu : ‖ιA a‖ = 1) :
    ‖ιA a ^ 6 - 1‖ ≤ 7⁻¹ := by
  obtain ⟨ξ, rfl⟩ := ha
  have hξ : ‖ξ‖ = 1 := by
    rw [norm_ιA, PadicAlgCl.norm_extends] at hu
    exact hu
  have e : ιA (algebraMap ℚ_[7] (PadicAlgCl 7) ξ) ^ 6 - 1 =
      ιA (algebraMap ℚ_[7] (PadicAlgCl 7) (ξ ^ 6 - 1)) := by
    rw [RingHom.map_sub (algebraMap ℚ_[7] (PadicAlgCl 7)),
      RingHom.map_pow (algebraMap ℚ_[7] (PadicAlgCl 7)),
      RingHom.map_one (algebraMap ℚ_[7] (PadicAlgCl 7)), RingHom.map_sub ιA, RingHom.map_pow ιA,
      RingHom.map_one ιA]
  rw [e, norm_ιA, PadicAlgCl.norm_extends]
  exact padic_pow_six hξ

/-! ## The extra order -/

/-- **The extra Nahm order at a flat place** (Section 24.20): if `w = x/(1 − x) − z` is a unit
and `‖x⁶ − 1‖ ≤ 1/7`, then `‖σ‖ ≤ ‖t‖ ‖ε‖ / 7`. -/
theorem log_step (D : Deep tq zq εq m α β δ x y) (hw : ‖x / (1 - x) - (zq : C7)‖ = 1)
    (hx6 : ‖x ^ 6 - 1‖ ≤ 7⁻¹) :
    ‖x + y - 1‖ ≤ 7⁻¹ * (‖(tq : C7)‖ * ‖(εq : C7)‖) := by
  obtain ⟨k, N1, N2, hk, uN1, uN2, hδ, hβ, hN, nt⟩ := ints D
  have um : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one D.hm
  have htpos : 0 < ‖(tq : C7)‖ := norm_pos_iff.mpr (Val7.rat_ne_zero D.ht0)
  have hσ1 : ‖x + y - 1‖ < 1 := lt_trans D.hσ D.ht
  have hσpos : 0 < ‖x + y - 1‖ := norm_pos_iff.mpr D.hσ0
  obtain ⟨E, hE⟩ : ∃ E : ℤ, E = α * δ - (β - (m : ℤ)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : C7, G = ((1 - (x + y - 1) / y) ^ m) ^ N2 *
      ((1 - (x + y - 1) / x) ^ m) ^ (-N1) := ⟨_, rfl⟩
  have nG : ‖G - 1‖ = ‖x + y - 1‖ := by
    rw [hG, norm_G_flat D uN2 hN (by rw [hw]; exact hσ1), hw, mul_one]
  have hpow : G ^ 7 ^ k = x ^ E := by
    rw [hG, hE]
    exact second_pow D hδ hβ
  have hG7 : ‖G - 1‖ ≤ 7⁻¹ := by
    rw [nG]
    exact D.hσ.le.trans (Val7.rat_small D.ht)
  -- `‖x^E − 1‖ = ‖t‖ ‖σ‖`
  have n1 : ‖x ^ E - 1‖ = ‖(tq : C7)‖ * ‖x + y - 1‖ := by
    have h := norm_pow_lin_eq hG7 k (N := 1) (by rw [Int.cast_one, norm_one])
    have e1 : (1 : C7) + (G - 1) = G := by ring
    rw [e1, zpow_one, hpow, nG, ← nt] at h
    exact h
  have hE0 : E ≠ 0 := by
    intro h0
    rw [h0, zpow_zero, sub_self, norm_zero] at n1
    exact absurd n1.symm (mul_pos htpos hσpos).ne'
  -- the sixth power
  have hv1 : ‖x ^ E - 1‖ < 1 := by
    rw [n1]
    calc ‖(tq : C7)‖ * ‖x + y - 1‖ < 1 * 1 :=
          mul_lt_mul'' D.ht hσ1 (norm_nonneg _) (norm_nonneg _)
      _ = 1 := mul_one 1
  have u6 : ‖(((6 : ℕ) : ℤ) : C7)‖ = 1 := by
    rw [Int.cast_natCast]
    exact C7.norm_natCast_eq_one (N := 6) (by decide)
  have n2 : ‖(x ^ 6) ^ E - 1‖ = ‖x ^ E - 1‖ := by
    have h := Val7.zpow_unit hv1 u6
    have e1 : (1 : C7) + (x ^ E - 1) = x ^ E := by ring
    have e6 : (x ^ E) ^ ((6 : ℕ) : ℤ) = (x ^ 6) ^ E := by
      rw [← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    rw [e1, e6] at h
    exact h
  -- the exponent `E = E′ 7^K`
  obtain ⟨K, E', hEf, uE'⟩ := Val7.int_factor hE0
  have nE : ‖(E : C7)‖ = (7⁻¹ : ℝ) ^ K := by
    rw [hEf, Val7.cast_factor, norm_mul, uE', one_mul, Val7.norm_seven_pow]
  have n3 : ‖(x ^ 6) ^ E - 1‖ = ‖(E : C7)‖ * ‖x ^ 6 - 1‖ := by
    have h := norm_pow_lin_eq hx6 K uE'
    have e1 : (1 : C7) + (x ^ 6 - 1) = x ^ 6 := by ring
    have e2 : (x ^ 6) ^ E = ((x ^ 6) ^ 7 ^ K) ^ E' := by
      rw [hEf, mul_comm, zpow_mul, zpow_natCast]
    rw [e1, ← e2, ← nE] at h
    exact h
  have nEε : ‖(E : C7)‖ = ‖(tq : C7)‖ ^ 2 * ‖(εq : C7)‖ := by
    rw [hE, cast_E D, norm_mul, norm_mul, norm_pow, norm_pow, um, one_pow, one_mul]
  -- combine
  have hfin : ‖(tq : C7)‖ * ‖x + y - 1‖ ≤ ‖(tq : C7)‖ ^ 2 * ‖(εq : C7)‖ * 7⁻¹ := by
    rw [← n1, ← n2, n3, nEε]
    exact mul_le_mul_of_nonneg_left hx6
      (mul_nonneg (pow_nonneg (norm_nonneg _) 2) (norm_nonneg _))
  have e : ‖(tq : C7)‖ ^ 2 * ‖(εq : C7)‖ * 7⁻¹ =
      ‖(tq : C7)‖ * (7⁻¹ * (‖(tq : C7)‖ * ‖(εq : C7)‖)) := by ring
  rw [e] at hfin
  exact le_of_mul_le_mul_left hfin htpos

end NahmDR.End24
