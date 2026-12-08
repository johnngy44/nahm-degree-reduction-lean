import NahmDR.End24a

/-!
# The endpoint gap, part 2: the depths `1/(12·7^h)`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.8, without
logarithms. In the situation of `NahmDR.End24.Deep` put `w = x/(1 - x) - z`, `ρ = v(w)`,
`σ = x + y - 1`, and assume `0 < ρ < 1/2`.

* The unit `W = x^{N₁} y^{N₂}` has `v(W - 1) = 2ρ` and `v(W^{7^k} - 1) = v(σ)` (`End24a`).
* The second identity (`second_pow`, `norm_G`): for
  `G = (1 - σ/y)^{mN₂} (1 - σ/x)^{-mN₁}` one has `v(G - 1) = v(σ) + ρ` and
  `G^{7^k} = x^E` with `E = αδ - (β - m)² = m² t² ε`.
* Write `E = E' 7^K` with `E'` prime to `7`. Then `K = 2k + v(ε)`, the unit `u = x^{E'}` has
  `v(u - 1) = ρ` (`norm_xpow`), and `v(u^{7^K} - 1) = v(σ) + ρ + k`.
* The valuations of iterated seventh powers (`NahmDR.Val7.pow7_iter`) then leave only

  `ρ = 1/(12·7^h)`,  `v(σ) - k = v(ε) - h - 5/12 - ρ`

  (`depth`). The other depths give a value of `v(ε)` strictly between `0` and `1`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.FlatExtra NahmDR.ProdExtra NahmDR.Gauss7

open NahmDR.Cubic22 (i_add i_neg i_sub i_mul i_pow i_one n2 n3)

namespace NahmDR.End24

variable {tq zq εq : ℚ} {m : ℕ} {α β δ : ℤ} {x y : C7}

/-! ## Seventh powers -/

theorem lt_of_sq {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (h2 : 7⁻¹ < r ^ 2) : 7⁻¹ < r := by
  have h := mul_le_mul_of_nonneg_left h1.le h0
  rw [mul_one] at h
  rw [sq] at h2
  exact lt_of_lt_of_le h2 h

/-- The valuation of `u^{7^K} - 1` from the crossing index `j`, if it is at least `1/6`. -/
theorem iter_eq {u : C7} (h0 : u - 1 ≠ 0) (h1 : ‖u - 1‖ < 1) (j K : ℕ)
    (hlow : ∀ i : ℕ, i < j → (7 : ℝ) ^ i * Val7.val (u - 1) < 1 / 6)
    (hhigh : 1 / 6 < (7 : ℝ) ^ j * Val7.val (u - 1))
    (hV : 1 / 6 ≤ Val7.val (u ^ 7 ^ K - 1)) :
    j ≤ K ∧ Val7.val (u ^ 7 ^ K - 1) =
      (7 : ℝ) ^ j * Val7.val (u - 1) + ((K : ℝ) - (j : ℝ)) := by
  by_cases hjK : j ≤ K
  · refine ⟨hjK, ?_⟩
    obtain ⟨-, hv⟩ := Val7.pow7_iter h0 h1 j hlow hhigh (K - j)
    have e : j + (K - j) = K := by omega
    rw [e] at hv
    rw [hv, Nat.cast_sub hjK]
  · exfalso
    have hK : K < j := by omega
    obtain ⟨-, hv⟩ := Val7.pow7_below h0 h1 j hlow (K := K) hK.le
    rw [hv] at hV
    have h2 := hlow K hK
    linarith

/-- At the tie `v(u - 1) = 1/6`: `v(u^{7^K} - 1) ≥ 1/6 + K` for `K ≥ 1`. -/
theorem tie_bound {u : C7} (h0 : u - 1 ≠ 0) (h1 : ‖u - 1‖ < 1)
    (h : Val7.val (u - 1) = 1 / 6) {K : ℕ} (hK : 1 ≤ K) (hne : u ^ 7 ^ K - 1 ≠ 0) :
    1 / 6 + (K : ℝ) ≤ Val7.val (u ^ 7 ^ K - 1) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, K = n + 1 := ⟨K - 1, by omega⟩
  have hT := Val7.pow7_tie' h0 h1 h
  have e : u ^ 7 ^ K = (u ^ 7) ^ 7 ^ n := by
    rw [hn, pow_succ' (7 : ℕ) n, pow_mul]
  have hKR : (K : ℝ) = (n : ℝ) + 1 := by
    rw [hn, Nat.cast_add, Nat.cast_one]
  rw [e] at hne ⊢
  have hP0 : u ^ 7 - 1 ≠ 0 := by
    intro h0'
    have e1 : u ^ 7 = 1 := sub_eq_zero.mp h0'
    apply hne
    rw [e1, one_pow, sub_self]
  have hv := hT.val_ge hP0
  have hpos : 0 < Val7.val (u ^ 7 - 1) := by linarith
  have hP1 : ‖u ^ 7 - 1‖ < 1 := (Val7.val_pos hP0).mp hpos
  have hhigh : 1 / 6 < Val7.val (u ^ 7 - 1) := by linarith
  obtain ⟨-, -, hvn⟩ := Val7.pow7_iter_high hP0 hP1 hhigh n
  rw [hvn, hKR]
  linarith

/-! ## The second identity -/

/-- `G^{7^k} = x^E` with `E = αδ - (β - m)²`. -/
theorem second_pow (D : Deep tq zq εq m α β δ x y) {k : ℕ} {N1 N2 : ℤ}
    (hδ : δ = N2 * ((7 ^ k : ℕ) : ℤ)) (hβ : β - (m : ℤ) = N1 * ((7 ^ k : ℕ) : ℤ)) :
    (((1 - (x + y - 1) / y) ^ m) ^ N2 * ((1 - (x + y - 1) / x) ^ m) ^ (-N1)) ^ 7 ^ k =
      x ^ (α * δ - (β - (m : ℤ)) ^ 2) := by
  have hx0 : x ≠ 0 := Val7.ne_zero_of_unit D.ux
  have hy0 : y ≠ 0 := Val7.ne_zero_of_unit D.uy
  have eA : ((x ^ α * y ^ (β - (m : ℤ))) ^ N2) ^ 7 ^ k =
      x ^ (α * δ) * y ^ ((β - (m : ℤ)) * δ) := by
    rw [← zpow_natCast, ← zpow_mul, ← hδ, mul_zpow, ← zpow_mul, ← zpow_mul]
  have e : -N1 * ((7 ^ k : ℕ) : ℤ) = -(β - (m : ℤ)) := by
    rw [hβ]
    ring
  have eB : ((x ^ (β - (m : ℤ)) * y ^ δ) ^ (-N1)) ^ 7 ^ k =
      x ^ ((β - (m : ℤ)) * -(β - (m : ℤ))) * y ^ (δ * -(β - (m : ℤ))) := by
    rw [← zpow_natCast, ← zpow_mul, e, mul_zpow, ← zpow_mul, ← zpow_mul]
  have ex : x ^ (α * δ) * x ^ ((β - (m : ℤ)) * -(β - (m : ℤ))) =
      x ^ (α * δ - (β - (m : ℤ)) ^ 2) := by
    rw [← zpow_add₀ hx0]
    congr 1
    ring
  have ey : y ^ ((β - (m : ℤ)) * δ) * y ^ (δ * -(β - (m : ℤ))) = 1 := by
    rw [← zpow_add₀ hy0]
    have e0 : (β - (m : ℤ)) * δ + δ * -(β - (m : ℤ)) = 0 := by ring
    rw [e0, zpow_zero]
  rw [second_id D, first_id D, mul_pow, eA, eB, mul_mul_mul_comm, ex, ey, mul_one]

/-- The exponent of the second identity is `m² t² ε`. -/
theorem cast_E (D : Deep tq zq εq m α β δ x y) :
    ((α * δ - (β - (m : ℤ)) ^ 2 : ℤ) : C7) = (m : C7) ^ 2 * (tq : C7) ^ 2 * (εq : C7) := by
  rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast, ← D.hα, ← D.hβ,
    ← D.hδ]
  ring

/-- The linear term of the second identity: `‖G - 1‖ = ‖σ‖ ‖w‖`. -/
theorem norm_G (D : Deep tq zq εq m α β δ x y) {N1 N2 : ℤ} (uN2 : ‖(N2 : C7)‖ = 1)
    (hN : (N1 : C7) = (N2 : C7) * (zq : C7)) (hw : ‖x / (1 - x) - (zq : C7)‖ < 1)
    (hw2 : 7⁻¹ < ‖x / (1 - x) - (zq : C7)‖ ^ 2) :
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
  rw [← hz] at hN hw hw2 ⊢
  rw [← hw'] at hw hw2 ⊢
  rw [← hσ]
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
  have hw7 : 7⁻¹ < ‖w‖ := lt_of_sq (norm_nonneg w) hw hw2
  have hσw : ‖σ‖ < ‖w‖ := lt_trans nσ7 hw7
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

/-! ## The unit `x^{E'}` -/

/-- For `E'` prime to `7`: if `x^{E'}` is a principal unit, then `‖x^{E'} - 1‖ = ‖w‖`. -/
theorem norm_xpow (D : Deep tq zq εq m α β δ x y) {E' : ℤ} (uE : ‖(E' : C7)‖ = 1)
    (hpu : ‖x ^ E' - 1‖ < 1) (hw : ‖x / (1 - x) - (zq : C7)‖ < 1)
    (hw2 : 7⁻¹ < ‖x / (1 - x) - (zq : C7)‖ ^ 2) :
    ‖x ^ E' - 1‖ = ‖x / (1 - x) - (zq : C7)‖ := by
  have h1x : 1 - x ≠ 0 := Val7.ne_zero_of_unit D.u1x
  obtain ⟨z, hz⟩ : ∃ z : C7, z = (zq : C7) := ⟨_, rfl⟩
  have uz : ‖z‖ = 1 := by
    rw [hz]
    exact D.uz
  have uz1 : ‖1 + z‖ = 1 := by
    rw [hz]
    exact D.uz1
  have hz0 : z ≠ 0 := Val7.ne_zero_of_unit uz
  have hz10 : 1 + z ≠ 0 := Val7.ne_zero_of_unit uz1
  obtain ⟨c, hc⟩ : ∃ c : C7, c = (1 + z)⁻¹ := ⟨_, rfl⟩
  have hc1 : (1 + z) * c = 1 := by
    rw [hc]
    exact mul_inv_cancel₀ hz10
  have uc : ‖c‖ = 1 := by rw [hc, norm_inv, uz1, inv_one]
  obtain ⟨zi, hzi'⟩ : ∃ zi : C7, zi = z⁻¹ := ⟨_, rfl⟩
  have hzi : z * zi = 1 := by
    rw [hzi']
    exact mul_inv_cancel₀ hz0
  have uzi : ‖zi‖ = 1 := by rw [hzi', norm_inv, uz, inv_one]
  obtain ⟨w, hw'⟩ : ∃ w : C7, w = x / (1 - x) - z := ⟨_, rfl⟩
  rw [← hz] at hw hw2 ⊢
  rw [← hw'] at hw hw2 ⊢
  have hX : (w + z) * (1 - x) = x := by
    rw [hw']
    have h := div_mul_cancel₀ x h1x
    linear_combination h
  obtain ⟨g, hg⟩ : ∃ g : C7, g = w * (1 - x) * zi := ⟨_, rfl⟩
  have ng : ‖g‖ = ‖w‖ := by
    rw [hg, norm_mul, norm_mul, D.u1x, uzi, mul_one, mul_one]
  have ex : x = z * c * (1 + g) := by
    rw [hg]
    linear_combination (-x) * hc1 + (-c) * hX + (-(c * w * (1 - x))) * hzi
  obtain ⟨Xs, hXs⟩ : ∃ Xs : C7, Xs = (z * c) ^ E' := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : C7, F = (1 + g) ^ E' := ⟨_, rfl⟩
  have eW : x ^ E' = Xs * F := by
    rw [hXs, hF, ← mul_zpow, ← ex]
  have nF : ‖F - 1‖ = ‖w‖ := by
    rw [hF, Val7.zpow_unit (lt_of_eq_of_lt ng hw) uE, ng]
  have uXs : ‖Xs‖ = 1 := by
    rw [hXs, norm_zpow, norm_mul, uz, uc, one_mul, one_zpow]
  have eD : x ^ E' - 1 = Xs * (F - 1) + (Xs - 1) := by
    rw [eW]
    ring
  have nT1 : ‖Xs * (F - 1)‖ = ‖w‖ := by rw [norm_mul, uXs, nF, one_mul]
  have nT3 : ‖Xs - 1‖ < 1 := by
    have e : Xs - 1 = x ^ E' - 1 - Xs * (F - 1) := by
      rw [eD]
      ring
    have h1 : ‖Xs * (F - 1)‖ < 1 := by
      rw [nT1]
      exact hw
    rw [e]
    exact nlt_sub hpu h1
  have nT3' : ‖Xs - 1‖ ≤ 7⁻¹ := by
    have eq : ((((zq * (1 + zq)⁻¹) ^ E' - 1 : ℚ)) : C7) = Xs - 1 := by
      rw [hXs, hc, hz, Rat.cast_sub, Rat.cast_one, Rat.cast_zpow, Rat.cast_mul, Rat.cast_inv,
        Rat.cast_add, Rat.cast_one]
    rw [← eq] at nT3 ⊢
    exact Val7.rat_small nT3
  have hw7 : 7⁻¹ < ‖w‖ := lt_of_sq (norm_nonneg w) hw hw2
  have hsmall : ‖Xs - 1‖ < ‖Xs * (F - 1)‖ := by
    rw [nT1]
    exact lt_of_le_of_lt nT3' hw7
  rw [eD, nadd_of_lt hsmall, nT1]

/-! ## The depths -/

/-- **The remaining depths** (Section 24.8). If `0 < v(w) < 1/2`, then `v(w) = 1/(12·7^h)` for
some `h ≥ 0`, `ε ≠ 0`, and `v(σ) - v(t) = v(ε) - h - 5/12 - v(w)`. -/
theorem depth (D : Deep tq zq εq m α β δ x y) (hε : ‖(εq : C7)‖ < 1)
    (hw : ‖x / (1 - x) - (zq : C7)‖ < 1) (hw2 : 7⁻¹ < ‖x / (1 - x) - (zq : C7)‖ ^ 2) :
    ∃ (h n0 : ℕ), Val7.val (x / (1 - x) - (zq : C7)) = 1 / (12 * (7 : ℝ) ^ h) ∧ εq ≠ 0 ∧
      Val7.val (εq : C7) = (n0 : ℝ) ∧
      Val7.val (x + y - 1) - Val7.val (tq : C7) =
        (n0 : ℝ) - (h : ℝ) - 5 / 12 - 1 / (12 * (7 : ℝ) ^ h) := by
  obtain ⟨k, N1, N2, hk, uN1, uN2, hδ, hβ, hN, nt⟩ := ints D
  have um : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one D.hm
  have hm0 : (m : C7) ≠ 0 := Val7.ne_zero_of_unit um
  have ht0 : (tq : C7) ≠ 0 := Val7.rat_ne_zero D.ht0
  have hw_orig := hw
  have hw2_orig := hw2
  -- the letters
  obtain ⟨w, hw'⟩ : ∃ w : C7, w = x / (1 - x) - (zq : C7) := ⟨_, rfl⟩
  obtain ⟨σ, hσ'⟩ : ∃ σ : C7, σ = x + y - 1 := ⟨_, rfl⟩
  rw [← hw'] at hw hw2 ⊢
  rw [← hσ']
  have hw7 : 7⁻¹ < ‖w‖ := lt_of_sq (norm_nonneg w) hw hw2
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw7
    norm_num at hw7
  have hσ0 : σ ≠ 0 := by
    rw [hσ']
    exact D.hσ0
  have nσt : ‖σ‖ < ‖(tq : C7)‖ := by
    rw [hσ']
    exact D.hσ
  -- the valuations
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Val7.val w := ⟨_, rfl⟩
  obtain ⟨vσ, hvσ⟩ : ∃ vσ : ℝ, vσ = Val7.val σ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    exact (Val7.val_pos hw0).mpr hw
  have hρ2 : 2 * ρ < 1 := by
    have h7 : ‖(7 : C7)‖ < ‖w ^ 2‖ := by
      rw [C7.norm_seven, norm_pow]
      exact hw2
    have h := (Val7.val_lt_val (pow_ne_zero 2 hw0) Val7.seven_ne_zero).mpr h7
    rw [Val7.val_sq, Val7.val_seven, ← hρ] at h
    exact h
  have vt : Val7.val (tq : C7) = (k : ℝ) := by
    have e : ‖(tq : C7)‖ = ‖(7 : C7) ^ k‖ := by rw [nt, Val7.norm_seven_pow]
    rw [Val7.val_eq_of_norm_eq e, Val7.val_seven_pow]
  have hsk : (k : ℝ) < vσ := by
    have h := (Val7.val_lt_val ht0 hσ0).mpr nσt
    rw [vt, ← hvσ] at h
    exact h
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [← hρ, ← hvσ, vt]
  -- the unit `W`
  obtain ⟨W, hW⟩ : ∃ W : C7, W = x ^ N1 * y ^ N2 := ⟨_, rfl⟩
  have nW : ‖W - 1‖ = ‖w ^ 2‖ := by
    rw [hW, hw', norm_pow]
    exact norm_W D uN2 hδ hβ hN hw_orig hw2_orig
  have hW0 : W - 1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at nW
    exact pow_ne_zero 2 hw0 (norm_eq_zero.mp nW.symm)
  have hW1 : ‖W - 1‖ < 1 := by
    rw [nW, norm_pow]
    exact pow_lt_one₀ (norm_nonneg w) hw (by norm_num)
  have vW : Val7.val (W - 1) = 2 * ρ := by
    rw [Val7.val_eq_of_norm_eq nW, Val7.val_sq, hρ]
  have nWk : ‖W ^ 7 ^ k - 1‖ = ‖σ‖ := by
    rw [hW, W_pow D hδ hβ, hσ']
    exact norm_U D D.ux
  have vWk : Val7.val (W ^ 7 ^ k - 1) = vσ := by
    rw [Val7.val_eq_of_norm_eq nWk, hvσ]
  -- the second identity
  obtain ⟨G, hG⟩ : ∃ G : C7, G = ((1 - (x + y - 1) / y) ^ m) ^ N2 *
      ((1 - (x + y - 1) / x) ^ m) ^ (-N1) := ⟨_, rfl⟩
  have nG : ‖G - 1‖ = ‖σ * w‖ := by
    rw [hG, norm_mul, hσ', hw']
    exact norm_G D uN2 hN hw_orig hw2_orig
  have hG0 : G - 1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at nG
    exact mul_ne_zero hσ0 hw0 (norm_eq_zero.mp nG.symm)
  have vG : Val7.val (G - 1) = vσ + ρ := by
    rw [Val7.val_eq_of_norm_eq nG, Val7.val_mul hσ0 hw0, hvσ, hρ]
  have hGpos : 0 < Val7.val (G - 1) := by
    rw [vG]
    linarith
  have hG1 : ‖G - 1‖ < 1 := (Val7.val_pos hG0).mp hGpos
  have hGhigh : 1 / 6 < Val7.val (G - 1) := by
    rw [vG]
    linarith
  obtain ⟨hGk0, hGk1, vGk⟩ := Val7.pow7_iter_high hG0 hG1 hGhigh k
  -- the exponent
  obtain ⟨E, hE⟩ : ∃ E : ℤ, E = α * δ - (β - (m : ℤ)) ^ 2 := ⟨_, rfl⟩
  have hGE : G ^ 7 ^ k = x ^ E := by
    rw [hG, hE]
    exact second_pow D hδ hβ
  have hEC : (E : C7) = (m : C7) ^ 2 * (tq : C7) ^ 2 * (εq : C7) := by
    rw [hE]
    exact cast_E D
  have hE0 : E ≠ 0 := by
    intro h
    apply hGk0
    rw [hGE, h, zpow_zero, sub_self]
  obtain ⟨K, E', hfac, uE⟩ := Val7.int_factor hE0
  have hECv : (E : C7) = (E' : C7) * (7 : C7) ^ K := by
    rw [hfac, Val7.cast_factor]
  have hEC0 : (E : C7) ≠ 0 := Val7.int_ne_zero hE0
  have hεC : (εq : C7) ≠ 0 := by
    intro h
    apply hEC0
    rw [hEC, h, mul_zero]
  have hεq : εq ≠ 0 := by
    intro h
    apply hεC
    rw [h, Rat.cast_zero]
  have vε : Val7.val (εq : C7) = (K : ℝ) - 2 * (k : ℝ) := by
    have h1 : Val7.val (E : C7) = (K : ℝ) := by
      rw [hECv, Val7.val_mul (Val7.ne_zero_of_unit uE) (Val7.seven_pow_ne_zero K),
        Val7.val_unit uE, Val7.val_seven_pow, zero_add]
    have h2 : Val7.val (E : C7) = 2 * (k : ℝ) + Val7.val (εq : C7) := by
      rw [hEC, Val7.val_mul (mul_ne_zero (pow_ne_zero 2 hm0) (pow_ne_zero 2 ht0)) hεC,
        Val7.val_mul (pow_ne_zero 2 hm0) (pow_ne_zero 2 ht0), Val7.val_sq, Val7.val_sq,
        Val7.val_unit um, vt]
      ring
    linarith
  have vεpos : 0 < Val7.val (εq : C7) := (Val7.val_pos hεC).mpr hε
  have hK2 : 2 * k < K := by
    have h : 2 * (k : ℝ) < (K : ℝ) := by linarith
    exact_mod_cast h
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, K = 2 * k + n0 := ⟨K - 2 * k, by omega⟩
  have hn01 : 1 ≤ n0 := by omega
  have hK1 : 1 ≤ K := by omega
  have hn0R : (K : ℝ) = 2 * (k : ℝ) + (n0 : ℝ) := by exact_mod_cast hn0
  have hn01R : (1 : ℝ) ≤ (n0 : ℝ) := by exact_mod_cast hn01
  have vε' : Val7.val (εq : C7) = (n0 : ℝ) := by
    rw [vε, hn0R]
    ring
  -- the unit `x^{E'}`
  obtain ⟨u, hu⟩ : ∃ u : C7, u = x ^ E' := ⟨_, rfl⟩
  have huK : u ^ 7 ^ K = G ^ 7 ^ k := by
    rw [hGE, hu, hfac, zpow_mul, zpow_natCast]
  have uu : ‖u‖ = 1 := by rw [hu, norm_zpow, D.ux, one_zpow]
  have hu1 : ‖u - 1‖ < 1 := by
    refine Val7.pu_of_pow uu.le K ?_
    rw [huK]
    exact hGk1
  have hu1' : ‖x ^ E' - 1‖ < 1 := by
    rw [← hu]
    exact hu1
  have nu : ‖u - 1‖ = ‖w‖ := by
    rw [hu, hw']
    exact norm_xpow D uE hu1' hw_orig hw2_orig
  have hu0 : u - 1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at nu
    exact hw0 (norm_eq_zero.mp nu.symm)
  have vu : Val7.val (u - 1) = ρ := by
    rw [Val7.val_eq_of_norm_eq nu, hρ]
  have vuK : Val7.val (u ^ 7 ^ K - 1) = vσ + ρ + (k : ℝ) := by
    rw [huK, vGk, vG]
  have huK0 : u ^ 7 ^ K - 1 ≠ 0 := by
    rw [huK]
    exact hGk0
  have hVu : 1 / 6 ≤ Val7.val (u ^ 7 ^ K - 1) := by
    rw [vuK]
    linarith
  -- one low step for `u`
  have step1 : ρ < 1 / 6 → 1 / 6 < 7 * ρ → vσ + ρ + (k : ℝ) = 7 * ρ + ((K : ℝ) - 1) := by
    intro ha hb
    have hlow1 : ∀ l : ℕ, l < 1 → (7 : ℝ) ^ l * Val7.val (u - 1) < 1 / 6 := by
      intro l hl
      have hl0 : l = 0 := by omega
      rw [hl0, pow_zero, one_mul, vu]
      exact ha
    have hhigh1 : 1 / 6 < (7 : ℝ) ^ 1 * Val7.val (u - 1) := by
      rw [pow_one, vu]
      exact hb
    obtain ⟨-, hval⟩ := iter_eq hu0 hu1 1 K hlow1 hhigh1 hVu
    rw [vuK, vu, pow_one, Nat.cast_one] at hval
    exact hval
  by_cases htie : ∃ i : ℕ, (7 : ℝ) ^ i * (2 * ρ) = 1 / 6
  · -- the depths `1/(12·7^i)`
    obtain ⟨i, hi⟩ := htie
    have hiρ : (7 : ℝ) ^ i * ρ = 1 / 12 := by linarith
    have h12 : (12 : ℝ) * (7 : ℝ) ^ i ≠ 0 := by positivity
    have hρi : ρ = 1 / (12 * (7 : ℝ) ^ i) := by
      rw [eq_div_iff h12]
      linarith
    have hlow : ∀ l : ℕ, l < i + 1 → (7 : ℝ) ^ l * Val7.val (u - 1) < 1 / 6 := by
      intro l hl
      rw [vu]
      have hli : l ≤ i := by omega
      have hle : (7 : ℝ) ^ l ≤ (7 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hli
      have h2 := mul_le_mul_of_nonneg_right hle hρ0.le
      linarith
    have e7 : (7 : ℝ) ^ (i + 1) = 7 * (7 : ℝ) ^ i := by ring
    have hhigh : 1 / 6 < (7 : ℝ) ^ (i + 1) * Val7.val (u - 1) := by
      rw [vu, e7]
      linarith
    obtain ⟨-, hval⟩ := iter_eq hu0 hu1 (i + 1) K hlow hhigh hVu
    rw [vuK, vu, e7, Nat.cast_add, Nat.cast_one] at hval
    refine ⟨i, n0, hρi, hεq, vε', ?_⟩
    rw [← hρi]
    linarith
  · -- no other depth
    exfalso
    have hnt : ∀ i : ℕ, (7 : ℝ) ^ i * (2 * ρ) ≠ 1 / 6 := fun i hi => htie ⟨i, hi⟩
    have h2ρ : (0 : ℝ) < 2 * ρ := by linarith
    obtain ⟨j, hlowW, hhighW⟩ := Val7.exists_cross h2ρ hnt
    rw [← vW] at hlowW hhighW
    have hVW : 1 / 6 ≤ Val7.val (W ^ 7 ^ k - 1) := by
      rw [vWk]
      linarith
    obtain ⟨-, hvalW⟩ := iter_eq hW0 hW1 j k hlowW hhighW hVW
    rw [vWk, vW] at hvalW
    rw [vW] at hlowW hhighW
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · rcases Nat.lt_or_ge j 1 with hj1 | hj1
      · -- `j = 0`: `v(σ) - k = 2ρ`
        have hj0 : j = 0 := by omega
        rw [hj0, pow_zero, one_mul] at hhighW
        rw [hj0, pow_zero, one_mul, Nat.cast_zero, sub_zero] at hvalW
        rcases lt_trichotomy ρ (1 / 6) with h | h | h
        · have hs := step1 h (by linarith)
          linarith
        · have hb := tie_bound hu0 hu1 (vu.trans h) hK1 huK0
          rw [vuK] at hb
          linarith
        · have hh : 1 / 6 < Val7.val (u - 1) := by
            rw [vu]
            exact h
          obtain ⟨-, -, hv⟩ := Val7.pow7_iter_high hu0 hu1 hh K
          rw [vuK, vu] at hv
          linarith
      · -- `j = 1`: `v(σ) - k = 14ρ - 1`
        have hj1' : j = 1 := by omega
        have h0 := hlowW 0 (by omega)
        rw [pow_zero, one_mul] at h0
        rw [hj1', pow_one, Nat.cast_one] at hvalW
        have hs := step1 (by linarith) (by linarith)
        linarith
    · -- `j ≥ 2`: `v(σ) < k`
      obtain ⟨j', hj'⟩ : ∃ j' : ℕ, j = j' + 2 := ⟨j - 2, by omega⟩
      have h0 := hlowW (j' + 1) (by omega)
      have e7 : (7 : ℝ) ^ (j' + 2) = 7 * (7 : ℝ) ^ (j' + 1) := by ring
      rw [hj', e7] at hvalW
      push_cast at hvalW
      have hj0 : (0 : ℝ) ≤ (j' : ℝ) := Nat.cast_nonneg j'
      linarith

end NahmDR.End24
