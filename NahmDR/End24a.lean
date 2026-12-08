import NahmDR.Val7

/-!
# The endpoint gap, part 1: the unit `W`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 24.7-24.8.
The matrix is

  `a = t(z² + ε)`,  `b = 1 + tz`,  `d = t`,

with `t, z, ε` rational, `v(t) = k ≥ 1`, `z` and `1 + z` units at `7` and `ε` small. A point
`(x, y)` of `ℂ₇²` satisfies the Nahm equations `(1 - x)^m = x^α y^β`, `(1 - y)^m = x^β y^δ`
(`α = am`, `β = bm`, `δ = dm`, `m` prime to `7`), with `x, 1 - x, y, 1 - y` units,
`σ = x + y - 1 ≠ 0`, `v(σ) > k` (`Deep`). Put `X = x/(1 - x)` and `w = X - z`.

* `ints`: `δ = N₂ 7^k` and `β - m = N₁ 7^k` with `N₁, N₂` prime to `7` and `N₁ = N₂ z`.
* `first_id`, `second_id`: `(1 - σ/x)^m = x^{β - m} y^δ` and `(1 - σ/y)^m = x^α y^{β - m}`.
* `W_pow`: for `W = x^{N₁} y^{N₂}`, `W^{7^k} = (1 - σ/x)^m`; so `‖W^{7^k} - 1‖ = ‖σ‖`
  (`norm_U`).
* `norm_W`: `‖W - 1‖ = ‖w‖²` if `v(w) < 1/2`. On the line `x + y = 1` the function
  `x^{N₁}(1 - x)^{N₂}` is stationary at the rational point `x* = z/(1 + z)`, with a unit second
  derivative (`norm_F`); its value there is a rational principal unit; and the correction from
  `σ` is smaller.

The paper states this with `p`-adic logarithms; here everything is multiplicative.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.FlatExtra NahmDR.ProdExtra NahmDR.Gauss7

open NahmDR.Cubic22 (i_add i_neg i_sub i_mul i_pow i_one n2 n3)

namespace NahmDR.End24

/-! ## Small lemmas -/

theorem nlt_sub {x y : C7} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x - y‖ < r := by
  have hy' : ‖-y‖ < r := by
    rw [norm_neg]
    exact hy
  rw [sub_eq_add_neg]
  exact nlt_add hx hy'

theorem norm_four : ‖(4 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 4) (by decide)

/-! ## The second-order expansion on the line `x + y = 1` -/

/-- With `N₁ = N₂ z`: `‖(1 + g/z)^{N₁} (1 - g)^{N₂} - 1‖ = ‖g‖²`. The linear terms cancel and
the quadratic term is `-N₂ g² (1 + 1/z)/2`. -/
theorem norm_F {z zi g : C7} {N1 N2 : ℤ} (hzi : z * zi = 1) (uzi : ‖zi‖ = 1)
    (u1 : ‖1 + zi‖ = 1) (uN2 : ‖(N2 : C7)‖ = 1) (hN : (N1 : C7) = (N2 : C7) * z)
    (hg1 : ‖g‖ < 1) : ‖(1 + g * zi) ^ N1 * (1 + -g) ^ N2 - 1‖ = ‖g‖ ^ 2 := by
  by_cases hg0 : g = 0
  · rw [hg0]
    simp
  have hr : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  have np : ‖g * zi‖ < 1 := by
    rw [norm_mul, uzi, mul_one]
    exact hg1
  have ng : ‖-g‖ < 1 := by
    rw [norm_neg]
    exact hg1
  obtain ⟨S1, hS1, eA⟩ := Val7.binom_zpow2 np N1
  obtain ⟨S2, hS2, eB⟩ := Val7.binom_zpow2 ng N2
  obtain ⟨A, hA⟩ : ∃ A : C7, A = (1 + g * zi) ^ N1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : C7, B = (1 + -g) ^ N2 := ⟨_, rfl⟩
  rw [← hA] at eA
  rw [← hB] at eB
  rw [← hA, ← hB]
  have hc : (N1 : C7) * (g * zi) = (N2 : C7) * g := by
    rw [hN]
    linear_combination ((N2 : C7) * g) * hzi
  have key : 4 * (A * B) - 4 = -(2 * (N2 : C7) * g ^ 2 * (1 + zi)) +
      g ^ 3 * (2 * zi ^ 3 * S1 - 2 * S2 +
        2 * (N2 : C7) * ((N2 : C7) * ((N2 : C7) - 1) - g * S2) -
        2 * (N2 : C7) * ((N1 : C7) * ((N1 : C7) - 1) * zi ^ 2 + g * zi ^ 3 * S1) +
        g * ((N1 : C7) * ((N1 : C7) - 1) * zi ^ 2 + g * zi ^ 3 * S1) *
          ((N2 : C7) * ((N2 : C7) - 1) - g * S2)) := by
    linear_combination (2 * B) * eA +
      (2 + 2 * (N1 : C7) * (g * zi) + (N1 : C7) * ((N1 : C7) - 1) * (g * zi) ^ 2 +
        (g * zi) ^ 3 * S1) * eB +
      (4 + 2 * g ^ 2 * ((N2 : C7) * ((N2 : C7) - 1) - g * S2) +
        2 * ((N1 : C7) * (g * zi) - (N2 : C7) * g) - 2 * (g * zi)) * hc
  have iN1 : ‖(N1 : C7)‖ ≤ 1 := norm_int_le N1
  have iN2 : ‖(N2 : C7)‖ ≤ 1 := norm_int_le N2
  have izi : ‖zi‖ ≤ 1 := le_of_eq uzi
  have ig : ‖g‖ ≤ 1 := hg1.le
  have ial : ‖(N1 : C7) * ((N1 : C7) - 1) * zi ^ 2 + g * zi ^ 3 * S1‖ ≤ 1 :=
    i_add (i_mul (i_mul iN1 (i_sub iN1 i_one)) (i_pow izi 2)) (i_mul (i_mul ig (i_pow izi 3)) hS1)
  have ibe : ‖(N2 : C7) * ((N2 : C7) - 1) - g * S2‖ ≤ 1 :=
    i_sub (i_mul iN2 (i_sub iN2 i_one)) (i_mul ig hS2)
  obtain ⟨al, hal⟩ : ∃ al : C7, al = (N1 : C7) * ((N1 : C7) - 1) * zi ^ 2 + g * zi ^ 3 * S1 :=
    ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ be : C7, be = (N2 : C7) * ((N2 : C7) - 1) - g * S2 := ⟨_, rfl⟩
  rw [← hal, ← hbe] at key
  rw [← hal] at ial
  rw [← hbe] at ibe
  have iCp : ‖2 * zi ^ 3 * S1 - 2 * S2 + 2 * (N2 : C7) * be - 2 * (N2 : C7) * al +
      g * al * be‖ ≤ 1 :=
    i_add (i_sub (i_add (i_sub (i_mul (i_mul n2 (i_pow izi 3)) hS1) (i_mul n2 hS2))
      (i_mul (i_mul n2 iN2) ibe)) (i_mul (i_mul n2 iN2) ial)) (i_mul (i_mul ig ial) ibe)
  obtain ⟨Cp, hCp⟩ : ∃ Cp : C7, Cp = 2 * zi ^ 3 * S1 - 2 * S2 + 2 * (N2 : C7) * be -
      2 * (N2 : C7) * al + g * al * be := ⟨_, rfl⟩
  rw [← hCp] at key iCp
  have nM : ‖-(2 * (N2 : C7) * g ^ 2 * (1 + zi))‖ = ‖g‖ ^ 2 := by
    rw [norm_neg, norm_mul, norm_mul, norm_mul, Val7.norm_two, uN2, norm_pow, u1]
    ring
  have nC : ‖g ^ 3 * Cp‖ < ‖g‖ ^ 2 := by
    rw [norm_mul, norm_pow]
    have h1 := mul_le_mul_of_nonneg_left iCp (pow_nonneg (norm_nonneg g) 3)
    rw [mul_one] at h1
    have h3 := mul_lt_mul_of_pos_left hg1 (pow_pos hr 2)
    rw [mul_one] at h3
    have e3 : ‖g‖ ^ 3 = ‖g‖ ^ 2 * ‖g‖ := by ring
    rw [e3] at h1 ⊢
    exact lt_of_le_of_lt h1 h3
  have hlt : ‖g ^ 3 * Cp‖ < ‖-(2 * (N2 : C7) * g ^ 2 * (1 + zi))‖ := by
    rw [nM]
    exact nC
  have h4 : ‖4 * (A * B) - 4‖ = ‖g‖ ^ 2 := by
    rw [key, nadd_of_lt hlt, nM]
  have e4 : 4 * (A * B) - 4 = 4 * (A * B - 1) := by ring
  rw [e4, norm_mul, norm_four, one_mul] at h4
  exact h4

/-! ## The deep chart at a place -/

/-- The hypotheses of the endpoint statement at a place (Section 24.7): the rank-one matrix
`a = t(z² + ε)`, `b = 1 + tz`, `d = t`, a solution `(x, y)` of the Nahm equations with unit
letters, and `0 ≠ σ = x + y - 1` with `v(σ) > v(t)`. -/
structure Deep (tq zq εq : ℚ) (m : ℕ) (α β δ : ℤ) (x y : C7) : Prop where
  hm : Nat.Coprime 7 m
  hα : (tq : C7) * ((zq : C7) ^ 2 + (εq : C7)) * (m : C7) = (α : C7)
  hβ : (1 + (tq : C7) * (zq : C7)) * (m : C7) = (β : C7)
  hδ : (tq : C7) * (m : C7) = (δ : C7)
  ht : ‖(tq : C7)‖ < 1
  ht0 : tq ≠ 0
  uz : ‖(zq : C7)‖ = 1
  uz1 : ‖1 + (zq : C7)‖ = 1
  ux : ‖x‖ = 1
  u1x : ‖1 - x‖ = 1
  uy : ‖y‖ = 1
  u1y : ‖1 - y‖ = 1
  E1 : (1 - x) ^ m = x ^ α * y ^ β
  E2 : (1 - y) ^ m = x ^ β * y ^ δ
  hσ0 : x + y - 1 ≠ 0
  hσ : ‖x + y - 1‖ < ‖(tq : C7)‖

variable {tq zq εq : ℚ} {m : ℕ} {α β δ : ℤ} {x y : C7}

/-- The exponents: `δ = N₂ 7^k`, `β - m = N₁ 7^k` with `N₁, N₂` prime to `7`, `N₁ = N₂ z`,
and `‖t‖ = 7^{-k}`, `k ≥ 1`. -/
theorem ints (D : Deep tq zq εq m α β δ x y) :
    ∃ (k : ℕ) (N1 N2 : ℤ), 1 ≤ k ∧ ‖(N1 : C7)‖ = 1 ∧ ‖(N2 : C7)‖ = 1 ∧
      δ = N2 * ((7 ^ k : ℕ) : ℤ) ∧ β - (m : ℤ) = N1 * ((7 ^ k : ℕ) : ℤ) ∧
      (N1 : C7) = (N2 : C7) * (zq : C7) ∧ ‖(tq : C7)‖ = (7⁻¹ : ℝ) ^ k := by
  have um : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one D.hm
  have hm0 : (m : C7) ≠ 0 := Val7.ne_zero_of_unit um
  have ht0 : (tq : C7) ≠ 0 := Val7.rat_ne_zero D.ht0
  have hz0 : (zq : C7) ≠ 0 := Val7.ne_zero_of_unit D.uz
  -- `δ`
  have hδC : (δ : C7) ≠ 0 := by
    rw [← D.hδ]
    exact mul_ne_zero ht0 hm0
  have hδ0 : δ ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hδC
    exact hδC rfl
  obtain ⟨k, N2, hN2, uN2⟩ := Val7.int_factor hδ0
  have nδ : ‖(δ : C7)‖ = (7⁻¹ : ℝ) ^ k := by
    rw [hN2, Val7.cast_factor, norm_mul, uN2, one_mul, Val7.norm_seven_pow]
  have nt : ‖(tq : C7)‖ = (7⁻¹ : ℝ) ^ k := by
    rw [← nδ, ← D.hδ, norm_mul, um, mul_one]
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exfalso
      have h1 := D.ht
      rw [nt, h, pow_zero] at h1
      exact lt_irrefl _ h1
    · omega
  -- `β - m`
  have e1C : ((β - (m : ℤ) : ℤ) : C7) = (δ : C7) * (zq : C7) := by
    rw [Int.cast_sub, Int.cast_natCast, ← D.hβ, ← D.hδ]
    ring
  have he1C : ((β - (m : ℤ) : ℤ) : C7) ≠ 0 := by
    rw [e1C]
    exact mul_ne_zero hδC hz0
  have he10 : β - (m : ℤ) ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at he1C
    exact he1C rfl
  obtain ⟨k', N1, hN1, uN1⟩ := Val7.int_factor he10
  have h1 : ‖((β - (m : ℤ) : ℤ) : C7)‖ = (7⁻¹ : ℝ) ^ k' := by
    rw [hN1, Val7.cast_factor, norm_mul, uN1, one_mul, Val7.norm_seven_pow]
  have nk : (7⁻¹ : ℝ) ^ k' = (7⁻¹ : ℝ) ^ k := by
    rw [← h1, e1C, norm_mul, D.uz, mul_one, nδ]
  have ekk : k' = k := Val7.inv7_pow_inj nk
  rw [ekk] at hN1
  refine ⟨k, N1, N2, hk, uN1, uN2, hN2, hN1, ?_, nt⟩
  have h7 : (7 : C7) ^ k ≠ 0 := Val7.seven_pow_ne_zero k
  have e2 : (N1 : C7) * (7 : C7) ^ k = (N2 : C7) * (zq : C7) * (7 : C7) ^ k := by
    rw [← Val7.cast_factor, ← hN1, e1C, hN2, Val7.cast_factor]
    ring
  exact mul_right_cancel₀ h7 e2

/-- The second Nahm equation: `(1 - σ/x)^m = x^{β - m} y^δ`. -/
theorem first_id (D : Deep tq zq εq m α β δ x y) :
    (1 - (x + y - 1) / x) ^ m = x ^ (β - (m : ℤ)) * y ^ δ := by
  have hx0 : x ≠ 0 := Val7.ne_zero_of_unit D.ux
  have hs : x * ((x + y - 1) / x) = x + y - 1 := by
    rw [mul_comm]
    exact div_mul_cancel₀ (x + y - 1) hx0
  have e1 : 1 - y = x * (1 - (x + y - 1) / x) := by
    rw [mul_sub, mul_one, hs]
    ring
  have h := D.E2
  rw [e1, mul_pow] at h
  have e2 : x ^ (m : ℤ) * x ^ (β - (m : ℤ)) = x ^ β := by
    rw [← zpow_add₀ hx0]
    congr 1
    ring
  rw [zpow_natCast] at e2
  rw [← e2, mul_assoc] at h
  exact mul_left_cancel₀ (pow_ne_zero m hx0) h

/-- The first Nahm equation: `(1 - σ/y)^m = x^α y^{β - m}`. -/
theorem second_id (D : Deep tq zq εq m α β δ x y) :
    (1 - (x + y - 1) / y) ^ m = x ^ α * y ^ (β - (m : ℤ)) := by
  have hy0 : y ≠ 0 := Val7.ne_zero_of_unit D.uy
  have hs : y * ((x + y - 1) / y) = x + y - 1 := by
    rw [mul_comm]
    exact div_mul_cancel₀ (x + y - 1) hy0
  have e1 : 1 - x = y * (1 - (x + y - 1) / y) := by
    rw [mul_sub, mul_one, hs]
    ring
  have h := D.E1
  rw [e1, mul_pow] at h
  have e2 : y ^ (m : ℤ) * y ^ (β - (m : ℤ)) = y ^ β := by
    rw [← zpow_add₀ hy0]
    congr 1
    ring
  rw [zpow_natCast] at e2
  rw [← e2, mul_left_comm] at h
  exact mul_left_cancel₀ (pow_ne_zero m hy0) h

/-- `W^{7^k} = (1 - σ/x)^m` for `W = x^{N₁} y^{N₂}`. -/
theorem W_pow (D : Deep tq zq εq m α β δ x y) {k : ℕ} {N1 N2 : ℤ}
    (hδ : δ = N2 * ((7 ^ k : ℕ) : ℤ)) (hβ : β - (m : ℤ) = N1 * ((7 ^ k : ℕ) : ℤ)) :
    (x ^ N1 * y ^ N2) ^ 7 ^ k = (1 - (x + y - 1) / x) ^ m := by
  have e1 : x ^ (β - (m : ℤ)) = (x ^ N1) ^ 7 ^ k := by
    rw [hβ, zpow_mul, zpow_natCast]
  have e2 : y ^ δ = (y ^ N2) ^ 7 ^ k := by
    rw [hδ, zpow_mul, zpow_natCast]
  rw [first_id D, e1, e2, mul_pow]

/-- `‖(1 - σ/u)^m - 1‖ = ‖σ‖` for a unit `u`. -/
theorem norm_U (D : Deep tq zq εq m α β δ x y) {u : C7} (hu : ‖u‖ = 1) :
    ‖(1 - (x + y - 1) / u) ^ m - 1‖ = ‖x + y - 1‖ := by
  have um : ‖(((m : ℕ) : ℤ) : C7)‖ = 1 := by
    rw [Int.cast_natCast]
    exact C7.norm_natCast_eq_one D.hm
  have nd : ‖-((x + y - 1) / u)‖ = ‖x + y - 1‖ := by
    rw [norm_neg, norm_div, hu, div_one]
  have h1 : ‖-((x + y - 1) / u)‖ < 1 := by
    rw [nd]
    exact lt_trans D.hσ D.ht
  have h := Val7.zpow_unit h1 um
  rw [zpow_natCast, nd] at h
  have e : (1 : C7) + -((x + y - 1) / u) = 1 - (x + y - 1) / u := by ring
  rw [e] at h
  exact h

/-- **The unit `W`.** If `v(w) < 1/2` for `w = x/(1 - x) - z`, then `‖W - 1‖ = ‖w‖²`. -/
theorem norm_W (D : Deep tq zq εq m α β δ x y) {k : ℕ} {N1 N2 : ℤ} (uN2 : ‖(N2 : C7)‖ = 1)
    (hδ : δ = N2 * ((7 ^ k : ℕ) : ℤ)) (hβ : β - (m : ℤ) = N1 * ((7 ^ k : ℕ) : ℤ))
    (hN : (N1 : C7) = (N2 : C7) * (zq : C7)) (hw : ‖x / (1 - x) - (zq : C7)‖ < 1)
    (hw2 : 7⁻¹ < ‖x / (1 - x) - (zq : C7)‖ ^ 2) :
    ‖x ^ N1 * y ^ N2 - 1‖ = ‖x / (1 - x) - (zq : C7)‖ ^ 2 := by
  have h1x : 1 - x ≠ 0 := Val7.ne_zero_of_unit D.u1x
  -- the rational centre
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
  have u1zi : ‖1 + zi‖ = 1 := by
    have e : 1 + zi = zi * (1 + z) := by linear_combination (-1 : C7) * hzi
    rw [e, norm_mul, uzi, uz1, mul_one]
  -- the point
  obtain ⟨σ, hσ⟩ : ∃ σ : C7, σ = x + y - 1 := ⟨_, rfl⟩
  obtain ⟨w, hw'⟩ : ∃ w : C7, w = x / (1 - x) - z := ⟨_, rfl⟩
  rw [← hz] at hN hw hw2 ⊢
  rw [← hw'] at hw hw2 ⊢
  have nσ : ‖σ‖ < 1 := by
    rw [hσ]
    exact lt_trans D.hσ D.ht
  have nσ7 : ‖σ‖ < 7⁻¹ := by
    rw [hσ]
    exact lt_of_lt_of_le D.hσ (Val7.rat_small D.ht)
  have hX : (w + z) * (1 - x) = x := by
    rw [hw']
    have h := div_mul_cancel₀ x h1x
    linear_combination h
  obtain ⟨g, hg⟩ : ∃ g : C7, g = w * (1 - x) := ⟨_, rfl⟩
  have ng : ‖g‖ = ‖w‖ := by rw [hg, norm_mul, D.u1x, mul_one]
  have ex : x = z * c * (1 + g * zi) := by
    linear_combination (-x) * hc1 + (-c) * hX + (-c) * hg + (-(c * g)) * hzi
  have e1x : 1 - x = c * (1 + -g) := by
    linear_combination (x - 1) * hc1 + c * hX + c * hg
  obtain ⟨v, hv⟩ : ∃ v : C7, v = σ / (1 - x) := ⟨_, rfl⟩
  have nv : ‖v‖ = ‖σ‖ := by rw [hv, norm_div, D.u1x, div_one]
  have ey : y = (1 - x) * (1 + v) := by
    rw [hv, hσ]
    have h := div_mul_cancel₀ (x + y - 1) h1x
    linear_combination (-1 : C7) * h
  -- the three factors of `W`
  obtain ⟨Ws, hWs⟩ : ∃ Ws : C7, Ws = (z * c) ^ N1 * c ^ N2 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : C7, F = (1 + g * zi) ^ N1 * (1 + -g) ^ N2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : C7, V = (1 + v) ^ N2 := ⟨_, rfl⟩
  have eW : x ^ N1 * y ^ N2 = Ws * F * V := by
    have e1 : x ^ N1 = (z * c) ^ N1 * (1 + g * zi) ^ N1 := by
      rw [← mul_zpow, ← ex]
    have e2 : y ^ N2 = c ^ N2 * (1 + -g) ^ N2 * (1 + v) ^ N2 := by
      rw [← mul_zpow, ← mul_zpow, ← e1x, ← ey]
    rw [e1, e2, hWs, hF, hV]
    ring
  have nV : ‖V - 1‖ = ‖σ‖ := by
    rw [hV, Val7.zpow_unit (lt_of_eq_of_lt nv nσ) uN2, nv]
  have nF : ‖F - 1‖ = ‖w‖ ^ 2 := by
    rw [hF, norm_F hzi uzi u1zi uN2 hN (lt_of_eq_of_lt ng hw), ng]
  have uWs : ‖Ws‖ = 1 := by
    rw [hWs, norm_mul, norm_zpow, norm_zpow, norm_mul, uz, uc, one_mul, one_zpow, one_zpow,
      one_mul]
  have uV : ‖V‖ = 1 := norm_eq_one_of_norm_sub_one_lt (lt_of_eq_of_lt nV nσ)
  -- `W` is a principal unit
  have nW : ‖x ^ N1 * y ^ N2‖ = 1 := by
    rw [norm_mul, norm_zpow, norm_zpow, D.ux, D.uy, one_zpow, one_zpow, one_mul]
  have hWpu : ‖x ^ N1 * y ^ N2 - 1‖ < 1 := by
    refine Val7.pu_of_pow nW.le k ?_
    rw [W_pow D hδ hβ, norm_U D D.ux]
    exact lt_trans D.hσ D.ht
  -- the decomposition of `W - 1`
  have eD : x ^ N1 * y ^ N2 - 1 = Ws * (F - 1) * V + (Ws * (V - 1) + (Ws - 1)) := by
    rw [eW]
    ring
  have nT1 : ‖Ws * (F - 1) * V‖ = ‖w‖ ^ 2 := by
    rw [norm_mul, norm_mul, uWs, uV, nF, one_mul, mul_one]
  have nT2 : ‖Ws * (V - 1)‖ = ‖σ‖ := by rw [norm_mul, uWs, nV, one_mul]
  have hw21 : ‖w‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg w) hw (by norm_num)
  have nT3 : ‖Ws - 1‖ < 1 := by
    have e : Ws - 1 = x ^ N1 * y ^ N2 - 1 - Ws * (F - 1) * V - Ws * (V - 1) := by
      rw [eD]
      ring
    have h1 : ‖Ws * (F - 1) * V‖ < 1 := by
      rw [nT1]
      exact hw21
    have h2 : ‖Ws * (V - 1)‖ < 1 := by
      rw [nT2]
      exact nσ
    rw [e]
    exact nlt_sub (nlt_sub hWpu h1) h2
  have nT3' : ‖Ws - 1‖ ≤ 7⁻¹ := by
    have eq : ((((zq * (1 + zq)⁻¹) ^ N1 * ((1 + zq)⁻¹) ^ N2 - 1 : ℚ)) : C7) = Ws - 1 := by
      rw [hWs, hc, hz, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_zpow, Rat.cast_zpow,
        Rat.cast_mul, Rat.cast_inv, Rat.cast_add, Rat.cast_one]
    rw [← eq] at nT3 ⊢
    exact Val7.rat_small nT3
  -- the sizes
  have hσw : ‖σ‖ < ‖w‖ ^ 2 := lt_trans nσ7 hw2
  have h3w : ‖Ws - 1‖ < ‖w‖ ^ 2 := lt_of_le_of_lt nT3' hw2
  have h2w : ‖Ws * (V - 1)‖ < ‖w‖ ^ 2 := by
    rw [nT2]
    exact hσw
  have hsmall : ‖Ws * (V - 1) + (Ws - 1)‖ < ‖Ws * (F - 1) * V‖ := by
    rw [nT1]
    exact nlt_add h2w h3w
  rw [eD, nadd_of_lt hsmall, nT1]

end NahmDR.End24
