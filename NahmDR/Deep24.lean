import NahmDR.Soft22

/-!
# The deep count at the zero-cubic residue

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 24.11 and
24.12: on the surviving disc `v(w) ≥ 1/2` the Nahm equations have at most three solutions.

Let `t, z, ε ∈ ℂ₇` with `0 < ‖t‖ < 1`, `z` and `1 + z` units and `ε` small, and

  `a = t(z² + ε)`,  `b = 1 + tz`,  `d = t`,

with a common denominator `m` prime to `7`. A *deep point* is a solution `(x, y)` of

  `(1 - x)^m = x^α y^β`,  `(1 - y)^m = x^β y^δ`

with `x, 1 - x, y, 1 - y` units, `‖x + y - 1‖ < ‖t‖` and `‖X - z‖² ≤ 1/7`, `X = x/(1 - x)`.

**Statement (`deep_count`).** There are at most three deep points.

**Proof.** All deep points lie in one residue disc. Fix one of them, `(x₀, y₀)`, and write
`x = x₀(1 + s)`. As in `Soft22`, `s` is a zero of

  `G(s) = 1 - Y((1 - Xs)^{1/b}(1 + s)^{-a/b} - 1) - (1 - Xs)^{d/b}(1 + s)^{(b² - ad)/b}`

and determines the point; here `‖s‖² ≤ 1/7`. The exponents are `1 + f₁, e₂, e₃, 1 + f₄` with
`f₁, e₂, e₃, f₄` of norm at most `‖t‖`, so

  `(1 - Xs)^{1/b}(1 + s)^{-a/b} = (1 - Xs) Φ₁`,  `(1 - Xs)^{d/b}(1 + s)^{(b² - ad)/b} = (1 + s) Φ₂`,

where `Φ₁, Φ₂` are products of two binomial series with exponents of norm at most `‖t‖`
(`Bs_succ`). Absorption, `n C(f, n) = f C(f - 1, n - 1)`, gives `‖C(f, n)‖ ≤ ‖f‖ ‖n‖⁻¹`
(`norm_choose_succ`), and `2 v₇(n) + min(n, 4) ≤ n` (`two_mul_padicValNat_le`) gives, on a
disc of radius `ρ` with `ρ² ≤ 1/7`,

  `‖C(f, n)‖ ρⁿ ≤ ‖f‖ ρ^{min(n,4)}`  (`n ≥ 1`)

(`norm_bs_wt`). This weight is submultiplicative (`TS.mul`), so every coefficient of `G` of
degree `n ≥ 4` satisfies `‖Gₙ‖ ρⁿ ≤ ‖t‖ ρ⁴` (`tail_G`). The cubic coefficient is given by the
identity `Soft22.J3`,

  `6b³h G₃ = (-b² + 3b + (d + 1)h) q(h) - b X(1 + X) q'(h) - 6b³ D P₃`,  `h = a + X`,

and at a deep point `‖D‖ < ‖t‖`, `‖q(h)‖ < ‖t‖`, `‖q'(h)‖ = ‖t‖` (`det_deep`, `cubic_deep`:
`q = t q̃` and `q' = t q̃'` with `q̃ ≡ 0` and `q̃' ≡ -3z(z + 1)` modulo the maximal ideal). So
`‖G₃‖ = ‖t‖`, and on the disc of the largest zero every term of degree at least four is
strictly smaller than the cubic one. Strassmann's theorem, with a case distinction on which of
the terms of degree `1, 2, 3` is the last largest one, bounds the number of zeros by three
(`card_le_three_wt`). No estimate of the linear and quadratic coefficients is needed.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Chart1 NahmDR.FlatExtra
  NahmDR.Cubic22 NahmDR.Soft22

namespace NahmDR.Deep24

/-! ## Numerics -/

/-- `2 v₇(n) + min(n, 4) ≤ n` for `n ≥ 1`. -/
theorem two_mul_padicValNat_le {n : ℕ} (hn : 1 ≤ n) : 2 * padicValNat 7 n + min n 4 ≤ n := by
  have h7 : 7 ^ padicValNat 7 n ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have hb : ∀ k : ℕ, 1 + 6 * k ≤ 7 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : 1 ≤ 7 ^ k := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ]
      omega
  have h1 := hb (padicValNat 7 n)
  have h2 : min n 4 ≤ n := min_le_left n 4
  have h3 : min n 4 ≤ 4 := min_le_right n 4
  rcases Nat.eq_zero_or_pos (padicValNat 7 n) with h0 | hpos
  · rw [h0]
    omega
  · omega

theorem min_four_add (i j : ℕ) : min (i + j) 4 ≤ min i 4 + min j 4 := by
  rcases Nat.lt_or_ge i 4 with hi | hi
  · rcases Nat.lt_or_ge j 4 with hj | hj
    · rw [min_eq_left hi.le, min_eq_left hj.le]
      exact min_le_left _ _
    · rw [min_eq_left hi.le, min_eq_right hj]
      exact (min_le_right _ _).trans (Nat.le_add_left 4 i)
  · rw [min_eq_right hi]
    exact (min_le_right _ _).trans (Nat.le_add_right 4 _)

/-- A nonnegative real number with square at most `1/7` is less than one. -/
theorem lt_one_of_sq {r : ℝ} (hr : 0 ≤ r) (h2 : r ^ 2 ≤ 7⁻¹) : r < 1 := by
  by_contra h
  have h' : 1 ≤ r := not_lt.mp h
  have h1 : (1 : ℝ) ≤ r ^ 2 := by nlinarith
  have h7 : (7⁻¹ : ℝ) < 1 := by norm_num
  linarith

/-- `‖n‖⁻¹ ρⁿ ≤ ρ^{min(n,4)}` on a disc with `ρ² ≤ 1/7`. -/
theorem nat_inv_rho {ρ : ℝ} (h0 : 0 ≤ ρ) (h2 : ρ ^ 2 ≤ 7⁻¹) {n : ℕ} (hn : 1 ≤ n) :
    ‖(n : C7)‖⁻¹ * ρ ^ n ≤ ρ ^ min n 4 := by
  have hn0 : n ≠ 0 := by omega
  have eN : ‖(n : C7)‖ = ‖(n : ℚ_[7])‖ := by rw [← norm_ιQ, map_natCast]
  have hρ1 : ρ ≤ 1 := (lt_one_of_sq h0 h2).le
  obtain ⟨v, hv⟩ : ∃ v, v = padicValNat 7 n := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = min n 4 := ⟨_, rfl⟩
  have hle : 2 * v + k ≤ n := by
    rw [hv, hk]
    exact two_mul_padicValNat_le hn
  rw [eN, norm_natCast_inv n hn0, ← hv, ← hk]
  have h3 : ρ ^ n ≤ ρ ^ k * (ρ ^ 2) ^ v := by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one h0 hρ1 (by omega)
  have h4 : (ρ ^ 2) ^ v ≤ (7⁻¹ : ℝ) ^ v := pow_le_pow_left₀ (pow_nonneg h0 2) h2 v
  have h5 : (7 : ℝ) ^ v * (7⁻¹ : ℝ) ^ v = 1 := by
    rw [← mul_pow]
    norm_num
  have hk0 : 0 ≤ ρ ^ k := pow_nonneg h0 k
  have h7v : (0 : ℝ) ≤ (7 : ℝ) ^ v := by positivity
  calc (7 : ℝ) ^ v * ρ ^ n ≤ (7 : ℝ) ^ v * (ρ ^ k * (ρ ^ 2) ^ v) :=
        mul_le_mul_of_nonneg_left h3 h7v
    _ ≤ (7 : ℝ) ^ v * (ρ ^ k * (7⁻¹ : ℝ) ^ v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hk0) h7v
    _ = ρ ^ k := by
        rw [mul_comm (ρ ^ k), ← mul_assoc, h5, one_mul]

/-! ## Binomial coefficients of a small exponent -/

/-- Absorption: `‖C(f, k + 1)‖ ‖k + 1‖ ≤ ‖f‖`. -/
theorem norm_choose_succ (f : ℤ_[7]) (k : ℕ) :
    ‖ιC (Ring.choose f (k + 1))‖ * ‖((k + 1 : ℕ) : C7)‖ ≤ ‖ιC f‖ := by
  have h := congrArg ιC (choose_absorb f k)
  rw [map_mul, map_mul, map_add, map_natCast, map_one] at h
  have h' := congrArg norm h
  rw [norm_mul, norm_mul] at h'
  have e : ((k + 1 : ℕ) : C7) = (k : C7) + 1 := Nat.cast_succ k
  have i1 : ‖ιC (Ring.choose (f - 1) k)‖ ≤ 1 := by
    rw [norm_ιC]
    exact PadicInt.norm_le_one _
  rw [e, mul_comm, h']
  exact mul_le_of_le_one_right (norm_nonneg _) i1

/-- The weighted size of the coefficients of `(1 + κ s)^f`. -/
theorem norm_bs_wt (f : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h2 : ρ ^ 2 ≤ 7⁻¹) {n : ℕ} (hn : 1 ≤ n) :
    ‖bs f κ n‖ * ρ ^ n ≤ ‖ιC f‖ * ρ ^ min n 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 := norm_choose_succ f k
  have eN : ‖((k + 1 : ℕ) : C7)‖ = ‖((k + 1 : ℕ) : ℚ_[7])‖ := by rw [← norm_ιQ, map_natCast]
  have hQ0 : ((k + 1 : ℕ) : ℚ_[7]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hNpos : 0 < ‖((k + 1 : ℕ) : C7)‖ := by
    rw [eN]
    exact norm_pos_iff.mpr hQ0
  have hc : ‖ιC (Ring.choose f (k + 1))‖ ≤ ‖ιC f‖ * ‖((k + 1 : ℕ) : C7)‖⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hNpos]
    exact h1
  have hκn : ‖κ‖ ^ (k + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hκ
  have hw := nat_inv_rho h0 h2 hn
  have hρn : 0 ≤ ρ ^ (k + 1) := pow_nonneg h0 _
  have eb : ‖bs f κ (k + 1)‖ = ‖ιC (Ring.choose f (k + 1))‖ * ‖κ‖ ^ (k + 1) := by
    unfold bs
    rw [norm_mul, norm_pow]
  rw [eb]
  calc ‖ιC (Ring.choose f (k + 1))‖ * ‖κ‖ ^ (k + 1) * ρ ^ (k + 1)
      ≤ ‖ιC (Ring.choose f (k + 1))‖ * ρ ^ (k + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hκn) hρn
    _ ≤ ‖ιC f‖ * ‖((k + 1 : ℕ) : C7)‖⁻¹ * ρ ^ (k + 1) := mul_le_mul_of_nonneg_right hc hρn
    _ = ‖ιC f‖ * (‖((k + 1 : ℕ) : C7)‖⁻¹ * ρ ^ (k + 1)) := mul_assoc _ _ _
    _ ≤ ‖ιC f‖ * ρ ^ min (k + 1) 4 := mul_le_mul_of_nonneg_left hw (norm_nonneg _)

/-! ## Series with weighted small coefficients -/

/-- Constant term one, and `‖Fₙ‖ ρⁿ ≤ τ ρ^{min(n,4)}` for `n ≥ 1`. -/
def TS (τ ρ : ℝ) (F : PowerSeries O7) : Prop :=
  ((coeff 0 F : O7) : C7) = 1 ∧
    ∀ n, 1 ≤ n → ‖((coeff n F : O7) : C7)‖ * ρ ^ n ≤ τ * ρ ^ min n 4

theorem TS_Bs (f : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) {τ ρ : ℝ} (hf : ‖ιC f‖ ≤ τ) (h0 : 0 ≤ ρ)
    (h2 : ρ ^ 2 ≤ 7⁻¹) : TS τ ρ (Bs f hκ) := by
  refine ⟨?_, fun n hn => ?_⟩
  · rw [coe_coeff_Bs]
    simp only [bs, Ring.choose_zero_right, map_one, pow_zero, mul_one]
  · rw [coe_coeff_Bs]
    exact (norm_bs_wt f hκ h0 h2 hn).trans (mul_le_mul_of_nonneg_right hf (pow_nonneg h0 _))

/-- The weight is submultiplicative. -/
theorem TS.mul {τ ρ : ℝ} {F G : PowerSeries O7} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) (hF : TS τ ρ F) (hG : TS τ ρ G) : TS τ ρ (F * G) := by
  refine ⟨?_, fun n hn => ?_⟩
  · rw [cc_mul0, hF.1, hG.1, one_mul]
  · have e : ((coeff n (F * G) : O7) : C7) =
        ∑ p ∈ Finset.antidiagonal n, ((coeff p.1 F : O7) : C7) * ((coeff p.2 G : O7) : C7) := by
      rw [coeff_mul]
      exact (map_sum O7.subtype _ _).trans
        (Finset.sum_congr rfl fun p _ => map_mul O7.subtype _ _)
    obtain ⟨p, hp, hle⟩ := IsUltrametricDist.exists_norm_finset_sum_le_of_nonempty
      (⟨(0, n), by simp⟩ : (Finset.antidiagonal n).Nonempty)
      (fun p : ℕ × ℕ => ((coeff p.1 F : O7) : C7) * ((coeff p.2 G : O7) : C7))
    have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    have hle' : ‖((coeff n (F * G) : O7) : C7)‖ ≤
        ‖((coeff p.1 F : O7) : C7)‖ * ‖((coeff p.2 G : O7) : C7)‖ := by
      rw [e, ← norm_mul]
      exact hle
    have hρn : 0 ≤ ρ ^ n := pow_nonneg h0 n
    refine (mul_le_mul_of_nonneg_right hle' hρn).trans ?_
    rcases Nat.eq_zero_or_pos p.1 with hi | hi
    · have hj : p.2 = n := by omega
      rw [hi, hF.1, norm_one, one_mul, hj]
      exact hG.2 n hn
    rcases Nat.eq_zero_or_pos p.2 with hj | hj
    · have hi' : p.1 = n := by omega
      rw [hj, hG.1, norm_one, mul_one, hi']
      exact hF.2 n hn
    · have hF' := hF.2 p.1 hi
      have hG' := hG.2 p.2 hj
      have hm : min n 4 ≤ min p.1 4 + min p.2 4 := by
        rw [← hsum]
        exact min_four_add _ _
      have es : ρ ^ n = ρ ^ p.1 * ρ ^ p.2 := by rw [← hsum, pow_add]
      have ep : ρ ^ (min p.1 4 + min p.2 4) = ρ ^ min p.1 4 * ρ ^ min p.2 4 := pow_add _ _ _
      calc ‖((coeff p.1 F : O7) : C7)‖ * ‖((coeff p.2 G : O7) : C7)‖ * ρ ^ n
          = (‖((coeff p.1 F : O7) : C7)‖ * ρ ^ p.1) *
              (‖((coeff p.2 G : O7) : C7)‖ * ρ ^ p.2) := by
            rw [es]
            ring
        _ ≤ (τ * ρ ^ min p.1 4) * (τ * ρ ^ min p.2 4) :=
            mul_le_mul hF' hG' (mul_nonneg (norm_nonneg _) (pow_nonneg h0 _))
              (mul_nonneg hτ0 (pow_nonneg h0 _))
        _ = τ * τ * ρ ^ (min p.1 4 + min p.2 4) := by
            rw [ep]
            ring
        _ ≤ τ * ρ ^ min n 4 :=
            mul_le_mul (mul_le_of_le_one_left hτ0 hτ1) (pow_le_pow_of_le_one h0 h1 hm)
              (pow_nonneg h0 _) hτ0

/-! ## Multiplication by `1 + k s` -/

theorem cc_shift (k : O7) (Φ : PowerSeries O7) (m : ℕ) :
    ((coeff (m + 1) ((1 + C k * X) * Φ) : O7) : C7) =
      ((coeff (m + 1) Φ : O7) : C7) + (k : C7) * ((coeff m Φ : O7) : C7) := by
  have h : coeff (m + 1) ((1 + C k * X) * Φ) = coeff (m + 1) Φ + k * coeff m Φ := by
    have e : (1 + C k * X) * Φ = Φ + C k * (X * Φ) := by ring
    rw [e, map_add, coeff_C_mul, coeff_succ_X_mul]
  exact congrArg (fun z : O7 => (z : C7)) h

theorem cc_shift_zero (k : O7) (Φ : PowerSeries O7) :
    ((coeff 0 ((1 + C k * X) * Φ) : O7) : C7) = ((coeff 0 Φ : O7) : C7) := by
  have h : coeff 0 ((1 + C k * X) * Φ) = coeff 0 Φ := by
    have e : (1 + C k * X) * Φ = Φ + C k * (X * Φ) := by ring
    rw [e, map_add, coeff_C_mul, coeff_zero_X_mul, mul_zero, add_zero]
  exact congrArg (fun z : O7 => (z : C7)) h

/-- Pascal's rule: `(1 + κ s)^{c + 1} = (1 + κ s)(1 + κ s)^c`. -/
theorem Bs_succ (c : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) :
    Bs (c + 1) hκ = (1 + C (⟨κ, mem_O7.mpr hκ⟩ : O7) * X) * Bs c hκ := by
  refine PowerSeries.ext fun n => ?_
  apply Subtype.ext
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [cc_shift_zero, coe_coeff_Bs, coe_coeff_Bs]
    simp only [bs, Ring.choose_zero_right]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [cc_shift, coe_coeff_Bs, coe_coeff_Bs, coe_coeff_Bs]
    show bs (c + 1) κ (m + 1) = bs c κ (m + 1) + κ * bs c κ m
    unfold bs
    rw [Ring.choose_succ_succ, map_add]
    ring

/-- Coefficients of degree at least four of size `τ ρ⁴`. -/
def Tail (τ ρ : ℝ) (F : PowerSeries O7) : Prop :=
  ∀ n, 4 ≤ n → ‖((coeff n F : O7) : C7)‖ * ρ ^ n ≤ τ * ρ ^ 4

theorem tail_shift {τ ρ : ℝ} (hτ0 : 0 ≤ τ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (k : O7)
    {Φ : PowerSeries O7} (hΦ : TS τ ρ Φ) : Tail τ ρ ((1 + C k * X) * Φ) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [cc_shift]
  have hk : ‖(k : C7)‖ ≤ 1 := mem_O7.mp k.2
  have a1 := hΦ.2 (m + 1) (by omega)
  have a2 := hΦ.2 m (by omega)
  have e1 : min (m + 1) 4 = 4 := min_eq_right (by omega)
  have e2 : 3 ≤ min m 4 := le_min (by omega) (by norm_num)
  rw [e1] at a1
  have hρ : 0 ≤ ρ ^ (m + 1) := pow_nonneg h0 _
  have ep : ρ ^ (m + 1) = ρ ^ m * ρ := pow_succ ρ m
  have eq4 : ρ ^ (min m 4 + 1) = ρ ^ min m 4 * ρ := pow_succ ρ (min m 4)
  have b2 : ‖(k : C7) * ((coeff m Φ : O7) : C7)‖ * ρ ^ (m + 1) ≤ τ * ρ ^ 4 := by
    rw [norm_mul, ep]
    calc ‖(k : C7)‖ * ‖((coeff m Φ : O7) : C7)‖ * (ρ ^ m * ρ)
        = ‖(k : C7)‖ * ((‖((coeff m Φ : O7) : C7)‖ * ρ ^ m) * ρ) := by ring
      _ ≤ 1 * ((τ * ρ ^ min m 4) * ρ) :=
          mul_le_mul hk (mul_le_mul_of_nonneg_right a2 h0)
            (mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg h0 _)) h0) zero_le_one
      _ = τ * ρ ^ (min m 4 + 1) := by
          rw [eq4]
          ring
      _ ≤ τ * ρ ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1 (by omega)) hτ0
  rcases le_max_iff.mp (C7.isNonarchimedean ((coeff (m + 1) Φ : O7) : C7)
      ((k : C7) * ((coeff m Φ : O7) : C7))) with h | h
  · exact (mul_le_mul_of_nonneg_right h hρ).trans a1
  · exact (mul_le_mul_of_nonneg_right h hρ).trans b2

/-- **The tail of `G`.** If the exponents are `1 + f₁, e₂, e₃, 1 + f₄` with
`f₁, e₂, e₃, f₄` of norm at most `τ`, every coefficient of degree `n ≥ 4` has
`‖Gₙ‖ ρⁿ ≤ τ ρ⁴`. -/
theorem tail_G {τ ρ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (h0 : 0 ≤ ρ) (h2 : ρ ^ 2 ≤ 7⁻¹)
    (f1 e2 e3 f4 : ℤ_[7]) (n1 : ‖ιC f1‖ ≤ τ) (n2 : ‖ιC e2‖ ≤ τ) (n3 : ‖ιC e3‖ ≤ τ)
    (n4 : ‖ιC f4‖ ≤ τ) {κ : C7} (hκ : ‖κ‖ ≤ 1) (YO : O7) :
    Tail τ ρ (Gser (f1 + 1) e2 e3 (f4 + 1) hκ YO) := by
  have h1 : ρ ≤ 1 := (lt_one_of_sq h0 h2).le
  have t1 : Tail τ ρ (Bs (f1 + 1) hκ * Bs e2 i_one) := by
    rw [Bs_succ f1 hκ, mul_assoc]
    exact tail_shift hτ0 h0 h1 _
      (TS.mul hτ0 hτ1 h0 h1 (TS_Bs f1 hκ n1 h0 h2) (TS_Bs e2 i_one n2 h0 h2))
  have t2 : Tail τ ρ (Bs e3 hκ * Bs (f4 + 1) i_one) := by
    rw [Bs_succ f4 i_one, mul_left_comm]
    exact tail_shift hτ0 h0 h1 _
      (TS.mul hτ0 hτ1 h0 h1 (TS_Bs e3 hκ n3 h0 h2) (TS_Bs f4 i_one n4 h0 h2))
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have a1 := t1 n hn
  have a2 := t2 n hn
  rw [coe_coeff_G_pos (f1 + 1) e2 e3 (f4 + 1) hκ YO hn0]
  obtain ⟨A, hA⟩ : ∃ A : C7, A = ((coeff n (Bs (f1 + 1) hκ * Bs e2 i_one) : O7) : C7) :=
    ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : C7, B = ((coeff n (Bs e3 hκ * Bs (f4 + 1) i_one) : O7) : C7) :=
    ⟨_, rfl⟩
  rw [← hA] at a1 ⊢
  rw [← hB] at a2 ⊢
  have hY : ‖(YO : C7)‖ ≤ 1 := mem_O7.mp YO.2
  have hρ : 0 ≤ ρ ^ n := pow_nonneg h0 n
  have e : 0 - (YO : C7) * (A - 0) - B = -((YO : C7) * A) + -B := by ring
  rw [e]
  rcases le_max_iff.mp (C7.isNonarchimedean (-((YO : C7) * A)) (-B)) with h | h
  · rw [norm_neg, norm_mul] at h
    refine (mul_le_mul_of_nonneg_right h hρ).trans ?_
    calc ‖(YO : C7)‖ * ‖A‖ * ρ ^ n = ‖(YO : C7)‖ * (‖A‖ * ρ ^ n) := mul_assoc _ _ _
      _ ≤ 1 * (τ * ρ ^ 4) := mul_le_mul hY a1 (mul_nonneg (norm_nonneg _) hρ) zero_le_one
      _ = τ * ρ ^ 4 := one_mul _
  · rw [norm_neg] at h
    exact (mul_le_mul_of_nonneg_right h hρ).trans a2

/-! ## Strassmann with a dominant cubic term -/

/-- If on every disc of radius `ρ`, `ρ² ≤ 1/7`, the terms of degree at least four are smaller
than the cubic one, there are at most three zeros with `‖t‖² ≤ 1/7`. -/
theorem card_le_three_wt (a : ℕ → C7) (ha1 : ∀ n, ‖a n‖ ≤ 1) (ha0 : a 0 = 0)
    (hbig : ∀ n, 4 ≤ n → ∀ ρ : ℝ, 0 < ρ → ρ ^ 2 ≤ 7⁻¹ → ‖a n‖ * ρ ^ n < ‖a 3‖ * ρ ^ 3)
    (T : Finset C7) (hT : ∀ t ∈ T, ‖t‖ ^ 2 ≤ 7⁻¹ ∧ StrassmannC.ev a t = 0) : T.card ≤ 3 := by
  classical
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · rw [hTe, Finset.card_empty]
    norm_num
  obtain ⟨c, hcT, hcmax⟩ := Finset.exists_max_image T (fun t => ‖t‖) hTne
  by_cases hc0 : c = 0
  · have hsub : ∀ t ∈ T, t = 0 := fun t ht => by
      have := hcmax t ht
      rw [hc0, norm_zero] at this
      exact norm_le_zero_iff.mp this
    have : T.card ≤ 1 := Finset.card_le_one.mpr fun s hs t ht => by rw [hsub s hs, hsub t ht]
    omega
  have hc2 : ‖c‖ ^ 2 ≤ 7⁻¹ := (hT c hcT).1
  have hc1 : ‖c‖ < 1 := lt_one_of_sq (norm_nonneg _) hc2
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hnull : StrassmannC.Null fun n => a n * c ^ n := by
    refine StrassmannC.Null.of_le (c := fun n => c ^ n) ?_ fun n => ?_
    · show Filter.Tendsto (fun n => ‖c ^ n‖) Filter.atTop (nhds 0)
      simp only [norm_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hc1
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha1 n)
  have hS : ∀ x ∈ T, ‖x‖ ≤ ‖c‖ ∧ StrassmannC.ev a x = 0 := fun x hx => ⟨hcmax x hx, (hT x hx).2⟩
  have hbig' : ∀ n, 4 ≤ n → ‖a n‖ * ‖c‖ ^ n < ‖a 3‖ * ‖c‖ ^ 3 := fun n hn =>
    hbig n hn ‖c‖ hcpos hc2
  by_cases h3 : ‖a 1‖ * ‖c‖ ≤ ‖a 3‖ * ‖c‖ ^ 3 ∧ ‖a 2‖ * ‖c‖ ^ 2 ≤ ‖a 3‖ * ‖c‖ ^ 3
  · -- the cubic term is the last largest one
    refine card_zeros_C7_le a hc0 hnull 3 (fun n => ?_) (fun n hn => ?_) T hS
    · match n with
      | 0 => rw [ha0, norm_zero, zero_mul]; positivity
      | 1 => rw [pow_one]; exact h3.1
      | 2 => exact h3.2
      | 3 => exact le_rfl
      | n + 4 => exact (hbig' (n + 4) (by omega)).le
    · exact hbig' n (by omega)
  · by_cases h2 : ‖a 1‖ * ‖c‖ ≤ ‖a 2‖ * ‖c‖ ^ 2
    · -- the quadratic term
      have h32 : ‖a 3‖ * ‖c‖ ^ 3 < ‖a 2‖ * ‖c‖ ^ 2 := by
        by_contra hge
        have hge' := not_lt.mp hge
        exact h3 ⟨h2.trans hge', hge'⟩
      refine (card_zeros_C7_le a hc0 hnull 2 (fun n => ?_) (fun n hn => ?_) T hS).trans
        (by norm_num)
      · match n with
        | 0 => rw [ha0, norm_zero, zero_mul]; positivity
        | 1 => rw [pow_one]; exact h2
        | 2 => exact le_rfl
        | 3 => exact h32.le
        | n + 4 => exact ((hbig' (n + 4) (by omega)).trans h32).le
      · match n, hn with
        | 0, h => exact absurd h (by norm_num)
        | 1, h => exact absurd h (by norm_num)
        | 2, h => exact absurd h (by norm_num)
        | 3, _ => exact h32
        | n + 4, _ => exact (hbig' (n + 4) (by omega)).trans h32
    · -- the linear term
      have h2' : ‖a 2‖ * ‖c‖ ^ 2 < ‖a 1‖ * ‖c‖ := not_le.mp h2
      have h31 : ‖a 3‖ * ‖c‖ ^ 3 < ‖a 1‖ * ‖c‖ := by
        by_contra hge
        have hge' := not_lt.mp hge
        exact h3 ⟨hge', (h2'.trans_le hge').le⟩
      have hc1' : ‖a 1‖ * ‖c‖ ^ 1 = ‖a 1‖ * ‖c‖ := by rw [pow_one]
      refine (card_zeros_C7_le a hc0 hnull 1 (fun n => ?_) (fun n hn => ?_) T hS).trans
        (by norm_num)
      · rw [hc1']
        match n with
        | 0 => rw [ha0, norm_zero, zero_mul]; positivity
        | 1 => rw [pow_one]
        | 2 => exact h2'.le
        | 3 => exact h31.le
        | n + 4 => exact ((hbig' (n + 4) (by omega)).trans h31).le
      · rw [hc1']
        match n, hn with
        | 0, h => exact absurd h (by norm_num)
        | 1, h => exact absurd h (by norm_num)
        | 2, _ => exact h2'
        | 3, _ => exact h31
        | n + 4, _ => exact (hbig' (n + 4) (by omega)).trans h31

/-! ## Congruences modulo the maximal ideal -/

/-- `x` and `y` are integral and congruent modulo the maximal ideal. -/
def Cg (x y : C7) : Prop := ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ‖x - y‖ < 1

theorem Cg.rfl' {x : C7} (hx : ‖x‖ ≤ 1) : Cg x x := by
  refine ⟨hx, hx, ?_⟩
  rw [sub_self, norm_zero]
  exact zero_lt_one

theorem Cg.small {x : C7} (hx : ‖x‖ < 1) : Cg x 0 := by
  refine ⟨hx.le, ?_, ?_⟩
  · rw [norm_zero]
    exact zero_le_one
  · rw [sub_zero]
    exact hx

theorem Cg.add {x x' y y' : C7} (h : Cg x x') (k : Cg y y') : Cg (x + y) (x' + y') := by
  refine ⟨nle_add h.1 k.1, nle_add h.2.1 k.2.1, ?_⟩
  have e : x + y - (x' + y') = (x - x') + (y - y') := by ring
  rw [e]
  exact nlt_add h.2.2 k.2.2

theorem Cg.neg {x x' : C7} (h : Cg x x') : Cg (-x) (-x') := by
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_neg]
    exact h.1
  · rw [norm_neg]
    exact h.2.1
  · have e : -x - -x' = -(x - x') := by ring
    rw [e, norm_neg]
    exact h.2.2

theorem Cg.sub {x x' y y' : C7} (h : Cg x x') (k : Cg y y') : Cg (x - y) (x' - y') := by
  have h1 := h.add k.neg
  rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h1
  exact h1

theorem Cg.mul {x x' y y' : C7} (h : Cg x x') (k : Cg y y') : Cg (x * y) (x' * y') := by
  refine ⟨i_mul h.1 k.1, i_mul h.2.1 k.2.1, ?_⟩
  have e : x * y - x' * y' = x * (y - y') + (x - x') * y' := by ring
  rw [e]
  refine nlt_add ?_ ?_
  · rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h.1) k.2.2
  · rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) k.2.1) h.2.2

theorem Cg.pow {x x' : C7} (h : Cg x x') (n : ℕ) : Cg (x ^ n) (x' ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Cg.rfl' i_one
  | succ n ih =>
    rw [pow_succ x n, pow_succ x' n]
    exact ih.mul h

/-- Congruent to zero: small. -/
theorem Cg.lt_of_eq {x y : C7} (h : Cg x y) (hy : y = 0) : ‖x‖ < 1 := by
  have h1 := h.2.2
  rw [hy, sub_zero] at h1
  exact h1

/-- Congruent to a unit: a unit. -/
theorem Cg.unit_of_eq {x y u : C7} (h : Cg x y) (hy : y = u) (hu : ‖u‖ = 1) : ‖x‖ = 1 := by
  have h1 := h.2.2
  rw [hy] at h1
  have h2 : ‖x - u‖ < ‖u‖ := by
    rw [hu]
    exact h1
  have e : x = u + (x - u) := by ring
  have h3 : ‖u + (x - u)‖ = ‖u‖ := nadd_of_lt h2
  rw [e, h3, hu]

/-! ## The determinant and the cubic at a deep point -/

/-- **The cubic at a deep point**: `‖q(h)‖ < ‖t‖` and `‖q'(h)‖ = ‖t‖`, for
`a = t(z² + ε)`, `b = 1 + tz`, `d = t`, `h = a + z + w` with `w` small. -/
theorem cubic_deep {t z ε w a b h : C7} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hz : ‖z‖ = 1)
    (hz1 : ‖1 + z‖ = 1) (hε : ‖ε‖ < 1) (hw : ‖w‖ < 1) (ha : a = t * (z ^ 2 + ε))
    (hb : b = 1 + t * z) (hh : h = a + (z + w)) :
    ‖qcub a b t h‖ < ‖t‖ ∧ ‖dqcub a b t h‖ = ‖t‖ := by
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have cT : Cg t 0 := Cg.small ht
  have cE : Cg ε 0 := Cg.small hε
  have cZ : Cg z z := Cg.rfl' hz.le
  have c1 : Cg (1 : C7) 1 := Cg.rfl' i_one
  have c2 : Cg (2 : C7) 2 := Cg.rfl' n2
  have c3 : Cg (3 : C7) 3 := Cg.rfl' n3
  have cA : Cg a 0 := by
    have h1 := cT.mul ((cZ.pow 2).add cE)
    rw [← ha, zero_mul] at h1
    exact h1
  have cB : Cg b 1 := by
    have h1 := c1.add (cT.mul cZ)
    rw [← hb, zero_mul, add_zero] at h1
    exact h1
  have cH : Cg h z := by
    have h1 := cA.add (cZ.add (Cg.small hw))
    rw [← hh, add_zero, zero_add] at h1
    exact h1
  have u3 : ‖(3 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 3) (by decide)
  -- the cubic
  have eqc : qcub a b t h = t * ((t - 1) * h ^ 3 - b ^ 2 * (z + 2) * h ^ 2 +
      b ^ 3 * (2 * (z ^ 2 + ε) + z) * h - b ^ 3 * (z ^ 2 + ε) * (a - 1)) := by
    unfold qcub
    rw [ha, hb]
    ring
  have sq : ‖(t - 1) * h ^ 3 - b ^ 2 * (z + 2) * h ^ 2 +
      b ^ 3 * (2 * (z ^ 2 + ε) + z) * h - b ^ 3 * (z ^ 2 + ε) * (a - 1)‖ < 1 :=
    Cg.lt_of_eq
      (((((cT.sub c1).mul (cH.pow 3)).sub
            (((cB.pow 2).mul (cZ.add c2)).mul (cH.pow 2))).add
          (((cB.pow 3).mul ((c2.mul ((cZ.pow 2).add cE)).add cZ)).mul cH)).sub
        (((cB.pow 3).mul ((cZ.pow 2).add cE)).mul (cA.sub c1))) (by ring)
  -- the derivative
  have edq : dqcub a b t h = t * (3 * (t - 1) * h ^ 2 - 2 * (b ^ 2 * (z + 2)) * h +
      b ^ 3 * (2 * (z ^ 2 + ε) + z)) := by
    unfold dqcub
    rw [ha, hb]
    ring
  have nu : ‖-(3 * z * (1 + z))‖ = 1 := by
    rw [norm_neg, norm_mul, norm_mul, u3, hz, hz1, one_mul, one_mul]
  have sdq : ‖3 * (t - 1) * h ^ 2 - 2 * (b ^ 2 * (z + 2)) * h +
      b ^ 3 * (2 * (z ^ 2 + ε) + z)‖ = 1 :=
    Cg.unit_of_eq
      ((((c3.mul (cT.sub c1)).mul (cH.pow 2)).sub
          ((c2.mul ((cB.pow 2).mul (cZ.add c2))).mul cH)).add
        ((cB.pow 3).mul ((c2.mul ((cZ.pow 2).add cE)).add cZ))) (by ring) nu
  refine ⟨?_, ?_⟩
  · rw [eqc, norm_mul]
    exact mul_lt_of_lt_one_right htpos sq
  · rw [edq, norm_mul, sdq, mul_one]

/-- **The determinant at a deep point**: `‖D‖ < ‖t‖`. -/
theorem det_deep {t z ε w X Y a b : C7} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hz : ‖z‖ = 1)
    (hε : ‖ε‖ < 1) (hw : ‖w‖ < 1) (hY : ‖Y‖ ≤ 1) (hXY : ‖X * Y - 1‖ < ‖t‖)
    (ha : a = t * (z ^ 2 + ε)) (hb : b = 1 + t * z) (hX : X = z + w) :
    ‖hessDet a b t X Y‖ < ‖t‖ := by
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have e : hessDet a b t X Y =
      (X * Y - 1) + t * (z * ((X * Y - 1) - w * Y) + w + ε * Y + t * ε) := by
    unfold hessDet
    rw [ha, hb, hX]
    ring
  have s1 : ‖X * Y - 1‖ < 1 := hXY.trans ht
  have s2 : ‖z * ((X * Y - 1) - w * Y) + w + ε * Y + t * ε‖ < 1 := by
    refine nlt_add (nlt_add (nlt_add ?_ hw) ?_) ?_
    · rw [norm_mul, hz, one_mul, sub_eq_add_neg]
      refine nlt_add s1 ?_
      rw [norm_neg, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hY) hw
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hY) hε
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.le) hε
  rw [e]
  refine nlt_add hXY ?_
  rw [norm_mul]
  exact mul_lt_of_lt_one_right htpos s2

/-! ## The count -/

set_option maxHeartbeats 1600000 in
/-- **The deep count, in one residue disc.** `S` is a finite set of solutions in the disc
`‖x - x₀‖² ≤ 1/7` around one of them, at which `‖D‖ < ‖t‖`, `‖q(h)‖ < ‖t‖` and
`‖q'(h)‖ = ‖t‖`; the entries `a, b - 1, d` have norm at most `‖t‖ < 1`. Then `|S| ≤ 3`. -/
theorem deep_core {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (hβ : ‖(β : C7)‖ = 1)
    {a b d t : C7} (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    (ht0 : t ≠ 0) (ht1 : ‖t‖ < 1)
    (sa : ‖a‖ ≤ ‖t‖) (sb : ‖b - 1‖ ≤ ‖t‖) (sd : ‖d‖ ≤ ‖t‖)
    (S : Finset (C7 × C7)) (x0 y0 : C7) (hp0 : (x0, y0) ∈ S)
    (hS : ∀ p ∈ S, ‖p.1‖ = 1 ∧ ‖1 - p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
      (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1 - x0‖ ^ 2 ≤ 7⁻¹ ∧ ‖p.2 - y0‖ < 1)
    {X Y : C7} (hXx : X * (1 - x0) = x0) (hYy : Y * (1 - y0) = y0)
    (hD : ‖hessDet a b d X Y‖ < ‖t‖)
    (hq : ‖qcub a b d (a + X)‖ < ‖t‖) (hdq : ‖dqcub a b d (a + X)‖ = ‖t‖) :
    S.card ≤ 3 := by
  classical
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have hD1 : ‖hessDet a b d X Y‖ < 1 := hD.trans ht1
  have sq_lt : ∀ r : ℝ, 0 ≤ r → r ^ 2 ≤ 7⁻¹ → r < 1 := fun r hr h2 => lt_one_of_sq hr h2
  obtain ⟨nx0, n1x0, ny0, n1y0, E10, E20, -, -⟩ := hS (x0, y0) hp0
  simp only at nx0 n1x0 ny0 n1y0 E10 E20
  have hx00 : x0 ≠ 0 := fun h => by rw [h, norm_zero] at nx0; exact zero_ne_one nx0
  have hy00 : y0 ≠ 0 := fun h => by rw [h, norm_zero] at ny0; exact zero_ne_one ny0
  have h1x00 : 1 - x0 ≠ 0 := fun h => by rw [h, norm_zero] at n1x0; exact zero_ne_one n1x0
  have h1y00 : 1 - y0 ≠ 0 := fun h => by rw [h, norm_zero] at n1y0; exact zero_ne_one n1y0
  -- norms
  have nm : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one hm
  have hm0 : (m : C7) ≠ 0 := fun h => by rw [h, norm_zero] at nm; exact zero_ne_one nm
  have na : ‖a‖ ≤ 1 := by
    have e := congrArg norm ha
    rw [norm_mul, nm, mul_one] at e
    rw [e]
    exact norm_int_le α
  have nb : ‖b‖ = 1 := by
    have e := congrArg norm hb
    rw [norm_mul, nm, mul_one] at e
    rw [e]
    exact hβ
  have nd : ‖d‖ ≤ 1 := by
    have e := congrArg norm hd
    rw [norm_mul, nm, mul_one] at e
    rw [e]
    exact norm_int_le δ
  have nX : ‖X‖ = 1 := by
    have e := congrArg norm hXx
    rwa [norm_mul, n1x0, mul_one, nx0] at e
  have nY : ‖Y‖ = 1 := by
    have e := congrArg norm hYy
    rwa [norm_mul, n1y0, mul_one, ny0] at e
  have n1X : ‖1 + X‖ = 1 := by
    have e1 : (1 + X) * (1 - x0) = 1 := by linear_combination hXx
    have e := congrArg norm e1
    rwa [norm_mul, n1x0, mul_one, norm_one] at e
  have ih : ‖a + X‖ ≤ 1 := i_add na nX.le
  have idY : ‖d + Y‖ ≤ 1 := i_add nd nY.le
  have nh : ‖a + X‖ = 1 := by
    have hprod : ‖(a + X) * (d + Y)‖ = 1 := by
      have e : (a + X) * (d + Y) = b ^ 2 + hessDet a b d X Y := by
        unfold hessDet
        ring
      have hlt : ‖hessDet a b d X Y‖ < ‖b ^ 2‖ := by
        rw [norm_pow, nb, one_pow]
        exact hD1
      rw [e, ultra_norm_add_of_lt hlt, norm_pow, nb, one_pow]
    rw [norm_mul] at hprod
    by_contra hne
    have hlt : ‖a + X‖ < 1 := lt_of_le_of_ne ih hne
    have h1 : ‖a + X‖ * ‖d + Y‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) idY) hlt
    rw [hprod] at h1
    exact lt_irrefl _ h1
  have u2 : ‖(2 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 2) (by decide)
  have u6 : ‖(6 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 6) (by decide)
  -- the exponents in `ℤ₇`
  have hmZ : ‖(m : ℤ_[7])‖ = 1 := by
    rw [← norm_ιC, map_natCast]
    exact nm
  have hβZ : ‖(β : ℤ_[7])‖ = 1 := by
    rw [← norm_ιC, map_intCast]
    exact hβ
  obtain ⟨mi, hmi⟩ := (PadicInt.isUnit_iff.mpr hmZ).exists_right_inv
  obtain ⟨βi, hβi⟩ := (PadicInt.isUnit_iff.mpr hβZ).exists_right_inv
  obtain ⟨e1, e2, e3, e4, r1, r2, r3, r4⟩ : ∃ e1 e2 e3 e4 : ℤ_[7],
      (β : ℤ_[7]) * e1 = (m : ℤ_[7]) ∧ (β : ℤ_[7]) * e2 = -(α : ℤ_[7]) ∧
        (m : ℤ_[7]) * e3 = (δ : ℤ_[7]) * e1 ∧
          (m : ℤ_[7]) * e4 = (β : ℤ_[7]) + (δ : ℤ_[7]) * e2 := by
    refine ⟨(m : ℤ_[7]) * βi, -(α : ℤ_[7]) * βi, (δ : ℤ_[7]) * βi,
      ((β : ℤ_[7]) * β - α * δ) * βi * mi, ?_, ?_, ?_, ?_⟩
    · linear_combination (m : ℤ_[7]) * hβi
    · linear_combination (-(α : ℤ_[7])) * hβi
    · ring
    · linear_combination (((β : ℤ_[7]) * β - α * δ) * βi) * hmi + (β : ℤ_[7]) * hβi
  -- the exponents in `ℂ₇`
  have R1 : (β : C7) * ιC e1 = (m : C7) := by
    have h := congrArg ιC r1
    simpa only [map_mul, map_intCast, map_natCast] using h
  have R2 : (β : C7) * ιC e2 = -(α : C7) := by
    have h := congrArg ιC r2
    simpa only [map_mul, map_neg, map_intCast] using h
  have R3 : (m : C7) * ιC e3 = (δ : C7) * ιC e1 := by
    have h := congrArg ιC r3
    simpa only [map_mul, map_intCast, map_natCast] using h
  have R4 : (m : C7) * ιC e4 = (β : C7) + (δ : C7) * ιC e2 := by
    have h := congrArg ιC r4
    simpa only [map_mul, map_add, map_intCast, map_natCast] using h
  have hE1 : b * ιC e1 = 1 := by
    have h : (b * ιC e1 - 1) * (m : C7) = 0 := by linear_combination ιC e1 * hb + R1
    have h' := (mul_eq_zero.mp h).resolve_right hm0
    linear_combination h'
  have hE2 : b * ιC e2 = -a := by
    have h : (b * ιC e2 + a) * (m : C7) = 0 := by linear_combination ιC e2 * hb + R2 + ha
    have h' := (mul_eq_zero.mp h).resolve_right hm0
    linear_combination h'
  have hE3 : b * ιC e3 = d := by
    have h : (b * ιC e3 - d) * (m : C7) = 0 := by
      linear_combination b * R3 + (-(b * ιC e1)) * hd + (d * (m : C7)) * hE1
    have h' := (mul_eq_zero.mp h).resolve_right hm0
    linear_combination h'
  have hE4 : b * ιC e4 = b ^ 2 - a * d := by
    have h : (b * ιC e4 - (b ^ 2 - a * d)) * (m : C7) = 0 := by
      linear_combination b * R4 + (-b) * hb + (δ : C7) * hE2 + a * hd
    have h' := (mul_eq_zero.mp h).resolve_right hm0
    linear_combination h'
  obtain ⟨cA1, cA2, cA3⟩ := choose_vals e1
  obtain ⟨cB1, cB2, cB3⟩ := choose_vals e2
  obtain ⟨cC1, cC2, cC3⟩ := choose_vals e3
  obtain ⟨cD1, cD2, cD3⟩ := choose_vals e4
  obtain ⟨sA1, sA2, sA3⟩ := scaled_choose hE1 cA1 cA2 cA3
  obtain ⟨sB1, sB2, sB3⟩ := scaled_choose hE2 cB1 cB2 cB3
  obtain ⟨sC1, sC2, sC3⟩ := scaled_choose hE3 cC1 cC2 cC3
  obtain ⟨sD1, sD2, sD3⟩ := scaled_choose hE4 cD1 cD2 cD3
  -- the series
  have hκ : ‖-X‖ ≤ 1 := by
    rw [norm_neg]
    exact nX.le
  obtain ⟨YO, hYO⟩ : ∃ YO : O7, (YO : C7) = Y := ⟨⟨Y, mem_O7.mpr nY.le⟩, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : PowerSeries O7, G = Gser e1 e2 e3 e4 hκ YO := ⟨_, rfl⟩
  obtain ⟨p0, p2, p3⟩ := coeff_prod e1 e2 hκ
  obtain ⟨q0, q2, q3⟩ := coeff_prod e3 e4 hκ
  have iP : ∀ n, ‖((coeff n (Bs e1 hκ * Bs e2 i_one) : O7) : C7)‖ ≤ 1 := fun n =>
    mem_O7.mp (coeff n (Bs e1 hκ * Bs e2 i_one)).2
  have ha1 : ∀ n, ‖((coeff n G : O7) : C7)‖ ≤ 1 := fun n => mem_O7.mp (coeff n G).2
  have g0 : ((coeff 0 G : O7) : C7) = 0 := by
    rw [hG, coe_coeff_G_zero, p0, q0]
    ring
  -- a point gives a zero of the series, and is determined by it
  have key : ∀ (sO ξ : O7) (hs : ‖(sO : C7)‖ < 1) (hξ : ‖(ξ : C7)‖ < 1),
      (ξ : C7) = -(X * (sO : C7)) → ∀ p ∈ S, (sO : C7) = (p.1 - x0) / x0 →
        ((evO sO hs G : O7) : C7) = 0 ∧ p.2 = y0 * (cbr e1 hξ * cbr e2 hs) := by
    intro sO ξ hs hξ eξ p hp es
    obtain ⟨nx, n1x, ny, n1y, E1, E2, cx, cy⟩ := hS p hp
    obtain ⟨t, ht⟩ : ∃ t : C7, t = (p.2 - y0) / y0 := ⟨_, rfl⟩
    have hsx : (sO : C7) * x0 = p.1 - x0 := by
      rw [es]
      exact div_mul_cancel₀ _ hx00
    have hty : t * y0 = p.2 - y0 := by
      rw [ht]
      exact div_mul_cancel₀ _ hy00
    have nt : ‖t‖ < 1 := by
      rw [ht, norm_div, ny0, div_one]
      exact cy
    have ex' : p.1 = x0 * (1 + (sO : C7)) := by linear_combination (-1 : C7) * hsx
    have ey' : p.2 = y0 * (1 + t) := by linear_combination (-1 : C7) * hty
    have e1x : 1 - p.1 = (1 - x0) * (1 + -(X * (sO : C7))) := by
      linear_combination hsx + (sO : C7) * hXx
    have e1y : 1 - p.2 = (1 - y0) * (1 + -(Y * t)) := by linear_combination hty + t * hYy
    have k1 : (1 + -(X * (sO : C7))) ^ m = (1 + (sO : C7)) ^ α * (1 + t) ^ β := by
      have h : (1 - x0) ^ m * (1 + -(X * (sO : C7))) ^ m =
          (1 - x0) ^ m * ((1 + (sO : C7)) ^ α * (1 + t) ^ β) := by
        calc (1 - x0) ^ m * (1 + -(X * (sO : C7))) ^ m = (1 - p.1) ^ m := by rw [e1x, mul_pow]
          _ = (x0 * (1 + (sO : C7))) ^ α * (y0 * (1 + t)) ^ β := by rw [E1, ← ex', ← ey']
          _ = x0 ^ α * (1 + (sO : C7)) ^ α * (y0 ^ β * (1 + t) ^ β) := by
            rw [mul_zpow, mul_zpow]
          _ = x0 ^ α * y0 ^ β * ((1 + (sO : C7)) ^ α * (1 + t) ^ β) := mul_mul_mul_comm _ _ _ _
          _ = (1 - x0) ^ m * ((1 + (sO : C7)) ^ α * (1 + t) ^ β) := by rw [E10]
      exact mul_left_cancel₀ (pow_ne_zero m h1x00) h
    have k2 : (1 + -(Y * t)) ^ m = (1 + t) ^ δ * (1 + (sO : C7)) ^ β := by
      have h : (1 - y0) ^ m * (1 + -(Y * t)) ^ m =
          (1 - y0) ^ m * ((1 + t) ^ δ * (1 + (sO : C7)) ^ β) := by
        calc (1 - y0) ^ m * (1 + -(Y * t)) ^ m = (1 - p.2) ^ m := by rw [e1y, mul_pow]
          _ = (x0 * (1 + (sO : C7))) ^ β * (y0 * (1 + t)) ^ δ := by rw [E2, ← ex', ← ey']
          _ = x0 ^ β * (1 + (sO : C7)) ^ β * (y0 ^ δ * (1 + t) ^ δ) := by
            rw [mul_zpow, mul_zpow]
          _ = x0 ^ β * y0 ^ δ * ((1 + (sO : C7)) ^ β * (1 + t) ^ δ) := mul_mul_mul_comm _ _ _ _
          _ = x0 ^ β * y0 ^ δ * ((1 + t) ^ δ * (1 + (sO : C7)) ^ β) := by
            rw [mul_comm ((1 + (sO : C7)) ^ β) ((1 + t) ^ δ)]
          _ = (1 - y0) ^ m * ((1 + t) ^ δ * (1 + (sO : C7)) ^ β) := by rw [E20]
      exact mul_left_cancel₀ (pow_ne_zero m h1y00) h
    rw [← eξ] at k1
    obtain ⟨q1, q2'⟩ := soft_eq hm hβ r1 r2 r3 r4 hξ hs nY.le nt k1 k2
    have eκ : (ξ : C7) = -X * (sO : C7) := by rw [eξ, neg_mul]
    have hv := coe_evO_Gser e1 e2 e3 e4 hκ YO hs hξ eκ
    rw [← hG, ← q1, ← q2', hYO] at hv
    refine ⟨?_, ?_⟩
    · rw [hv]
      ring
    · rw [← q1]
      exact ey'
  -- the zeros
  obtain ⟨T, hTdef⟩ : ∃ T : Finset C7, T = S.image fun p : C7 × C7 => (p.1 - x0) / x0 :=
    ⟨_, rfl⟩
  have sq_of : ∀ p ∈ S, ‖(p.1 - x0) / x0‖ ^ 2 ≤ 7⁻¹ := by
    intro p hp
    rw [norm_div, nx0, div_one]
    exact (hS p hp).2.2.2.2.2.2.1
  have small_of : ∀ p ∈ S, ‖(p.1 - x0) / x0‖ < 1 := fun p hp =>
    sq_lt _ (norm_nonneg _) (sq_of p hp)
  have hT : ∀ u ∈ T, ‖u‖ ^ 2 ≤ 7⁻¹ ∧
      StrassmannC.ev (fun n => ((coeff n G : O7) : C7)) u = 0 := by
    intro u hu
    rw [hTdef] at hu
    obtain ⟨p, hp, hpu0⟩ := Finset.mem_image.mp hu
    have hpu : (p.1 - x0) / x0 = u := hpu0
    have hlt : ‖u‖ < 1 := by
      rw [← hpu]
      exact small_of p hp
    obtain ⟨sO, hsO⟩ : ∃ sO : O7, (sO : C7) = u := ⟨⟨u, mem_O7.mpr hlt.le⟩, rfl⟩
    have hs : ‖(sO : C7)‖ < 1 := by
      rw [hsO]
      exact hlt
    have hξlt : ‖-(X * (sO : C7))‖ < 1 := by
      rw [norm_neg, norm_mul, nX, one_mul]
      exact hs
    obtain ⟨ξ, hξe⟩ : ∃ ξ : O7, (ξ : C7) = -(X * (sO : C7)) :=
      ⟨⟨-(X * (sO : C7)), mem_O7.mpr hξlt.le⟩, rfl⟩
    have hξ : ‖(ξ : C7)‖ < 1 := by
      rw [hξe]
      exact hξlt
    obtain ⟨h0, -⟩ := key sO ξ hs hξ hξe p hp (hsO.trans hpu.symm)
    have hsq : ‖u‖ ^ 2 ≤ 7⁻¹ := by
      rw [← hpu]
      exact sq_of p hp
    refine ⟨hsq, ?_⟩
    rw [← hsO, ← coe_evO_eq_ev G hs]
    exact h0
  have hinj : Set.InjOn (fun p : C7 × C7 => (p.1 - x0) / x0) (S : Set (C7 × C7)) := by
    intro p hp p' hp' hpp
    have hpS : p ∈ S := Finset.mem_coe.mp hp
    have hpS' : p' ∈ S := Finset.mem_coe.mp hp'
    have hpp' : (p.1 - x0) / x0 = (p'.1 - x0) / x0 := hpp
    have hlt : ‖(p.1 - x0) / x0‖ < 1 := small_of p hpS
    obtain ⟨sO, hsO⟩ : ∃ sO : O7, (sO : C7) = (p.1 - x0) / x0 :=
      ⟨⟨(p.1 - x0) / x0, mem_O7.mpr hlt.le⟩, rfl⟩
    have hs : ‖(sO : C7)‖ < 1 := by
      rw [hsO]
      exact hlt
    have hξlt : ‖-(X * (sO : C7))‖ < 1 := by
      rw [norm_neg, norm_mul, nX, one_mul]
      exact hs
    obtain ⟨ξ, hξe⟩ : ∃ ξ : O7, (ξ : C7) = -(X * (sO : C7)) :=
      ⟨⟨-(X * (sO : C7)), mem_O7.mpr hξlt.le⟩, rfl⟩
    have hξ : ‖(ξ : C7)‖ < 1 := by
      rw [hξe]
      exact hξlt
    obtain ⟨-, h2⟩ := key sO ξ hs hξ hξe p hpS hsO
    obtain ⟨-, h2'⟩ := key sO ξ hs hξ hξe p' hpS' (hsO.trans hpp')
    have h1 : p.1 = p'.1 := by
      have h := (div_left_inj' hx00).mp hpp'
      exact sub_left_inj.mp h
    exact Prod.ext h1 (h2.trans h2'.symm)
  have hcard : T.card = S.card := by
    rw [hTdef]
    exact Finset.card_image_of_injOn hinj  -- the exponents are `1 + f₁, e₂, e₃, 1 + f₄` with small `f₁, e₂, e₃, f₄`
  have nf1 : ‖ιC (e1 - 1)‖ ≤ ‖t‖ := by
    have e : b * ιC (e1 - 1) = -(b - 1) := by
      rw [map_sub, map_one]
      linear_combination hE1
    have h := congrArg norm e
    rw [norm_mul, nb, one_mul, norm_neg] at h
    rw [h]
    exact sb
  have nf2 : ‖ιC e2‖ ≤ ‖t‖ := by
    have h := congrArg norm hE2
    rw [norm_mul, nb, one_mul, norm_neg] at h
    rw [h]
    exact sa
  have nf3 : ‖ιC e3‖ ≤ ‖t‖ := by
    have h := congrArg norm hE3
    rw [norm_mul, nb, one_mul] at h
    rw [h]
    exact sd
  have nf4 : ‖ιC (e4 - 1)‖ ≤ ‖t‖ := by
    have e : b * ιC (e4 - 1) = b * (b - 1) + -(a * d) := by
      rw [map_sub, map_one]
      linear_combination hE4
    have h := congrArg norm e
    rw [norm_mul, nb, one_mul] at h
    rw [h]
    refine nle_add ?_ ?_
    · rw [norm_mul, nb, one_mul]
      exact sb
    · rw [norm_neg, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) nd).trans sa
  -- the cubic coefficient
  have eD : hessDet a b d X Y = (a + X) * (d + Y) - b ^ 2 := rfl
  have g3 : ((coeff 3 G : O7) : C7) =
      0 - Y * (((coeff 3 (Bs e1 hκ * Bs e2 i_one) : O7) : C7) - 0) -
        ((coeff 3 (Bs e3 hκ * Bs e4 i_one) : O7) : C7) := by
    rw [hG, coe_coeff_G_pos e1 e2 e3 e4 hκ YO (by norm_num : (3 : ℕ) ≠ 0), hYO]
  have j3 := J3 (X := X) sA1 sA2 sA3 sB1 sB2 sB3 sC1 sC2 sC3 sD1 sD2 sD3
  have key3 : 6 * b ^ 3 * (a + X) * ((coeff 3 G : O7) : C7) =
      -(b * X * (1 + X) * dqcub a b d (a + X)) +
        ((-b ^ 2 + 3 * b + (d + 1) * (a + X)) * qcub a b d (a + X) -
          6 * b ^ 3 * hessDet a b d X Y *
            ((coeff 3 (Bs e1 hκ * Bs e2 i_one) : O7) : C7)) := by
    rw [g3, eD, p3, q3]
    linear_combination j3
  have hmain : ‖-(b * X * (1 + X) * dqcub a b d (a + X))‖ = ‖t‖ := by
    rw [norm_neg, norm_mul, norm_mul, norm_mul, nb, nX, n1X, hdq, one_mul, one_mul, one_mul]
  have ik : ‖-b ^ 2 + 3 * b + (d + 1) * (a + X)‖ ≤ 1 :=
    i_add (i_add (i_neg (i_pow nb.le 2)) (i_mul n3 nb.le)) (i_mul (i_add nd i_one) ih)
  have hs1 : ‖(-b ^ 2 + 3 * b + (d + 1) * (a + X)) * qcub a b d (a + X)‖ < ‖t‖ := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ik) hq
  have hs2 : ‖6 * b ^ 3 * hessDet a b d X Y *
      ((coeff 3 (Bs e1 hκ * Bs e2 i_one) : O7) : C7)‖ < ‖t‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, u6, nb, one_pow, one_mul, one_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (iP 3)) hD
  have hsm : ‖(-b ^ 2 + 3 * b + (d + 1) * (a + X)) * qcub a b d (a + X) -
      6 * b ^ 3 * hessDet a b d X Y * ((coeff 3 (Bs e1 hκ * Bs e2 i_one) : O7) : C7)‖ <
      ‖-(b * X * (1 + X) * dqcub a b d (a + X))‖ := by
    have hs2' : ‖-(6 * b ^ 3 * hessDet a b d X Y *
        ((coeff 3 (Bs e1 hκ * Bs e2 i_one) : O7) : C7))‖ < ‖t‖ := by
      rw [norm_neg]
      exact hs2
    rw [hmain, sub_eq_add_neg]
    exact nlt_add hs1 hs2'
  have hn3 : ‖6 * b ^ 3 * (a + X) * ((coeff 3 G : O7) : C7)‖ = ‖t‖ := by
    rw [key3, ultra_norm_add_of_lt hsm, hmain]
  rw [norm_mul, norm_mul, norm_mul, norm_pow, u6, nb, nh, one_pow, one_mul, one_mul,
    one_mul] at hn3
  -- the terms of degree at least four
  have hbig : ∀ n, 4 ≤ n → ∀ ρ : ℝ, 0 < ρ → ρ ^ 2 ≤ 7⁻¹ →
      ‖((coeff n G : O7) : C7)‖ * ρ ^ n < ‖((coeff 3 G : O7) : C7)‖ * ρ ^ 3 := by
    intro n hn4 ρ hρ0 hρ2
    have hρ1 : ρ < 1 := sq_lt ρ hρ0.le hρ2
    have hT' := tail_G htpos.le ht1.le hρ0.le hρ2 (e1 - 1) e2 e3 (e4 - 1) nf1 nf2 nf3 nf4 hκ YO
    rw [sub_add_cancel, sub_add_cancel, ← hG] at hT'
    have h1 := hT' n hn4
    rw [hn3]
    refine lt_of_le_of_lt h1 ?_
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 (by norm_num)) htpos
  rw [← hcard]
  exact card_le_three_wt (fun n => ((coeff n G : O7) : C7)) ha1 g0 hbig T hT

/-- **The deep count** (Sections 24.11 and 24.12). For `a = t(z² + ε)`, `b = 1 + tz`, `d = t`
with `0 < ‖t‖ < 1`, `z` and `1 + z` units and `ε` small, the Nahm equations have at most three
solutions with `‖x + y - 1‖ < ‖t‖` and `‖x/(1 - x) - z‖² ≤ 1/7`. -/
theorem deep_count {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) {t z ε : C7}
    (hα : t * (z ^ 2 + ε) * m = α) (hβ : (1 + t * z) * m = β) (hδ : t * m = δ)
    (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (uz : ‖z‖ = 1) (uz1 : ‖1 + z‖ = 1) (hε : ‖ε‖ < 1)
    (S : Finset (C7 × C7))
    (hS : ∀ p ∈ S, ‖p.1‖ = 1 ∧ ‖1 - p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
      (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1 + p.2 - 1‖ < ‖t‖ ∧ ‖p.1 / (1 - p.1) - z‖ ^ 2 ≤ 7⁻¹) :
    S.card ≤ 3 := by
  classical
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [hSe, Finset.card_empty]
    norm_num
  obtain ⟨⟨x0, y0⟩, hp0'⟩ := hSne
  obtain ⟨nx0, n1x0, ny0, n1y0, -, -, hσ0, hw0⟩ := hS (x0, y0) hp0'
  simp only at nx0 n1x0 ny0 n1y0 hσ0 hw0
  have h1x00 : 1 - x0 ≠ 0 := fun h => by rw [h, norm_zero] at n1x0; exact zero_ne_one n1x0
  have h1y00 : 1 - y0 ≠ 0 := fun h => by rw [h, norm_zero] at n1y0; exact zero_ne_one n1y0
  have nm : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one hm
  obtain ⟨X, hXdef⟩ : ∃ X : C7, X = x0 / (1 - x0) := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : C7, Y = y0 / (1 - y0) := ⟨_, rfl⟩
  have hXx : X * (1 - x0) = x0 := by
    rw [hXdef]
    exact div_mul_cancel₀ _ h1x00
  have hYy : Y * (1 - y0) = y0 := by
    rw [hYdef]
    exact div_mul_cancel₀ _ h1y00
  have nY : ‖Y‖ = 1 := by
    rw [hYdef, norm_div, ny0, n1y0, div_one]
  rw [← hXdef] at hw0
  have hw1 : ‖X - z‖ < 1 := lt_one_of_sq (norm_nonneg _) hw0
  -- `XY - 1` is small
  have hXY : ‖X * Y - 1‖ < ‖t‖ := by
    have e : (X * Y - 1) * ((1 - x0) * (1 - y0)) = x0 + y0 - 1 := by
      linear_combination (Y * (1 - y0)) * hXx + x0 * hYy
    have h := congrArg norm e
    rw [norm_mul, norm_mul, n1x0, n1y0, mul_one, mul_one] at h
    rw [h]
    exact hσ0
  -- the entries
  have nb : ‖1 + t * z‖ = 1 := by
    have hlt : ‖t * z‖ < ‖(1 : C7)‖ := by
      rw [norm_mul, uz, mul_one, norm_one]
      exact ht
    rw [nadd_of_lt hlt, norm_one]
  have hβ' : ‖(β : C7)‖ = 1 := by
    rw [← hβ, norm_mul, nb, nm, mul_one]
  have sa : ‖t * (z ^ 2 + ε)‖ ≤ ‖t‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (nle_add (i_pow uz.le 2) hε.le)
  have sb : ‖1 + t * z - 1‖ ≤ ‖t‖ := by
    have e : 1 + t * z - 1 = t * z := by ring
    have e' : ‖1 + t * z - 1‖ = ‖t‖ := by rw [e, norm_mul, uz, mul_one]
    exact e'.le
  -- the base point
  have eX : X = z + (X - z) := by ring
  have hD := det_deep ht0 ht uz hε hw1 nY.le hXY rfl rfl eX
  have eh : t * (z ^ 2 + ε) + X = t * (z ^ 2 + ε) + (z + (X - z)) := by ring
  obtain ⟨hq, hdq⟩ := cubic_deep ht0 ht uz uz1 hε hw1 rfl rfl eh
  -- the other points
  have hS' : ∀ p ∈ S, ‖p.1‖ = 1 ∧ ‖1 - p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
      (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1 - x0‖ ^ 2 ≤ 7⁻¹ ∧ ‖p.2 - y0‖ < 1 := by
    intro p hp
    obtain ⟨nx, n1x, ny, n1y, E1, E2, hσ, hw⟩ := hS p hp
    have h1x0 : 1 - p.1 ≠ 0 := fun h => by rw [h, norm_zero] at n1x; exact zero_ne_one n1x
    obtain ⟨Xp, hXp⟩ : ∃ Xp : C7, Xp = p.1 / (1 - p.1) := ⟨_, rfl⟩
    have hXpx : Xp * (1 - p.1) = p.1 := by
      rw [hXp]
      exact div_mul_cancel₀ _ h1x0
    rw [← hXp] at hw
    have e : (Xp - X) * ((1 - p.1) * (1 - x0)) = p.1 - x0 := by
      linear_combination (1 - x0) * hXpx - (1 - p.1) * hXx
    have e3 : Xp - X = (Xp - z) - (X - z) := by ring
    have hnorm : ‖p.1 - x0‖ = ‖(Xp - z) - (X - z)‖ := by
      have h := congrArg norm e
      rw [norm_mul, norm_mul, n1x, n1x0, mul_one, mul_one] at h
      rw [← h, e3]
    have hx2 : ‖p.1 - x0‖ ^ 2 ≤ 7⁻¹ := by
      rw [hnorm, sub_eq_add_neg]
      rcases le_max_iff.mp (C7.isNonarchimedean (Xp - z) (-(X - z))) with h | h
      · exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hw
      · rw [norm_neg] at h
        exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hw0
    have hx1 : ‖p.1 - x0‖ < 1 := lt_one_of_sq (norm_nonneg _) hx2
    have hy1 : ‖p.2 - y0‖ < 1 := by
      have e2 : p.2 - y0 = (p.1 + p.2 - 1) + (-(x0 + y0 - 1) + -(p.1 - x0)) := by ring
      rw [e2]
      refine nlt_add (hσ.trans ht) (nlt_add ?_ ?_)
      · rw [norm_neg]
        exact hσ0.trans ht
      · rw [norm_neg]
        exact hx1
    exact ⟨nx, n1x, ny, n1y, E1, E2, hx2, hy1⟩
  exact deep_core hm hβ' hα hβ hδ ht0 ht sa sb le_rfl S x0 y0 hp0' hS' hXx hYy hD hq hdq

end NahmDR.Deep24
