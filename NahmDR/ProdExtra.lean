import NahmDR.FlatExtra

/-!
# Lemma `canx:up:lem:extra` for the product curve

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma
`canx:up:lem:extra` (2), for the matrix `(1, -h; -h, τ)` with `h = M/N`, `τ = n/d`, `7 ∣ M`,
`7 ∣ d - n`. The product curve `XY = 1` is `x + y = 1`.

`prod_extra`: at a point of `ℂ₇` where `x, y` are units, the two Nahm equations hold and
`x + y ≡ 1`, either `x + y = 1` or `‖1 - x - y‖ < ‖K‖`, where
`K = 2nN² - 2(N + M)²d = 2N²d (τ - (1 + h)²)`.

The proof follows `FlatExtra`. The Nahm equations combine to
`((1 - y)/x)^{2N²d} ((1 - x)/y)^{2N(N+M)d} = y^K` (`nahm_identity_prod`), whose left side is
`1 + (unit) s + O(s²)` for `s = 1 - x - y`. If `K ≠ 0` then `‖y^K - 1‖ < ‖K‖`
(`teich_bound_prod`): write `y = ζν` with `ζ` a root of unity of order prime to `7` and `ν` a
principal unit; then `x ≡ 1 - ζ`, and the Nahm equations near `(1 - ζ, ζ)` give `‖ν - 1‖ ≤ 1/7`
(`unram_bound_prod`, by Frobenius on `ℤ[ζ]`).
-/

noncomputable section

namespace NahmDR

namespace ProdExtra

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra Polynomial

/-- The binomial expansion to first order, for integer exponents. -/
theorem binom_zpow {a : C7} (ha : ‖a‖ < 1) (k : ℤ) :
    ∃ S : C7, ‖S‖ ≤ 1 ∧ (1 + a) ^ k = 1 + (k : C7) * a + a ^ 2 * S := by
  have hu : ‖1 + a‖ = 1 := by
    have h := nadd_of_lt (x := 1) (y := a) (by rwa [norm_one])
    rwa [norm_one] at h
  have hnat : ∀ m : ℕ, ∃ S : C7, ‖S‖ ≤ 1 ∧ (1 + a) ^ m = 1 + (m : C7) * a + a ^ 2 * S := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨S, hS, e⟩ := binom 1 a (by simp) ha.le hm
      refine ⟨S, hS, ?_⟩
      rw [e]
      simp only [one_pow, mul_one]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · obtain ⟨S, hS, e⟩ := hnat m
    refine ⟨S, hS, ?_⟩
    rw [zpow_natCast, e, Int.cast_natCast]
  · obtain ⟨S, hS, e⟩ := hnat m
    obtain ⟨P, hPdef⟩ : ∃ P : C7, P = (1 + a) ^ m := ⟨_, rfl⟩
    rw [← hPdef] at e
    have hP : ‖P‖ = 1 := by rw [hPdef, norm_pow, hu, one_pow]
    have hP0 : P ≠ 0 := fun h => by rw [h, norm_zero] at hP; exact zero_ne_one hP
    have hI := mul_inv_cancel₀ hP0
    refine ⟨P⁻¹ * ((m : C7) ^ 2 - S + m * a * S), ?_, ?_⟩
    · have h1 : ‖(m : C7) ^ 2‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (norm_nat_le m)
      have h2 : ‖(m : C7) * a * S‖ ≤ 1 := by
        rw [norm_mul, norm_mul]
        exact mul_le_one₀ (mul_le_one₀ (norm_nat_le m) (norm_nonneg _) ha.le) (norm_nonneg _) hS
      have h3 : ‖(m : C7) ^ 2 - S + m * a * S‖ ≤ 1 := by
        rw [sub_eq_add_neg]
        exact nle_add (nle_add h1 (by rw [norm_neg]; exact hS)) h2
      rw [norm_mul, norm_inv, hP, inv_one, one_mul]
      exact h3
    · rw [zpow_neg, zpow_natCast, ← hPdef, Int.cast_neg, Int.cast_natCast]
      linear_combination (1 - (m : C7) * a) * hI - P⁻¹ * (1 - (m : C7) * a) * e

/-- **Near `(1 - ζ, ζ)` the Nahm point is unramified.** If `y = ζ(1 + a)`, `x = (1 - ζ)(1 + b)`
with `a, b` small, `ζ` a root of unity of order prime to `7` and `1 - ζ` a unit, then
`‖a‖ ≤ 1/7`. -/
theorem unram_bound_prod {N M d Q : ℕ} {n : ℤ} (hN : Nat.Coprime 7 N) (hd : Nat.Coprime 7 d)
    (hM : 7 ∣ M) (hnd : (7 : ℤ) ∣ (d : ℤ) - n) (hQ : Nat.Coprime 7 Q) {x y ζ a b : C7}
    (hζQ : ζ ^ Q = 1) (hζn : ‖ζ‖ = 1) (hζ1 : ‖1 - ζ‖ = 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hy : y = ζ * (1 + a)) (hx : x = (1 - ζ) * (1 + b))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N)) : ‖a‖ ≤ 7⁻¹ := by
  have hQ0 : 0 < Q := Nat.pos_of_ne_zero (by rintro rfl; simp at hQ)
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have h2N : 1 ≤ 2 * N := by omega
  have h2Nd : 1 ≤ 2 * N * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hd0)
  have hNn : ‖(N : C7)‖ = 1 := C7.norm_natCast_eq_one hN
  have hdn : ‖(d : C7)‖ = 1 := C7.norm_natCast_eq_one hd
  have h2n : ‖(2 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 2) (by decide)
  have hdn' : ‖(d : C7) - n‖ ≤ 7⁻¹ := by
    have h := norm_int_dvd7 hnd
    push_cast at h
    exact h
  have hnn : ‖(n : C7)‖ = 1 := by
    have e : (n : C7) = (d : C7) + -((d : C7) - n) := by ring
    have hlt : ‖-((d : C7) - n)‖ < ‖(d : C7)‖ := by
      rw [norm_neg, hdn]
      exact hdn'.trans_lt (by norm_num)
    rw [e, nadd_of_lt hlt, hdn]
  have hzk : ‖ζ ^ (2 * n * N)‖ = 1 := by rw [norm_zpow, hζn, one_zpow]
  -- the first equation in `a, b`
  have hb1 : ζ + -((1 - ζ) * b) = 1 - x := by rw [hx]; ring
  have hxp : x ^ (2 * N) = (1 - ζ) ^ (2 * N) * (1 + b) ^ (2 * N) := by rw [hx, mul_pow]
  have hyp : y ^ (2 * M) = ζ ^ (2 * M) * (1 + a) ^ (2 * M) := by rw [hy, mul_pow]
  have F1 : (ζ + -((1 - ζ) * b)) ^ (2 * N) * (ζ ^ (2 * M) * (1 + a) ^ (2 * M)) =
      (1 - ζ) ^ (2 * N) * (1 + b) ^ (2 * N) := by
    rw [hb1, ← hxp, ← hyp]
    exact E1
  -- the second equation in `a, b`
  have h1y : 1 - ζ + -(ζ * a) = 1 - y := by rw [hy]; ring
  have hxp2 : x ^ (2 * M * d) = (1 - ζ) ^ (2 * M * d) * (1 + b) ^ (2 * M * d) := by
    rw [hx, mul_pow]
  have hyz : y ^ (2 * n * N) = ζ ^ (2 * n * N) * (1 + a) ^ (2 * n * N) := by rw [hy, mul_zpow]
  have F2 : (1 - ζ + -(ζ * a)) ^ (2 * N * d) *
      ((1 - ζ) ^ (2 * M * d) * (1 + b) ^ (2 * M * d)) =
      ζ ^ (2 * n * N) * (1 + a) ^ (2 * n * N) := by
    rw [h1y, ← hxp2, ← hyz]
    exact E2
  -- binomial expansions
  obtain ⟨S1a, hS1a, eS1⟩ := binom ζ (-((1 - ζ) * b)) hζn.le
    (by rw [norm_neg, norm_mul, hζ1, one_mul]; exact hb.le) h2N
  obtain ⟨S1b, hS1b, eS1'⟩ := binom 1 b (by simp) hb.le h2N
  obtain ⟨S2a, hS2a, eS2⟩ := binom (1 - ζ) (-(ζ * a)) hζ1.le
    (by rw [norm_neg, norm_mul, hζn, one_mul]; exact ha.le) h2Nd
  obtain ⟨S2b, hS2b, eS2'⟩ := binom_zpow ha (2 * n * N)
  push_cast at eS1 eS1' eS2 eS2'
  simp only [one_pow, mul_one] at eS1'
  -- the two equations
  have e1 : (ζ ^ (2 * N) * ζ ^ (2 * M) - (1 - ζ) ^ (2 * N)) +
      (-(2 * (N : C7)) * ζ ^ (2 * N - 1) * (1 - ζ) * ζ ^ (2 * M) -
        2 * N * (1 - ζ) ^ (2 * N)) * b +
      b ^ 2 * ((1 - ζ) ^ 2 * S1a * ζ ^ (2 * M) - (1 - ζ) ^ (2 * N) * S1b) =
      -((ζ + -((1 - ζ) * b)) ^ (2 * N) * ζ ^ (2 * M)) * ((1 + a) ^ (2 * M) - 1) := by
    linear_combination F1 - ζ ^ (2 * M) * eS1 + (1 - ζ) ^ (2 * N) * eS1'
  have e2 : ((1 - ζ) ^ (2 * N * d) * (1 - ζ) ^ (2 * M * d) - ζ ^ (2 * n * N)) +
      (-(2 * (N : C7) * d) * (1 - ζ) ^ (2 * N * d - 1) * ζ * (1 - ζ) ^ (2 * M * d) -
        2 * n * N * ζ ^ (2 * n * N)) * a +
      a ^ 2 * (ζ ^ 2 * S2a * (1 - ζ) ^ (2 * M * d) - ζ ^ (2 * n * N) * S2b) =
      -((1 - ζ + -(ζ * a)) ^ (2 * N * d) * (1 - ζ) ^ (2 * M * d)) *
        ((1 + b) ^ (2 * M * d) - 1) := by
    linear_combination F2 - (1 - ζ) ^ (2 * M * d) * eS2 + ζ ^ (2 * n * N) * eS2'
  -- the remainders
  have hT1 : ‖(ζ + -((1 - ζ) * b)) ^ (2 * N) * ζ ^ (2 * M)‖ ≤ 1 := by
    rw [norm_mul, norm_pow, norm_pow, hζn, one_pow, mul_one]
    exact pow_le_one₀ (norm_nonneg _)
      (nle_add hζn.le (by rw [norm_neg, norm_mul, hζ1, one_mul]; exact hb.le))
  have hT2 : ‖(1 - ζ + -(ζ * a)) ^ (2 * N * d) * (1 - ζ) ^ (2 * M * d)‖ ≤ 1 := by
    rw [norm_mul, norm_pow, norm_pow, hζ1, one_pow, mul_one]
    exact pow_le_one₀ (norm_nonneg _)
      (nle_add hζ1.le (by rw [norm_neg, norm_mul, hζn, one_mul]; exact ha.le))
  have h7M : (7 : ℤ) ∣ ((2 * M : ℕ) : ℤ) := by exact_mod_cast Dvd.dvd.mul_left hM 2
  have h7Md : (7 : ℤ) ∣ ((2 * M * d : ℕ) : ℤ) := by
    exact_mod_cast Dvd.dvd.mul_right (Dvd.dvd.mul_left hM 2) d
  have hr1 : ∀ m : ℝ, 0 < m → ‖a‖ ≤ m → ‖b‖ ≤ m →
      ‖-((ζ + -((1 - ζ) * b)) ^ (2 * N) * ζ ^ (2 * M)) * ((1 + a) ^ (2 * M) - 1)‖ < m := by
    intro m hm ham _
    have h := norm_prin_zpow_lt ha hm ham h7M
    rw [zpow_natCast] at h
    rw [norm_mul, norm_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hT1) h
  have hr2 : ∀ m : ℝ, 0 < m → ‖a‖ ≤ m → ‖b‖ ≤ m →
      ‖-((1 - ζ + -(ζ * a)) ^ (2 * N * d) * (1 - ζ) ^ (2 * M * d)) *
        ((1 + b) ^ (2 * M * d) - 1)‖ < m := by
    intro m hm _ hbm
    have h := norm_prin_zpow_lt hb hm hbm h7Md
    rw [zpow_natCast] at h
    rw [norm_mul, norm_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hT2) h
  -- bounds for the coefficients
  have hA1 : ‖-(2 * (N : C7)) * ζ ^ (2 * N - 1) * (1 - ζ) * ζ ^ (2 * M)‖ = 1 := by
    simp only [norm_mul, norm_neg, norm_pow, h2n, hNn, hζn, hζ1, one_pow, mul_one]
  have hA2 : ‖2 * (N : C7) * (1 - ζ) ^ (2 * N)‖ = 1 := by
    simp only [norm_mul, norm_pow, h2n, hNn, hζ1, one_pow, mul_one]
  have hc1le : ‖-(2 * (N : C7)) * ζ ^ (2 * N - 1) * (1 - ζ) * ζ ^ (2 * M) -
      2 * N * (1 - ζ) ^ (2 * N)‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact nle_add hA1.le (by rw [norm_neg]; exact hA2.le)
  have hB1 : ‖-(2 * (N : C7) * d) * (1 - ζ) ^ (2 * N * d - 1) * ζ * (1 - ζ) ^ (2 * M * d)‖ =
      1 := by
    simp only [norm_mul, norm_neg, norm_pow, h2n, hNn, hdn, hζn, hζ1, one_pow, mul_one]
  have hB2 : ‖2 * (n : C7) * N * ζ ^ (2 * n * N)‖ = 1 := by
    simp only [norm_mul, h2n, hnn, hNn, hzk, mul_one]
  have hc2le : ‖-(2 * (N : C7) * d) * (1 - ζ) ^ (2 * N * d - 1) * ζ * (1 - ζ) ^ (2 * M * d) -
      2 * n * N * ζ ^ (2 * n * N)‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact nle_add hB1.le (by rw [norm_neg]; exact hB2.le)
  have hS1 : ‖(1 - ζ) ^ 2 * S1a * ζ ^ (2 * M) - (1 - ζ) ^ (2 * N) * S1b‖ ≤ 1 := by
    have t1 : ‖(1 - ζ) ^ 2 * S1a * ζ ^ (2 * M)‖ = ‖S1a‖ := by
      simp only [norm_mul, norm_pow, hζ1, hζn, one_pow, one_mul, mul_one]
    have t2 : ‖(1 - ζ) ^ (2 * N) * S1b‖ = ‖S1b‖ := by
      simp only [norm_mul, norm_pow, hζ1, one_pow, one_mul]
    rw [sub_eq_add_neg]
    exact nle_add (by rw [t1]; exact hS1a) (by rw [norm_neg, t2]; exact hS1b)
  have hS2 : ‖ζ ^ 2 * S2a * (1 - ζ) ^ (2 * M * d) - ζ ^ (2 * n * N) * S2b‖ ≤ 1 := by
    have t1 : ‖ζ ^ 2 * S2a * (1 - ζ) ^ (2 * M * d)‖ = ‖S2a‖ := by
      simp only [norm_mul, norm_pow, hζ1, hζn, one_pow, one_mul, mul_one]
    have t2 : ‖ζ ^ (2 * n * N) * S2b‖ = ‖S2b‖ := by rw [norm_mul, hzk, one_mul]
    rw [sub_eq_add_neg]
    exact nle_add (by rw [t1]; exact hS2a) (by rw [norm_neg, t2]; exact hS2b)
  -- the constant terms are small
  have hβ1lt : ‖ζ ^ (2 * N) * ζ ^ (2 * M) - (1 - ζ) ^ (2 * N)‖ < 1 := by
    have e : ζ ^ (2 * N) * ζ ^ (2 * M) - (1 - ζ) ^ (2 * N) =
        -((ζ + -((1 - ζ) * b)) ^ (2 * N) * ζ ^ (2 * M)) * ((1 + a) ^ (2 * M) - 1) +
          (-((-(2 * (N : C7)) * ζ ^ (2 * N - 1) * (1 - ζ) * ζ ^ (2 * M) -
            2 * N * (1 - ζ) ^ (2 * N)) * b) +
            -(b ^ 2 * ((1 - ζ) ^ 2 * S1a * ζ ^ (2 * M) - (1 - ζ) ^ (2 * N) * S1b))) := by
      rw [← e1]; ring
    rw [e]
    refine nlt_add (hr1 1 one_pos ha.le hb.le) (nlt_add ?_ ?_)
    · rw [norm_neg, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hc1le) hb
    · rw [norm_neg, norm_mul, norm_pow]
      calc ‖b‖ ^ 2 * ‖(1 - ζ) ^ 2 * S1a * ζ ^ (2 * M) - (1 - ζ) ^ (2 * N) * S1b‖
          ≤ ‖b‖ ^ 2 * 1 := by gcongr
        _ < 1 := by rw [mul_one]; exact pow_lt_one₀ (norm_nonneg _) hb (by norm_num)
  have hβ2lt : ‖(1 - ζ) ^ (2 * N * d) * (1 - ζ) ^ (2 * M * d) - ζ ^ (2 * n * N)‖ < 1 := by
    have e : (1 - ζ) ^ (2 * N * d) * (1 - ζ) ^ (2 * M * d) - ζ ^ (2 * n * N) =
        -((1 - ζ + -(ζ * a)) ^ (2 * N * d) * (1 - ζ) ^ (2 * M * d)) *
            ((1 + b) ^ (2 * M * d) - 1) +
          (-((-(2 * (N : C7) * d) * (1 - ζ) ^ (2 * N * d - 1) * ζ * (1 - ζ) ^ (2 * M * d) -
            2 * n * N * ζ ^ (2 * n * N)) * a) +
            -(a ^ 2 * (ζ ^ 2 * S2a * (1 - ζ) ^ (2 * M * d) - ζ ^ (2 * n * N) * S2b))) := by
      rw [← e2]; ring
    rw [e]
    refine nlt_add (hr2 1 one_pos ha.le hb.le) (nlt_add ?_ ?_)
    · rw [norm_neg, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hc2le) ha
    · rw [norm_neg, norm_mul, norm_pow]
      calc ‖a‖ ^ 2 * ‖ζ ^ 2 * S2a * (1 - ζ) ^ (2 * M * d) - ζ ^ (2 * n * N) * S2b‖
          ≤ ‖a‖ ^ 2 * 1 := by gcongr
        _ < 1 := by rw [mul_one]; exact pow_lt_one₀ (norm_nonneg _) ha (by norm_num)
  -- the linear coefficients are units
  have hc1 : ‖-(2 * (N : C7)) * ζ ^ (2 * N - 1) * (1 - ζ) * ζ ^ (2 * M) -
      2 * N * (1 - ζ) ^ (2 * N)‖ = 1 := by
    have hp1 : ζ ^ (2 * N - 1) * ζ = ζ ^ (2 * N) := by
      rw [← pow_succ, Nat.sub_add_cancel h2N]
    have key : (-(2 * (N : C7)) * ζ ^ (2 * N - 1) * (1 - ζ) * ζ ^ (2 * M) -
        2 * N * (1 - ζ) ^ (2 * N)) * ζ =
        -(2 * (N : C7) * (1 - ζ) ^ (2 * N)) +
          -(2 * (N : C7) * (1 - ζ) * (ζ ^ (2 * N) * ζ ^ (2 * M) - (1 - ζ) ^ (2 * N))) := by
      linear_combination (-(2 * (N : C7)) * (1 - ζ) * ζ ^ (2 * M)) * hp1
    have hmain : ‖-(2 * (N : C7) * (1 - ζ) ^ (2 * N))‖ = 1 := by rw [norm_neg, hA2]
    have hsmall : ‖-(2 * (N : C7) * (1 - ζ) *
        (ζ ^ (2 * N) * ζ ^ (2 * M) - (1 - ζ) ^ (2 * N)))‖ <
        ‖-(2 * (N : C7) * (1 - ζ) ^ (2 * N))‖ := by
      have t : ‖2 * (N : C7) * (1 - ζ)‖ = 1 := by
        simp only [norm_mul, h2n, hNn, hζ1, mul_one]
      rw [hmain, norm_neg, norm_mul, t, one_mul]
      exact hβ1lt
    have h := congrArg norm key
    rw [norm_mul, hζn, mul_one, nadd_of_lt hsmall, hmain] at h
    exact h
  have hc2 : ‖-(2 * (N : C7) * d) * (1 - ζ) ^ (2 * N * d - 1) * ζ * (1 - ζ) ^ (2 * M * d) -
      2 * n * N * ζ ^ (2 * n * N)‖ = 1 := by
    have hp2 : (1 - ζ) ^ (2 * N * d - 1) * (1 - ζ) = (1 - ζ) ^ (2 * N * d) := by
      rw [← pow_succ, Nat.sub_add_cancel h2Nd]
    have key : (-(2 * (N : C7) * d) * (1 - ζ) ^ (2 * N * d - 1) * ζ * (1 - ζ) ^ (2 * M * d) -
        2 * n * N * ζ ^ (2 * n * N)) * (1 - ζ) =
        -(2 * (N : C7) * ζ ^ (2 * n * N) * ((n : C7) + ((d : C7) - n) * ζ)) +
          -(2 * (N : C7) * d * ζ *
            ((1 - ζ) ^ (2 * N * d) * (1 - ζ) ^ (2 * M * d) - ζ ^ (2 * n * N))) := by
      linear_combination (-(2 * (N : C7) * d) * ζ * (1 - ζ) ^ (2 * M * d)) * hp2
    have hu : ‖(n : C7) + ((d : C7) - n) * ζ‖ = 1 := by
      have hlt : ‖((d : C7) - n) * ζ‖ < ‖(n : C7)‖ := by
        rw [norm_mul, hζn, mul_one, hnn]
        exact hdn'.trans_lt (by norm_num)
      rw [nadd_of_lt hlt, hnn]
    have hmain : ‖-(2 * (N : C7) * ζ ^ (2 * n * N) * ((n : C7) + ((d : C7) - n) * ζ))‖ = 1 := by
      have t : ‖2 * (N : C7) * ζ ^ (2 * n * N)‖ = 1 := by
        simp only [norm_mul, h2n, hNn, hzk, mul_one]
      rw [norm_neg, norm_mul, t, hu, mul_one]
    have hsmall : ‖-(2 * (N : C7) * d * ζ *
        ((1 - ζ) ^ (2 * N * d) * (1 - ζ) ^ (2 * M * d) - ζ ^ (2 * n * N)))‖ <
        ‖-(2 * (N : C7) * ζ ^ (2 * n * N) * ((n : C7) + ((d : C7) - n) * ζ))‖ := by
      have t : ‖2 * (N : C7) * d * ζ‖ = 1 := by
        simp only [norm_mul, h2n, hNn, hdn, hζn, mul_one]
      rw [hmain, norm_neg, norm_mul, t, one_mul]
      exact hβ2lt
    have h := congrArg norm key
    rw [norm_mul, hζ1, mul_one, nadd_of_lt hsmall, hmain] at h
    exact h
  -- the constant terms are values of integer polynomials at `ζ`
  have hβ1 : ‖ζ ^ (2 * N) * ζ ^ (2 * M) - (1 - ζ) ^ (2 * N)‖ < 1 →
      ‖ζ ^ (2 * N) * ζ ^ (2 * M) - (1 - ζ) ^ (2 * N)‖ ≤ 7⁻¹ := by
    intro h
    have e : aeval ζ (X ^ (2 * N) * X ^ (2 * M) - (1 - X) ^ (2 * N) : ℤ[X]) =
        ζ ^ (2 * N) * ζ ^ (2 * M) - (1 - ζ) ^ (2 * N) := by simp
    rw [← e] at h ⊢
    exact frob_root hQ hζQ _ h
  have hβ2 : ‖(1 - ζ) ^ (2 * N * d) * (1 - ζ) ^ (2 * M * d) - ζ ^ (2 * n * N)‖ < 1 →
      ‖(1 - ζ) ^ (2 * N * d) * (1 - ζ) ^ (2 * M * d) - ζ ^ (2 * n * N)‖ ≤ 7⁻¹ := by
    intro h
    rw [zpow_emod hQ0 hζQ] at h ⊢
    have e : aeval ζ ((1 - X) ^ (2 * N * d) * (1 - X) ^ (2 * M * d) -
        X ^ ((2 * n * N : ℤ) % (Q : ℤ)).toNat : ℤ[X]) =
        (1 - ζ) ^ (2 * N * d) * (1 - ζ) ^ (2 * M * d) -
          ζ ^ ((2 * n * N : ℤ) % (Q : ℤ)).toNat := by simp
    rw [← e] at h ⊢
    exact frob_root hQ hζQ _ h
  exact two_eq ha hb hc1 hc2 hS1 hS2 e1 e2 hr1 hr2 hβ1 hβ2

/-- **`‖y^K - 1‖ < ‖K‖` near the product curve.** -/
theorem teich_bound_prod {N M d : ℕ} {n : ℤ} (hN : Nat.Coprime 7 N) (hd : Nat.Coprime 7 d)
    (hM : 7 ∣ M) (hnd : (7 : ℤ) ∣ (d : ℤ) - n) {x y : C7} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hs : ‖1 - x - y‖ < 1) {K : ℤ} (hK0 : K ≠ 0) (hyK : ‖y ^ K - 1‖ < 1) :
    ‖y ^ K - 1‖ < ‖(K : C7)‖ := by
  obtain ⟨Kn, hKn⟩ := Int.eq_nat_or_neg K
  have hKn0 : Kn ≠ 0 := by
    rintro rfl
    rcases hKn with h | h <;> simp at h <;> exact hK0 h
  have hyKn : ‖y ^ Kn - 1‖ = ‖y ^ K - 1‖ := by
    rcases hKn with rfl | rfl
    · rw [zpow_natCast]
    · rw [zpow_neg, zpow_natCast, norm_inv_sub_one (by rw [norm_pow, hy, one_pow])]
  have hKnorm : ‖(K : C7)‖ = ‖(Kn : C7)‖ := by
    rcases hKn with rfl | rfl <;> simp
  rw [← hyKn, hKnorm]
  rw [← hyKn] at hyK
  obtain ⟨v, K0, hK0d, hKe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hKn0 7 (by norm_num)
  have hK0c : Nat.Coprime 7 K0 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hK0d
  have hUpow : y ^ Kn = (y ^ K0) ^ (7 ^ v) := by rw [hKe, mul_comm, pow_mul]
  have hUn : ‖y ^ K0‖ = 1 := by rw [norm_pow, hy, one_pow]
  have hU1 : ‖y ^ K0 - 1‖ < 1 := frob_unit hUn.le v (by rw [← hUpow]; exact hyK)
  obtain ⟨ν, ζ, hν1, hνpow, hζQ, hyζ, hζn, hνn⟩ := teich_root hy hK0c hU1
  have ha : ‖ν - 1‖ < 1 := hν1.trans_lt hU1
  -- `1 - ζ` is a unit, and `x ≡ 1 - ζ`
  have hsm : ‖(1 - x - y) + ζ * (ν - 1)‖ < 1 :=
    nlt_add hs (by rw [norm_mul, hζn, one_mul]; exact ha)
  have hζ1 : ‖1 - ζ‖ = 1 := by
    have e : 1 - ζ = x + ((1 - x - y) + ζ * (ν - 1)) := by rw [hyζ]; ring
    have hlt : ‖(1 - x - y) + ζ * (ν - 1)‖ < ‖x‖ := by rw [hx]; exact hsm
    rw [e, nadd_of_lt hlt, hx]
  have hζ10 : (1 : C7) - ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ1; exact zero_ne_one hζ1
  have hI := mul_inv_cancel₀ hζ10
  have hb : ‖x * (1 - ζ)⁻¹ - 1‖ < 1 := by
    have e : x * (1 - ζ)⁻¹ - 1 = -((1 - x - y) + ζ * (ν - 1)) * (1 - ζ)⁻¹ := by
      rw [hyζ]
      linear_combination hI
    rw [e, norm_mul, norm_neg, norm_inv, hζ1, inv_one, mul_one]
    exact hsm
  have hy' : y = ζ * (1 + (ν - 1)) := by rw [hyζ]; ring
  have hx' : x = (1 - ζ) * (1 + (x * (1 - ζ)⁻¹ - 1)) := by
    linear_combination (-x) * hI
  have hbound := unram_bound_prod hN hd hM hnd hK0c hζQ hζn hζ1 ha hb hy' hx' E1 E2
  -- back to `y^K`
  have hU17 : ‖y ^ K0 - 1‖ ≤ 7⁻¹ := by
    rw [← hνpow]
    exact (norm_pow_sub_one_le ha K0).trans hbound
  have hpow := norm_pow7v_sub_le v hU17
  rw [show (1 + (y ^ K0 - 1)) = y ^ K0 by ring, ← hUpow] at hpow
  have hKn7 : ‖(Kn : C7)‖ = 7⁻¹ ^ v := by
    rw [hKe]
    push_cast
    rw [norm_mul, norm_pow, C7.norm_seven, C7.norm_natCast_eq_one hK0c, mul_one]
  rw [hKn7]
  have hv : (0 : ℝ) < 7⁻¹ ^ v := by positivity
  calc ‖y ^ Kn - 1‖ ≤ ‖y ^ K0 - 1‖ * 7⁻¹ ^ v := hpow
    _ ≤ 7⁻¹ * 7⁻¹ ^ v := by gcongr
    _ < 1 * 7⁻¹ ^ v := mul_lt_mul_of_pos_right (by norm_num) hv
    _ = 7⁻¹ ^ v := one_mul _

/-! ## The estimate -/

/-- The Nahm equations combine to
`(1 - y)^{2N²d} (1 - x)^{2N(N+M)d} y^{2M(N+M)d} = y^{2nN²} x^{2N²d}`. -/
theorem nahm_identity_prod {N M d : ℕ} {n : ℤ} {x y : C7} (hx0 : x ≠ 0)
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N)) :
    (1 - y) ^ (2 * N * d * N) * (1 - x) ^ (2 * N * ((N + M) * d)) *
        y ^ (2 * M * ((N + M) * d)) =
      y ^ (2 * n * N * N) * x ^ (2 * N * d * N) := by
  have E1d : (1 - x) ^ (2 * N * ((N + M) * d)) * y ^ (2 * M * ((N + M) * d)) =
      x ^ (2 * N * ((N + M) * d)) := by
    have h := congrArg (· ^ ((N + M) * d)) E1
    simp only at h
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h
    exact h
  have E2N : (1 - y) ^ (2 * N * d * N) * x ^ (2 * M * d * N) = y ^ (2 * n * N * N) := by
    have h := congrArg (· ^ N) E2
    simp only at h
    rw [mul_pow, ← pow_mul, ← pow_mul, ← zpow_natCast (y ^ (2 * n * (N : ℤ))) N,
      ← zpow_mul] at h
    exact h
  apply mul_right_cancel₀ (pow_ne_zero (2 * M * d * N) hx0)
  linear_combination (1 - y) ^ (2 * N * d * N) * x ^ (2 * M * d * N) * E1d +
    x ^ (2 * N * ((N + M) * d)) * E2N

/-- **Lemma (the product curve is approached slowly).** At a point where `x, y` are units and
`x + y ≡ 1`, either `x + y = 1` or `‖1 - x - y‖ < ‖2nN² - 2(N + M)²d‖ = ‖τ - (1 + h)²‖`. -/
theorem prod_extra {N M d : ℕ} {n : ℤ} (hN : Nat.Coprime 7 N) (hd : Nat.Coprime 7 d)
    (hM : 7 ∣ M) (hnd : (7 : ℤ) ∣ (d : ℤ) - n) {x y : C7} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hs : ‖1 - x - y‖ < 1) :
    x + y = 1 ∨ ‖1 - x - y‖ < ‖((2 * n * N * N -
      ((2 * N * ((N + M) * d) + 2 * M * ((N + M) * d) : ℕ) : ℤ) : ℤ) : C7)‖ := by
  have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hx; exact zero_ne_one hx
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy; exact zero_ne_one hy
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have hA1 : 1 ≤ 2 * N * d * N := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) hd0) hN0)
  have hA2 : 1 ≤ 2 * N * ((N + M) * d) := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (by omega) hd0))
  have hNn : ‖(N : C7)‖ = 1 := C7.norm_natCast_eq_one hN
  have hdn : ‖(d : C7)‖ = 1 := C7.norm_natCast_eq_one hd
  have h2n : ‖(2 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 2) (by decide)
  have hMn : ‖(M : C7)‖ ≤ 7⁻¹ := norm_nat_dvd7 hM
  have hxi : ‖x⁻¹‖ = 1 := by rw [norm_inv, hx, inv_one]
  have hyi : ‖y⁻¹‖ = 1 := by rw [norm_inv, hy, inv_one]
  have hstar := nahm_identity_prod hx0 E1 E2
  obtain ⟨K, hKdef⟩ : ∃ K : ℤ, K = 2 * n * N * N -
      ((2 * N * ((N + M) * d) + 2 * M * ((N + M) * d) : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hKdef]
  obtain ⟨s, hsdef⟩ : ∃ s : C7, s = 1 - x - y := ⟨_, rfl⟩
  rw [← hsdef] at hs ⊢
  have hxI := mul_inv_cancel₀ hx0
  have hyI := mul_inv_cancel₀ hy0
  have h1y : 1 - y = x * (1 + s * x⁻¹) := by
    linear_combination (-1 : C7) * hsdef - s * hxI
  have h1x : 1 - x = y * (1 + s * y⁻¹) := by
    linear_combination (-1 : C7) * hsdef - s * hyI
  have hu1 : ‖s * x⁻¹‖ < 1 := by rw [norm_mul, hxi, mul_one]; exact hs
  have hu2 : ‖s * y⁻¹‖ < 1 := by rw [norm_mul, hyi, mul_one]; exact hs
  -- cancel the powers of `x` and `y`
  have hcan : (1 + s * x⁻¹) ^ (2 * N * d * N) * (1 + s * y⁻¹) ^ (2 * N * ((N + M) * d)) *
      y ^ (2 * N * ((N + M) * d) + 2 * M * ((N + M) * d)) = y ^ (2 * n * N * N) := by
    rw [h1y, h1x, mul_pow, mul_pow] at hstar
    apply mul_left_cancel₀ (pow_ne_zero (2 * N * d * N) hx0)
    linear_combination hstar
  have hG : (1 + s * x⁻¹) ^ (2 * N * d * N) * (1 + s * y⁻¹) ^ (2 * N * ((N + M) * d)) =
      y ^ K := by
    rw [hKdef, zpow_sub₀ hy0, zpow_natCast]
    exact eq_div_of_mul_eq (pow_ne_zero _ hy0) hcan
  obtain ⟨S1, hS1, eS1⟩ := binom 1 (s * x⁻¹) (by simp) hu1.le hA1
  obtain ⟨S2, hS2, eS2⟩ := binom 1 (s * y⁻¹) (by simp) hu2.le hA2
  push_cast at eS1 eS2
  simp only [one_pow, mul_one] at eS1 eS2
  -- `y^K - 1 = s c + s² S`
  obtain ⟨c, hcdef⟩ : ∃ c : C7, c = 2 * (N : C7) * d * N * x⁻¹ +
      2 * (N : C7) * (((N : C7) + M) * d) * y⁻¹ := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : C7, S = S1 * x⁻¹ ^ 2 + S2 * y⁻¹ ^ 2 +
      (2 * (N : C7) * d * N * x⁻¹ + s * x⁻¹ ^ 2 * S1) *
        (2 * (N : C7) * (((N : C7) + M) * d) * y⁻¹ + s * y⁻¹ ^ 2 * S2) := ⟨_, rfl⟩
  have hA : y ^ K - 1 = s * c + s ^ 2 * S := by
    rw [hcdef, hSdef]
    linear_combination (-1 : C7) * hG + (1 + s * y⁻¹) ^ (2 * N * ((N + M) * d)) * eS1 +
      (1 + 2 * (N : C7) * d * N * (s * x⁻¹) + (s * x⁻¹) ^ 2 * S1) * eS2
  -- the linear coefficient is a unit
  have hc : ‖c‖ = 1 := by
    have e : c = 2 * (N : C7) * d * N * (x⁻¹ * y⁻¹) +
        (-(2 * (N : C7) * d * N * (x⁻¹ * y⁻¹) * s) + 2 * (N : C7) * d * y⁻¹ * M) := by
      rw [hcdef]
      linear_combination (2 * (N : C7) * d * N * x⁻¹ * y⁻¹) * hsdef -
        (2 * (N : C7) * d * N * x⁻¹) * hyI - (2 * (N : C7) * d * N * y⁻¹) * hxI
    have h1 : ‖2 * (N : C7) * d * N * (x⁻¹ * y⁻¹)‖ = 1 := by
      simp only [norm_mul, h2n, hNn, hdn, hxi, hyi, mul_one]
    have h2 : ‖-(2 * (N : C7) * d * N * (x⁻¹ * y⁻¹) * s) + 2 * (N : C7) * d * y⁻¹ * M‖ <
        ‖2 * (N : C7) * d * N * (x⁻¹ * y⁻¹)‖ := by
      rw [h1]
      refine nlt_add ?_ ?_
      · rw [norm_neg, norm_mul, h1, one_mul]
        exact hs
      · have h3 : ‖2 * (N : C7) * d * y⁻¹‖ = 1 := by
          simp only [norm_mul, h2n, hNn, hdn, hyi, mul_one]
        rw [norm_mul, h3, one_mul]
        exact hMn.trans_lt (by norm_num)
    rw [e, nadd_of_lt h2, h1]
  have hSle : ‖S‖ ≤ 1 := by
    have t1 : ‖S1 * x⁻¹ ^ 2‖ ≤ 1 := by
      have h : ‖S1 * x⁻¹ ^ 2‖ = ‖S1‖ := by simp only [norm_mul, norm_pow, hxi, one_pow, mul_one]
      rw [h]
      exact hS1
    have t2 : ‖S2 * y⁻¹ ^ 2‖ ≤ 1 := by
      have h : ‖S2 * y⁻¹ ^ 2‖ = ‖S2‖ := by simp only [norm_mul, norm_pow, hyi, one_pow, mul_one]
      rw [h]
      exact hS2
    have t3 : ‖2 * (N : C7) * d * N * x⁻¹ + s * x⁻¹ ^ 2 * S1‖ ≤ 1 := by
      have h : ‖2 * (N : C7) * d * N * x⁻¹‖ = 1 := by
        simp only [norm_mul, h2n, hNn, hdn, hxi, mul_one]
      have h' : ‖s * x⁻¹ ^ 2 * S1‖ = ‖s‖ * ‖S1‖ := by
        simp only [norm_mul, norm_pow, hxi, one_pow, mul_one]
      refine nle_add h.le ?_
      rw [h']
      exact mul_le_one₀ hs.le (norm_nonneg _) hS1
    have t4 : ‖2 * (N : C7) * (((N : C7) + M) * d) * y⁻¹ + s * y⁻¹ ^ 2 * S2‖ ≤ 1 := by
      have h : ‖2 * (N : C7) * (((N : C7) + M) * d) * y⁻¹‖ = ‖(N : C7) + M‖ := by
        simp only [norm_mul, h2n, hNn, hdn, hyi, one_mul, mul_one]
      have h' : ‖s * y⁻¹ ^ 2 * S2‖ = ‖s‖ * ‖S2‖ := by
        simp only [norm_mul, norm_pow, hyi, one_pow, mul_one]
      refine nle_add ?_ ?_
      · rw [h]
        exact nle_add hNn.le (norm_nat_le M)
      · rw [h']
        exact mul_le_one₀ hs.le (norm_nonneg _) hS2
    rw [hSdef]
    exact nle_add (nle_add t1 t2) (by rw [norm_mul]; exact mul_le_one₀ t3 (norm_nonneg _) t4)
  by_cases hs0 : s = 0
  · left
    linear_combination (-1 : C7) * hs0 + hsdef
  right
  have hpos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hlin : ‖s * c‖ = ‖s‖ := by rw [norm_mul, hc, mul_one]
  have hsq : ‖s ^ 2 * S‖ < ‖s * c‖ := by
    rw [hlin, norm_mul, norm_pow]
    calc ‖s‖ ^ 2 * ‖S‖ ≤ ‖s‖ ^ 2 * 1 := by gcongr
      _ = ‖s‖ * ‖s‖ := by ring
      _ < ‖s‖ * 1 := mul_lt_mul_of_pos_left hs hpos
      _ = ‖s‖ := mul_one _
  have hyK : ‖y ^ K - 1‖ = ‖s‖ := by rw [hA, nadd_of_lt hsq, hlin]
  by_cases hK0 : K = 0
  · exfalso
    rw [hK0, zpow_zero, sub_self, norm_zero] at hyK
    linarith
  rw [← hyK]
  exact teich_bound_prod hN hd hM hnd hx hy E1 E2 (by rw [← hsdef]; exact hs) hK0
    (by rw [hyK]; exact hs)

end ProdExtra

end NahmDR
