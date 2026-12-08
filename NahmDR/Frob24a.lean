import NahmDR.Ram24

/-!
# The local Frobenius restriction, part 1: integer powers near a base point

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.5,
Lemma 24.3. The paper expands the units `Wᵢ = x^{·} y^{·}` around a lift `(x₀, 1 − x₀)` in the
maximal unramified subfield. Here the base point is `x^{7^f}`, where `f` is a period of the
residue of `x` under the Frobenius map; this needs no unramified extension:

* `fv A B u = u^A (1 − u)^B` (integer exponents).
* `fv_frob`: `fv(u⁷) ≡ fv(u)⁷ (mod 7)`, because `(1 − u)⁷ ≡ 1 − u⁷ (mod 7)` (`frob7`).
* `fv_iter`: if `fv(u)⁷ ≡ 1 (mod 7)`, then `fv(u^{7^j}) ≡ 1 (mod 7)` for all `j ≥ 1`.
* `fv_taylor`: `fv(b + e) = fv(b)(1 + e(A/b − B/(1 − b))) + O(e²)`.

with the elementary bounds for integer powers of units: `one_add_zpow`, `zpow_sub_le`,
`zpow_lin`, `pow_sub_le`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.FlatExtra NahmDR.ProdExtra NahmDR.Gauss7
  NahmDR.Val7

open NahmDR.Cubic22 (i_add i_neg i_sub i_mul i_pow i_one n2 n3)

namespace NahmDR.Frob24

/-! ## Small lemmas -/

theorem small_mul {x y : C7} {r : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ r) : ‖x * y‖ ≤ r := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = ‖y‖ := one_mul _
    _ ≤ r := hy

theorem mul_small {x y : C7} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ r := by
  rw [mul_comm]
  exact small_mul hy hx

theorem le_sub {x y : C7} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  have hy' : ‖-y‖ ≤ r := by
    rw [norm_neg]
    exact hy
  rw [sub_eq_add_neg]
  exact nle_add hx hy'

theorem norm_seven : ‖(7 : C7)‖ = 7⁻¹ := C7.norm_seven

theorem unit_zpow {a : C7} (ha : ‖a‖ = 1) (N : ℤ) : ‖a ^ N‖ = 1 := by
  rw [norm_zpow, ha, one_zpow]

theorem unit_pow {a : C7} (ha : ‖a‖ = 1) (n : ℕ) : ‖a ^ n‖ = 1 := by
  rw [norm_pow, ha, one_pow]

theorem unit_inv {a : C7} (ha : ‖a‖ = 1) : ‖a⁻¹‖ = 1 := by
  rw [norm_inv, ha, inv_one]

theorem zpow_pow_comm (u : C7) (A : ℤ) (n : ℕ) : (u ^ A) ^ n = (u ^ n) ^ A := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

/-! ## Integer powers of principal units -/

/-- `(1 + δ)^N = 1 + Nδ + O(δ²)`. -/
theorem one_add_zpow {δ : C7} (hδ : ‖δ‖ < 1) (N : ℤ) :
    ‖(1 + δ) ^ N - 1 - (N : C7) * δ‖ ≤ ‖δ‖ ^ 2 := by
  obtain ⟨S, hS, e⟩ := binom_zpow hδ N
  have e2 : (1 + δ) ^ N - 1 - (N : C7) * δ = δ ^ 2 * S := by
    rw [e]
    ring
  rw [e2]
  exact mul_small (le_of_eq (norm_pow δ 2)) hS

theorem one_add_zpow_le {δ : C7} (hδ : ‖δ‖ < 1) (N : ℤ) : ‖(1 + δ) ^ N - 1‖ ≤ ‖δ‖ := by
  have h := one_add_zpow hδ N
  have e : (1 + δ) ^ N - 1 = ((1 + δ) ^ N - 1 - (N : C7) * δ) + (N : C7) * δ := by ring
  rw [e]
  exact nle_add (h.trans (pow_le_of_le_one (norm_nonneg _) hδ.le two_ne_zero))
    (small_mul (norm_int_le N) le_rfl)

theorem factor_unit {a b : C7} (hb : ‖b‖ = 1) : a = b * (1 + (a - b) * b⁻¹) := by
  have h1 : b * b⁻¹ = 1 := mul_inv_cancel₀ (ne_zero_of_unit hb)
  linear_combination (b - a) * h1

/-- Integer powers of congruent units are congruent. -/
theorem zpow_sub_le {a b : C7} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (N : ℤ) :
    ‖a ^ N - b ^ N‖ ≤ ‖a - b‖ := by
  by_cases h : ‖a - b‖ < 1
  · have nδ : ‖(a - b) * b⁻¹‖ = ‖a - b‖ := by rw [norm_mul, unit_inv hb, mul_one]
    have hδ : ‖(a - b) * b⁻¹‖ < 1 := by
      rw [nδ]
      exact h
    have h3 : a ^ N = b ^ N * (1 + (a - b) * b⁻¹) ^ N := by
      rw [← mul_zpow, ← factor_unit hb]
    have e : a ^ N - b ^ N = b ^ N * ((1 + (a - b) * b⁻¹) ^ N - 1) := by
      rw [h3]
      ring
    rw [e]
    exact small_mul (le_of_eq (unit_zpow hb N)) ((one_add_zpow_le hδ N).trans (le_of_eq nδ))
  · exact (i_sub (le_of_eq (unit_zpow ha N)) (le_of_eq (unit_zpow hb N))).trans (not_lt.mp h)

/-- `(b + e)^N = b^N (1 + N e/b) + O(e²)` for a unit `b`. -/
theorem zpow_lin {b e : C7} (hb : ‖b‖ = 1) (he : ‖e‖ < 1) (N : ℤ) :
    ‖(b + e) ^ N - b ^ N * (1 + (N : C7) * (e * b⁻¹))‖ ≤ ‖e‖ ^ 2 := by
  have nδ : ‖e * b⁻¹‖ = ‖e‖ := by rw [norm_mul, unit_inv hb, mul_one]
  have hδ : ‖e * b⁻¹‖ < 1 := by
    rw [nδ]
    exact he
  have h1 : b * b⁻¹ = 1 := mul_inv_cancel₀ (ne_zero_of_unit hb)
  have hbe : b + e = b * (1 + e * b⁻¹) := by linear_combination (-e) * h1
  have e2 : (b + e) ^ N - b ^ N * (1 + (N : C7) * (e * b⁻¹)) =
      b ^ N * ((1 + e * b⁻¹) ^ N - 1 - (N : C7) * (e * b⁻¹)) := by
    rw [hbe, mul_zpow]
    ring
  have h := one_add_zpow hδ N
  rw [nδ] at h
  rw [e2]
  exact small_mul (le_of_eq (unit_zpow hb N)) h

/-- `‖a^{n+1} − b^{n+1}‖ ≤ ‖a − b‖ rⁿ` for `‖a‖, ‖b‖ ≤ r`. -/
theorem pow_sub_le {a b : C7} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ∀ n : ℕ, ‖a ^ (n + 1) - b ^ (n + 1)‖ ≤ ‖a - b‖ * r ^ n
  | 0 => by simp
  | n + 1 => by
    have hr : 0 ≤ r := (norm_nonneg _).trans ha
    have e : a ^ (n + 1 + 1) - b ^ (n + 1 + 1) =
        a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1) := by ring
    rw [e]
    refine nle_add ?_ ?_
    · rw [norm_mul]
      calc ‖a‖ * ‖a ^ (n + 1) - b ^ (n + 1)‖ ≤ r * (‖a - b‖ * r ^ n) :=
            mul_le_mul ha (pow_sub_le ha hb n) (norm_nonneg _) hr
        _ = ‖a - b‖ * r ^ (n + 1) := by
            rw [pow_succ]
            ring
    · rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb (n + 1))
        (norm_nonneg _)

theorem pow7_sub_le {a b : C7} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖a ^ 7 - b ^ 7‖ ≤ ‖a - b‖ * r ^ 6 :=
  pow_sub_le ha hb 6

/-- A seventh power of an element congruent to one modulo `r ≤ 1`. -/
theorem pow7_one_le {F : C7} {r : ℝ} (hr : r ≤ 1) (h : ‖F - 1‖ ≤ r) : ‖F ^ 7 - 1‖ ≤ r := by
  have hF : ‖F‖ ≤ 1 := by
    have e : F = (F - 1) + 1 := by ring
    rw [e]
    exact i_add (h.trans hr) i_one
  have h6 := pow7_sub_le hF i_one
  rw [one_pow, one_pow, mul_one] at h6
  exact h6.trans h

/-! ## The Frobenius congruence -/

/-- `(1 − u)⁷ ≡ 1 − u⁷ (mod 7)`. -/
theorem frob7 {u : C7} (hu : ‖u‖ ≤ 1) : ‖(1 - u) ^ 7 - (1 - u ^ 7)‖ ≤ 7⁻¹ := by
  have e : (1 - u) ^ 7 - (1 - u ^ 7) =
      7 * (u * (-1 + 3 * u - 5 * u ^ 2 + 5 * u ^ 3 - 3 * u ^ 4 + u ^ 5)) := by ring
  have hc : ‖u * (-1 + 3 * u - 5 * u ^ 2 + 5 * u ^ 3 - 3 * u ^ 4 + u ^ 5)‖ ≤ 1 :=
    i_mul hu (i_add (i_sub (i_add (i_sub (i_add (i_neg i_one) (i_mul n3 hu))
      (i_mul n5 (i_pow hu 2))) (i_mul n5 (i_pow hu 3))) (i_mul n3 (i_pow hu 4))) (i_pow hu 5))
  rw [e]
  exact mul_small (le_of_eq norm_seven) hc

theorem one_sub_pow7_unit {u : C7} (hu : ‖u‖ = 1) (h1 : ‖1 - u‖ = 1) : ‖1 - u ^ 7‖ = 1 := by
  have h := frob7 (le_of_eq hu)
  have h17 : ‖(1 - u) ^ 7‖ = 1 := unit_pow h1 7
  have hlt : ‖(1 - u ^ 7) - (1 - u) ^ 7‖ < ‖(1 - u) ^ 7‖ := by
    rw [norm_sub_rev, h17]
    exact lt_of_le_of_lt h (by norm_num)
  rw [UCensus.norm_eq_of_sub_lt hlt, h17]

/-- `f(u) = u^A (1 − u)^B`. -/
def fv (A B : ℤ) (u : C7) : C7 := u ^ A * (1 - u) ^ B

theorem norm_fv (A B : ℤ) {u : C7} (hu : ‖u‖ = 1) (h1 : ‖1 - u‖ = 1) : ‖fv A B u‖ = 1 := by
  unfold fv
  rw [norm_mul, unit_zpow hu A, unit_zpow h1 B, one_mul]

/-- **The Frobenius congruence**: `f(u⁷) ≡ f(u)⁷ (mod 7)`. -/
theorem fv_frob (A B : ℤ) {u : C7} (hu : ‖u‖ = 1) (h1 : ‖1 - u‖ = 1) :
    ‖fv A B (u ^ 7) - fv A B u ^ 7‖ ≤ 7⁻¹ := by
  have h7 := one_sub_pow7_unit hu h1
  have hu7 : ‖u ^ 7‖ = 1 := unit_pow hu 7
  have h17 : ‖(1 - u) ^ 7‖ = 1 := unit_pow h1 7
  have e : fv A B (u ^ 7) - fv A B u ^ 7 =
      (u ^ 7) ^ A * ((1 - u ^ 7) ^ B - ((1 - u) ^ 7) ^ B) := by
    unfold fv
    rw [mul_pow, zpow_pow_comm u A 7, zpow_pow_comm (1 - u) B 7]
    ring
  have hd : ‖(1 - u ^ 7) - (1 - u) ^ 7‖ ≤ 7⁻¹ := by
    rw [norm_sub_rev]
    exact frob7 (le_of_eq hu)
  rw [e]
  exact small_mul (le_of_eq (unit_zpow hu7 A)) ((zpow_sub_le h7 h17 B).trans hd)

/-- If `f(u)⁷ ≡ 1 (mod 7)`, then `f(u^{7^j}) ≡ 1 (mod 7)` for all `j ≥ 1`. -/
theorem fv_iter (A B : ℤ) {u : C7} (hu : ‖u‖ = 1) (h1 : ‖1 - u‖ = 1)
    (h : ‖fv A B u ^ 7 - 1‖ ≤ 7⁻¹) :
    ∀ j : ℕ, ‖1 - u ^ 7 ^ (j + 1)‖ = 1 ∧ ‖fv A B (u ^ 7 ^ (j + 1)) - 1‖ ≤ 7⁻¹
  | 0 => by
    have e0 : u ^ 7 ^ (0 + 1) = u ^ 7 := by rw [zero_add, pow_one]
    rw [e0]
    refine ⟨one_sub_pow7_unit hu h1, ?_⟩
    have e : fv A B (u ^ 7) - 1 = (fv A B (u ^ 7) - fv A B u ^ 7) + (fv A B u ^ 7 - 1) := by
      ring
    rw [e]
    exact nle_add (fv_frob A B hu h1) h
  | j + 1 => by
    obtain ⟨hv1, hvF⟩ := fv_iter A B hu h1 h j
    have hv : ‖u ^ 7 ^ (j + 1)‖ = 1 := unit_pow hu _
    have e7 : u ^ 7 ^ (j + 1 + 1) = (u ^ 7 ^ (j + 1)) ^ 7 := pow_seven_succ u (j + 1)
    rw [e7]
    refine ⟨one_sub_pow7_unit hv hv1, ?_⟩
    have hF7 : ‖fv A B (u ^ 7 ^ (j + 1)) ^ 7 - 1‖ ≤ 7⁻¹ := pow7_one_le (by norm_num) hvF
    have e : fv A B ((u ^ 7 ^ (j + 1)) ^ 7) - 1 =
        (fv A B ((u ^ 7 ^ (j + 1)) ^ 7) - fv A B (u ^ 7 ^ (j + 1)) ^ 7) +
          (fv A B (u ^ 7 ^ (j + 1)) ^ 7 - 1) := by ring
    rw [e]
    exact nle_add (fv_frob A B hv hv1) hF7

/-! ## The first-order expansion -/

/-- **The first-order expansion** of `f` at a base point `b` with `b`, `1 − b` units:
`f(b + e) = f(b) (1 + e (A/b − B/(1 − b))) + O(e²)`. -/
theorem fv_taylor (A B : ℤ) {b e : C7} (hb : ‖b‖ = 1) (h1 : ‖1 - b‖ = 1) (he : ‖e‖ < 1) :
    ‖fv A B (b + e) - fv A B b * (1 + e * ((A : C7) * b⁻¹ - (B : C7) * (1 - b)⁻¹))‖ ≤
      ‖e‖ ^ 2 := by
  have hA := zpow_lin hb he A
  have hne : ‖-e‖ < 1 := by
    rw [norm_neg]
    exact he
  have hB := zpow_lin h1 hne B
  rw [norm_neg] at hB
  have e1 : 1 - b + -e = 1 - (b + e) := by ring
  rw [e1] at hB
  obtain ⟨R1, hR1⟩ : ∃ R1 : C7, R1 = (b + e) ^ A - b ^ A * (1 + (A : C7) * (e * b⁻¹)) :=
    ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R2 : C7,
      R2 = (1 - (b + e)) ^ B - (1 - b) ^ B * (1 + (B : C7) * (-e * (1 - b)⁻¹)) := ⟨_, rfl⟩
  rw [← hR1] at hA
  rw [← hR2] at hB
  have nbA : ‖b ^ A‖ = 1 := unit_zpow hb A
  have nbB : ‖(1 - b) ^ B‖ = 1 := unit_zpow h1 B
  have nbi : ‖b⁻¹‖ = 1 := unit_inv hb
  have n1i : ‖(1 - b)⁻¹‖ = 1 := unit_inv h1
  have he1 : ‖e‖ ≤ 1 := he.le
  have h1e : ‖1 - (b + e)‖ = 1 := by
    have hlt : ‖(1 - (b + e)) - (1 - b)‖ < ‖1 - b‖ := by
      have e3 : (1 - (b + e)) - (1 - b) = -e := by ring
      rw [e3, norm_neg, h1]
      exact he
    rw [UCensus.norm_eq_of_sub_lt hlt, h1]
  have nX2 : ‖(1 - (b + e)) ^ B‖ = 1 := unit_zpow h1e B
  have key : fv A B (b + e) - fv A B b * (1 + e * ((A : C7) * b⁻¹ - (B : C7) * (1 - b)⁻¹)) =
      R1 * (1 - (b + e)) ^ B + b ^ A * (1 + (A : C7) * (e * b⁻¹)) * R2 -
        b ^ A * (1 - b) ^ B * ((A : C7) * (B : C7) * b⁻¹ * (1 - b)⁻¹ * e ^ 2) := by
    unfold fv
    rw [hR1, hR2]
    ring
  have h1α : ‖1 + (A : C7) * (e * b⁻¹)‖ ≤ 1 :=
    i_add i_one (i_mul (norm_int_le A) (i_mul he1 (le_of_eq nbi)))
  have t1 : ‖R1 * (1 - (b + e)) ^ B‖ ≤ ‖e‖ ^ 2 := mul_small hA (le_of_eq nX2)
  have t2 : ‖b ^ A * (1 + (A : C7) * (e * b⁻¹)) * R2‖ ≤ ‖e‖ ^ 2 :=
    small_mul (i_mul (le_of_eq nbA) h1α) hB
  have t3 : ‖b ^ A * (1 - b) ^ B * ((A : C7) * (B : C7) * b⁻¹ * (1 - b)⁻¹ * e ^ 2)‖ ≤
      ‖e‖ ^ 2 :=
    small_mul (i_mul (le_of_eq nbA) (le_of_eq nbB))
      (small_mul (i_mul (i_mul (i_mul (norm_int_le A) (norm_int_le B)) (le_of_eq nbi))
        (le_of_eq n1i)) (le_of_eq (norm_pow e 2)))
  rw [key]
  exact le_sub (nle_add t1 t2) t3

end NahmDR.Frob24
