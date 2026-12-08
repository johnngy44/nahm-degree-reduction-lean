import NahmDR.Frob24b
import NahmDR.Per24

/-!
# The boundary pairs: no deep place

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.6
("Deep-entry conclusion") and the first sentence of Section 24.16: "The deep-entry argument
above excludes a deep place for the three boundary matrix directions."

The matrix is `a = tp`, `b = 1 + tq`, `d = t` with `v(t) ≥ 1` and `p, q` integral at `7`; the
matrix direction is `(p̄ : q̄ : 1)`. The boundary directions are `(0 : 0 : 1)` and
`(1 : −1 : 1)` (the third one is the transpose of the first). A point `(x, y)` of `ℂ₇²`
satisfies the Nahm equations with `x, 1 − x, y, 1 − y` units (`BDeep`). Put `X = x/(1 − x)`,
`Y = y/(1 − y)`, `σ = x + y − 1` and `D = (a + X)(d + Y) − b²`. A place is *deep* if
`‖D‖ < ‖t‖`. Then:

* `D = (XY − 1) + t L₀ + t²(p − q²)` with `L₀ = pY + X − 2q`, and `L₀` is a unit for a boundary
  direction (`L₀ ≡ X`, respectively `X L₀ ≡ (1 + X)²`). Hence `‖XY − 1‖ = ‖t‖`, and
  `‖σ‖ = ‖t‖` because `XY − 1 = σ(1 + X)(1 + Y)`.
* `BDeep.ints`: `‖t‖ = 7^{-(k+1)}`, `α = A 7^{k+1}`, `β − m = B 7^{k+1}`, `δ = D 7^{k+1}` with
  `D` prime to `7`, `A = Dp`, `B = Dq` in `ℤ₇`.
* The units `W₁ = x^A y^B`, `W₂ = x^B y^D` satisfy `Wᵢ^{7^{k+1}} = (1 − σ/y)^m`,
  `(1 − σ/x)^m` (`W1_pow`, `W2_pow`), so `v(Wᵢ^{7^{k+1}} − 1) = k + 1` and Lemma 24.2 gives
  `v(Wᵢ − 1) = 1/7` (`val_seventh`), provided the valuations of the `Wᵢ − 1` have denominators
  at most `41`.
* Lemma 24.3 (`Frob24.frob_restriction_val`) gives `‖y(Ay − Bx)⁷ − x(By − Dx)⁷‖ < 1`. For the
  two boundary directions this expression is a unit: it is `D⁷` times `y F₁⁷ + x F₂⁷` with
  `F₁ = py − qx`, `F₂ = x − qy`, and either `F₁ ≡ 0`, `F₂ ≡ x`, or `F₁ ≡ F₂ ≡ 1`.

`BDeep.not_deep` is the statement at a point of `ℂ₇²`; `deep_emb` is the statement at an
embedding of a number field of degree at most `41` (the degree bound enters only through the
denominators of valuations, `Ram24.val_denom_emb`; the period of the residue of `x` comes from
`Per24.period_emb`). Theorem 24.1 is not used for the boundary directions.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.FlatExtra NahmDR.ProdExtra NahmDR.Gauss7
  NahmDR.Val7 NahmDR.Ram24 NahmDR.Frob24 NahmDR.Ncap NahmDR.Thm221

open NahmDR.Cubic22 (i_add i_neg i_sub i_mul i_pow i_one n2 n3)

namespace NahmDR.BPDeep

/-! ## Small lemmas -/

theorem unit_mul {a b : C7} (ha : ‖a‖ = 1) : ‖a * b‖ = ‖b‖ := by rw [norm_mul, ha, one_mul]

theorem mul_unit {a b : C7} (hb : ‖b‖ = 1) : ‖a * b‖ = ‖a‖ := by rw [norm_mul, hb, mul_one]

/-- An integer of norm at most `7^{-K}` is divisible by `7^K`. -/
theorem int_div {n : ℤ} {K : ℕ} (h : ‖(n : C7)‖ ≤ (7⁻¹ : ℝ) ^ K) :
    ∃ A : ℤ, n = A * ((7 ^ K : ℕ) : ℤ) := by
  by_cases hn : n = 0
  · exact ⟨0, by rw [hn, zero_mul]⟩
  · obtain ⟨e, N, hN, uN⟩ := int_factor hn
    have nn : ‖(n : C7)‖ = (7⁻¹ : ℝ) ^ e := by
      rw [hN, cast_factor, norm_mul, uN, one_mul, norm_seven_pow]
    have hKe : K ≤ e := by
      by_contra hcon
      have hlt : e < K := not_le.mp hcon
      have h1 : (7⁻¹ : ℝ) ^ K < (7⁻¹ : ℝ) ^ e :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt
      rw [nn] at h
      exact absurd h (not_le.mpr h1)
    obtain ⟨j, hj⟩ : ∃ j : ℕ, e = j + K := ⟨e - K, by omega⟩
    refine ⟨N * ((7 ^ j : ℕ) : ℤ), ?_⟩
    rw [hN, hj, pow_add, Nat.cast_mul, mul_assoc]

/-! ## The Nahm equations in terms of `σ = x + y − 1` -/

/-- The second Nahm equation: `(1 − σ/x)^m = x^{β − m} y^δ`. -/
theorem first_id {x y : C7} {m : ℕ} {β δ : ℤ} (hx0 : x ≠ 0)
    (E2 : (1 - y) ^ m = x ^ β * y ^ δ) :
    (1 - (x + y - 1) / x) ^ m = x ^ (β - (m : ℤ)) * y ^ δ := by
  have hs : x * ((x + y - 1) / x) = x + y - 1 := by
    rw [mul_comm]
    exact div_mul_cancel₀ (x + y - 1) hx0
  have e1 : 1 - y = x * (1 - (x + y - 1) / x) := by
    rw [mul_sub, mul_one, hs]
    ring
  have h := E2
  rw [e1, mul_pow] at h
  have e2 : x ^ (m : ℤ) * x ^ (β - (m : ℤ)) = x ^ β := by
    rw [← zpow_add₀ hx0]
    congr 1
    ring
  rw [zpow_natCast] at e2
  rw [← e2, mul_assoc] at h
  exact mul_left_cancel₀ (pow_ne_zero m hx0) h

/-- The first Nahm equation: `(1 − σ/y)^m = x^α y^{β − m}`. -/
theorem second_id {x y : C7} {m : ℕ} {α β : ℤ} (hy0 : y ≠ 0)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) :
    (1 - (x + y - 1) / y) ^ m = x ^ α * y ^ (β - (m : ℤ)) := by
  have hs : y * ((x + y - 1) / y) = x + y - 1 := by
    rw [mul_comm]
    exact div_mul_cancel₀ (x + y - 1) hy0
  have e1 : 1 - x = y * (1 - (x + y - 1) / y) := by
    rw [mul_sub, mul_one, hs]
    ring
  have h := E1
  rw [e1, mul_pow] at h
  have e2 : y ^ (m : ℤ) * y ^ (β - (m : ℤ)) = y ^ β := by
    rw [← zpow_add₀ hy0]
    congr 1
    ring
  rw [zpow_natCast] at e2
  rw [← e2, mul_left_comm] at h
  exact mul_left_cancel₀ (pow_ne_zero m hy0) h

/-- `W₁^{7^K} = (1 − σ/y)^m` for `W₁ = x^A y^B`. -/
theorem W1_pow {x y : C7} {m : ℕ} {α β : ℤ} (hy0 : y ≠ 0) (E1 : (1 - x) ^ m = x ^ α * y ^ β)
    {K : ℕ} {A B : ℤ} (hα : α = A * ((7 ^ K : ℕ) : ℤ))
    (hβ : β - (m : ℤ) = B * ((7 ^ K : ℕ) : ℤ)) :
    (x ^ A * y ^ B) ^ 7 ^ K = (1 - (x + y - 1) / y) ^ m := by
  have e1 : x ^ α = (x ^ A) ^ 7 ^ K := by
    rw [hα, zpow_mul, zpow_natCast]
  have e2 : y ^ (β - (m : ℤ)) = (y ^ B) ^ 7 ^ K := by
    rw [hβ, zpow_mul, zpow_natCast]
  rw [second_id hy0 E1, e1, e2, mul_pow]

/-- `W₂^{7^K} = (1 − σ/x)^m` for `W₂ = x^B y^D`. -/
theorem W2_pow {x y : C7} {m : ℕ} {β δ : ℤ} (hx0 : x ≠ 0) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    {K : ℕ} {B D : ℤ} (hβ : β - (m : ℤ) = B * ((7 ^ K : ℕ) : ℤ))
    (hδ : δ = D * ((7 ^ K : ℕ) : ℤ)) :
    (x ^ B * y ^ D) ^ 7 ^ K = (1 - (x + y - 1) / x) ^ m := by
  have e1 : x ^ (β - (m : ℤ)) = (x ^ B) ^ 7 ^ K := by
    rw [hβ, zpow_mul, zpow_natCast]
  have e2 : y ^ δ = (y ^ D) ^ 7 ^ K := by
    rw [hδ, zpow_mul, zpow_natCast]
  rw [first_id hx0 E2, e1, e2, mul_pow]

/-- `‖(1 − s/u)^m − 1‖ = ‖s‖` for a unit `u` and `m` prime to `7`. -/
theorem norm_U {s u : C7} {m : ℕ} (hm : Nat.Coprime 7 m) (hs : ‖s‖ < 1) (hu : ‖u‖ = 1) :
    ‖(1 - s / u) ^ m - 1‖ = ‖s‖ := by
  have um : ‖(((m : ℕ) : ℤ) : C7)‖ = 1 := by
    rw [Int.cast_natCast]
    exact C7.norm_natCast_eq_one hm
  have nd : ‖-(s / u)‖ = ‖s‖ := by rw [norm_neg, norm_div, hu, div_one]
  have h1 : ‖-(s / u)‖ < 1 := by
    rw [nd]
    exact hs
  have h := zpow_unit h1 um
  rw [zpow_natCast, nd] at h
  have e : (1 : C7) + -(s / u) = 1 - s / u := by ring
  rw [e] at h
  exact h

/-- **Lemma 24.2 for the units `Wᵢ`**: if `W^{7^{k+1}} = U` with `‖U − 1‖ = 7^{-(k+1)}` and
the valuation of `W − 1` has a denominator at most `41`, then `v(W − 1) = 1/7`. -/
theorem val_seventh {W U : C7} {k : ℕ} (uW : ‖W‖ = 1) (e : W ^ 7 ^ (k + 1) = U)
    (hU : ‖U - 1‖ = (7⁻¹ : ℝ) ^ (k + 1))
    (hden : W - 1 ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 41 ∧ ∃ N : ℤ, (n : ℝ) * val (W - 1) = (N : ℝ)) :
    W - 1 ≠ 0 ∧ val (W - 1) = 1 / 7 := by
  have hpos : (0 : ℝ) < (7⁻¹ : ℝ) ^ (k + 1) := by positivity
  have hlt1 : (7⁻¹ : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hn : ‖W ^ 7 ^ (k + 1) - 1‖ = (7⁻¹ : ℝ) ^ (k + 1) := by
    rw [e]
    exact hU
  have h0 : W - 1 ≠ 0 := by
    intro h
    have hW : W = 1 := sub_eq_zero.mp h
    rw [hW, one_pow, sub_self, norm_zero] at hn
    exact absurd hn hpos.ne
  have h1 : ‖W - 1‖ < 1 := by
    refine pu_of_pow (le_of_eq uW) (k + 1) ?_
    rw [hn]
    exact hlt1
  have hn7 : ‖W ^ 7 ^ (k + 1) - 1‖ = ‖(7 : C7) ^ (k + 1)‖ := by
    rw [hn, norm_seven_pow]
  have hv : val (W ^ 7 ^ (k + 1) - 1) = ((k + 1 : ℕ) : ℝ) :=
    (val_eq_of_norm_eq hn7).trans (val_seven_pow (k + 1))
  obtain ⟨n, hn1, hn41, N, hN⟩ := hden h0
  exact ⟨h0, ram_seventh h0 h1 (by omega) hv hn1 hn41 hN⟩

/-! ## A point of a boundary pair -/

/-- The data at a point: the matrix `a = tp`, `b = 1 + tq`, `d = t` (`α = am`, `β = bm`,
`δ = dm`, `m` prime to `7`, `‖t‖ < 1`, `p, q` integral), and a solution `(x, y)` of the Nahm
equations with `x, 1 − x, y, 1 − y` units. -/
structure BDeep (t p q : C7) (m : ℕ) (α β δ : ℤ) (x y : C7) : Prop where
  hm : Nat.Coprime 7 m
  hα : t * p * (m : C7) = (α : C7)
  hβ : (1 + t * q) * (m : C7) = (β : C7)
  hδ : t * (m : C7) = (δ : C7)
  ht : ‖t‖ < 1
  ht0 : t ≠ 0
  ha : ‖p‖ ≤ 1
  hb : ‖q‖ ≤ 1
  ux : ‖x‖ = 1
  u1x : ‖1 - x‖ = 1
  uy : ‖y‖ = 1
  u1y : ‖1 - y‖ = 1
  E1 : (1 - x) ^ m = x ^ α * y ^ β
  E2 : (1 - y) ^ m = x ^ β * y ^ δ

section Point

variable {t p q : C7} {m : ℕ} {α β δ : ℤ} {x y : C7}

/-- The exponents: `‖t‖ = 7^{-(k+1)}`, `α = A 7^{k+1}`, `β − m = B 7^{k+1}`, `δ = D 7^{k+1}`
with `D` prime to `7`, and `A = Dp`, `B = Dq`. -/
theorem BDeep.ints (S : BDeep t p q m α β δ x y) :
    ∃ (k : ℕ) (A B D : ℤ), ‖t‖ = (7⁻¹ : ℝ) ^ (k + 1) ∧ ‖(D : C7)‖ = 1 ∧
      α = A * ((7 ^ (k + 1) : ℕ) : ℤ) ∧ β - (m : ℤ) = B * ((7 ^ (k + 1) : ℕ) : ℤ) ∧
      δ = D * ((7 ^ (k + 1) : ℕ) : ℤ) ∧ (A : C7) = (D : C7) * p ∧
      (B : C7) = (D : C7) * q := by
  have um : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one S.hm
  have hm0 : (m : C7) ≠ 0 := ne_zero_of_unit um
  -- `δ`
  have hδC : (δ : C7) ≠ 0 := by
    rw [← S.hδ]
    exact mul_ne_zero S.ht0 hm0
  have hδ0 : δ ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hδC
    exact hδC rfl
  obtain ⟨K, D, hD, uD⟩ := int_factor hδ0
  have nδ : ‖(δ : C7)‖ = (7⁻¹ : ℝ) ^ K := by
    rw [hD, cast_factor, norm_mul, uD, one_mul, norm_seven_pow]
  have nt : ‖t‖ = (7⁻¹ : ℝ) ^ K := by
    rw [← nδ, ← S.hδ, norm_mul, um, mul_one]
  have hK : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · exfalso
      have h1 := S.ht
      rw [nt, h, pow_zero] at h1
      exact lt_irrefl _ h1
    · omega
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, K = k + 1 := ⟨K - 1, by omega⟩
  -- `α`
  have hαC : (α : C7) = (δ : C7) * p := by
    rw [← S.hα, ← S.hδ]
    ring
  have nα : ‖(α : C7)‖ ≤ (7⁻¹ : ℝ) ^ (k + 1) := by
    rw [hαC, ← nδ]
    exact mul_small le_rfl S.ha
  obtain ⟨A, hA⟩ := int_div nα
  -- `β − m`
  have hβC : ((β - (m : ℤ) : ℤ) : C7) = (δ : C7) * q := by
    rw [Int.cast_sub, Int.cast_natCast, ← S.hβ, ← S.hδ]
    ring
  have nβ : ‖((β - (m : ℤ) : ℤ) : C7)‖ ≤ (7⁻¹ : ℝ) ^ (k + 1) := by
    rw [hβC, ← nδ]
    exact mul_small le_rfl S.hb
  obtain ⟨B, hB⟩ := int_div nβ
  have h7 : (7 : C7) ^ (k + 1) ≠ 0 := seven_pow_ne_zero (k + 1)
  refine ⟨k, A, B, D, nt, uD, hA, hB, hD, ?_, ?_⟩
  · have e : (A : C7) * (7 : C7) ^ (k + 1) = (D : C7) * p * (7 : C7) ^ (k + 1) := by
      rw [← cast_factor, ← hA, hαC, hD, cast_factor]
      ring
    exact mul_right_cancel₀ h7 e
  · have e : (B : C7) * (7 : C7) ^ (k + 1) = (D : C7) * q * (7 : C7) ^ (k + 1) := by
      rw [← cast_factor, ← hB, hβC, hD, cast_factor]
      ring
    exact mul_right_cancel₀ h7 e

set_option maxHeartbeats 1000000 in
/-- **No deep point for a boundary direction.** For the matrix directions `(0 : 0 : 1)` and
`(1 : −1 : 1)`, the determinant `D = (a + X)(d + Y) − b²` satisfies `‖t‖ ≤ ‖D‖`, provided the
valuations of the elements `x^{N₁} y^{N₂} − 1` have denominators at most `41` and the residue
of `x` is fixed by an iterate of the seventh-power map. -/
theorem BDeep.not_deep (S : BDeep t p q m α β δ x y)
    (hdir : (‖p‖ < 1 ∧ ‖q‖ < 1) ∨ (‖p - 1‖ < 1 ∧ ‖q + 1‖ < 1))
    (hden : ∀ N1 N2 : ℤ, x ^ N1 * y ^ N2 - 1 ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 41 ∧ ∃ N : ℤ, (n : ℝ) * val (x ^ N1 * y ^ N2 - 1) = (N : ℝ))
    {f : ℕ} (hper : ‖x ^ 7 ^ (f + 1) - x‖ < 1) :
    ‖t‖ ≤ ‖(t * p + x / (1 - x)) * (t + y / (1 - y)) - (1 + t * q) ^ 2‖ := by
  by_contra hcon
  have hD : ‖(t * p + x / (1 - x)) * (t + y / (1 - y)) - (1 + t * q) ^ 2‖ < ‖t‖ :=
    not_le.mp hcon
  have hx0 : x ≠ 0 := ne_zero_of_unit S.ux
  have hy0 : y ≠ 0 := ne_zero_of_unit S.uy
  have h1x : 1 - x ≠ 0 := ne_zero_of_unit S.u1x
  have h1y : 1 - y ≠ 0 := ne_zero_of_unit S.u1y
  have ht0 : 0 < ‖t‖ := norm_pos_iff.mpr S.ht0
  -- the units `X`, `Y`
  obtain ⟨X, hXd⟩ : ∃ X : C7, X = x / (1 - x) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : C7, Y = y / (1 - y) := ⟨_, rfl⟩
  rw [← hXd, ← hYd] at hD
  have hXx : X * (1 - x) = x := by
    rw [hXd]
    exact div_mul_cancel₀ x h1x
  have hYy : Y * (1 - y) = y := by
    rw [hYd]
    exact div_mul_cancel₀ y h1y
  have uX : ‖X‖ = 1 := by rw [hXd, norm_div, S.ux, S.u1x, div_one]
  have uY : ‖Y‖ = 1 := by rw [hYd, norm_div, S.uy, S.u1y, div_one]
  have h1X : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have u1X : ‖1 + X‖ = 1 := by
    have h := congrArg norm h1X
    rw [norm_mul, S.u1x, mul_one, norm_one] at h
    exact h
  -- the determinant
  obtain ⟨L0, hL0⟩ : ∃ L0 : C7, L0 = p * Y + X - 2 * q := ⟨_, rfl⟩
  have hdet : (t * p + X) * (t + Y) - (1 + t * q) ^ 2 =
      (X * Y - 1) + t * L0 + t ^ 2 * (p - q ^ 2) := by
    rw [hL0]
    ring
  have nc : ‖p - q ^ 2‖ ≤ 1 := i_sub S.ha (i_pow S.hb 2)
  have nL : ‖L0‖ ≤ 1 := by
    rw [hL0]
    exact i_sub (i_add (i_mul S.ha (le_of_eq uY)) (le_of_eq uX)) (i_mul n2 S.hb)
  have nt2 : ‖t ^ 2 * (p - q ^ 2)‖ < ‖t‖ := by
    refine lt_of_le_of_lt (mul_small le_rfl nc) ?_
    rw [norm_pow, pow_two]
    calc ‖t‖ * ‖t‖ < 1 * ‖t‖ := mul_lt_mul_of_pos_right S.ht ht0
      _ = ‖t‖ := one_mul _
  -- `XY ≡ 1`
  have hXY1 : ‖X * Y - 1‖ < 1 := by
    have e : X * Y - 1 =
        ((t * p + X) * (t + Y) - (1 + t * q) ^ 2) - t * L0 - t ^ 2 * (p - q ^ 2) := by
      rw [hdet]
      ring
    rw [e]
    exact lt_sub (lt_sub (lt_trans hD S.ht) (lt_of_le_of_lt (mul_small le_rfl nL) S.ht))
      (lt_trans nt2 S.ht)
  -- `L₀` is a unit
  have uL : ‖L0‖ = 1 := by
    rcases hdir with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hlt : ‖L0 - X‖ < ‖X‖ := by
        have e : L0 - X = p * Y - 2 * q := by
          rw [hL0]
          ring
        rw [e, uX]
        exact lt_sub (lt_of_le_of_lt (mul_small le_rfl (le_of_eq uY)) hp)
          (lt_of_le_of_lt (small_mul n2 le_rfl) hq)
      rw [UCensus.norm_eq_of_sub_lt hlt, uX]
    · have hlt : ‖X * L0 - (1 + X) ^ 2‖ < ‖(1 + X) ^ 2‖ := by
        have e : X * L0 - (1 + X) ^ 2 =
            (X * Y - 1) + X * ((p - 1) * Y - 2 * (q + 1)) := by
          rw [hL0]
          ring
        rw [e, norm_pow, u1X, one_pow]
        refine nlt_add hXY1 (lt_of_le_of_lt (small_mul (le_of_eq uX) le_rfl) ?_)
        exact lt_sub (lt_of_le_of_lt (mul_small le_rfl (le_of_eq uY)) hp)
          (lt_of_le_of_lt (small_mul n2 le_rfl) hq)
      have h := UCensus.norm_eq_of_sub_lt hlt
      rw [norm_mul, uX, one_mul, norm_pow, u1X, one_pow] at h
      exact h
  -- `‖XY − 1‖ = ‖t‖`
  have ntL : ‖-(t * L0)‖ = ‖t‖ := by rw [norm_neg, norm_mul, uL, mul_one]
  have nXY : ‖X * Y - 1‖ = ‖t‖ := by
    have hlt : ‖(X * Y - 1) - -(t * L0)‖ < ‖-(t * L0)‖ := by
      have e : (X * Y - 1) - -(t * L0) =
          ((t * p + X) * (t + Y) - (1 + t * q) ^ 2) - t ^ 2 * (p - q ^ 2) := by
        rw [hdet]
        ring
      rw [e, ntL]
      exact lt_sub hD nt2
    rw [UCensus.norm_eq_of_sub_lt hlt, ntL]
  -- `‖σ‖ = ‖t‖`
  have hsXY : x + y - 1 = (X * Y - 1) * ((1 - x) * (1 - y)) := by
    linear_combination (-(Y * (1 - y))) * hXx - x * hYy
  have u11 : ‖(1 - x) * (1 - y)‖ = 1 := by rw [norm_mul, S.u1x, S.u1y, one_mul]
  have ns : ‖x + y - 1‖ = ‖t‖ := by rw [hsXY, mul_unit u11, nXY]
  have hs1 : ‖x + y - 1‖ < 1 := by
    rw [ns]
    exact S.ht
  -- the integers
  obtain ⟨k, A, B, D, nt, uD, hα, hβ, hδ, hA, hB⟩ := S.ints
  have hs : ‖x + y - 1‖ = (7⁻¹ : ℝ) ^ (k + 1) := ns.trans nt
  -- the units `W₁`, `W₂`
  have e1 := W1_pow hy0 S.E1 hα hβ
  have e2 := W2_pow hx0 S.E2 hβ hδ
  have hU1 : ‖(1 - (x + y - 1) / y) ^ m - 1‖ = (7⁻¹ : ℝ) ^ (k + 1) :=
    (norm_U S.hm hs1 S.uy).trans hs
  have hU2 : ‖(1 - (x + y - 1) / x) ^ m - 1‖ = (7⁻¹ : ℝ) ^ (k + 1) :=
    (norm_U S.hm hs1 S.ux).trans hs
  have uW1 : ‖x ^ A * y ^ B‖ = 1 := by
    rw [norm_mul, unit_zpow S.ux A, unit_zpow S.uy B, one_mul]
  have uW2 : ‖x ^ B * y ^ D‖ = 1 := by
    rw [norm_mul, unit_zpow S.ux B, unit_zpow S.uy D, one_mul]
  obtain ⟨w1, v1⟩ := val_seventh uW1 e1 hU1 (hden A B)
  obtain ⟨w2, v2⟩ := val_seventh uW2 e2 hU2 (hden B D)
  -- Lemma 24.3
  have hF := frob_restriction_val S.ux S.uy k hs A B D e1 e2 w1 w2 v1 v2 f hper
  obtain ⟨Dc, hDc⟩ : ∃ Dc : C7, Dc = (D : C7) := ⟨_, rfl⟩
  rw [hA, hB, ← hDc] at hF
  rw [← hDc] at uD
  obtain ⟨F1, hF1⟩ : ∃ F1 : C7, F1 = p * y - q * x := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F2 : C7, F2 = x - q * y := ⟨_, rfl⟩
  have hE : y * (Dc * p * y - Dc * q * x) ^ 7 - x * (Dc * q * y - Dc * x) ^ 7 =
      Dc ^ 7 * (y * F1 ^ 7 + x * F2 ^ 7) := by
    rw [hF1, hF2]
    ring
  rw [hE, unit_mul (unit_pow uD 7)] at hF
  rcases hdir with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · -- the direction `(0 : 0 : 1)`: `F₁ ≡ 0`, `F₂ ≡ x`
    have nF1 : ‖F1‖ < 1 := by
      rw [hF1]
      exact lt_sub (lt_of_le_of_lt (mul_small le_rfl (le_of_eq S.uy)) hp)
        (lt_of_le_of_lt (mul_small le_rfl (le_of_eq S.ux)) hq)
    have nF2 : ‖F2‖ = 1 := by
      have hlt : ‖F2 - x‖ < ‖x‖ := by
        have e : F2 - x = -(q * y) := by
          rw [hF2]
          ring
        rw [e, norm_neg, S.ux]
        exact lt_of_le_of_lt (mul_small le_rfl (le_of_eq S.uy)) hq
      rw [UCensus.norm_eq_of_sub_lt hlt, S.ux]
    have a1 : ‖y * F1 ^ 7‖ < 1 := by
      refine lt_of_le_of_lt (small_mul (le_of_eq S.uy) le_rfl) ?_
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) nF1 (by norm_num)
    have a2 : ‖x * F2 ^ 7‖ = 1 := by rw [unit_mul S.ux, norm_pow, nF2, one_pow]
    have hlt : ‖y * F1 ^ 7‖ < ‖x * F2 ^ 7‖ := by
      rw [a2]
      exact a1
    have hEq : ‖y * F1 ^ 7 + x * F2 ^ 7‖ = 1 := by
      rw [add_comm, nadd_of_lt hlt, a2]
    rw [hEq] at hF
    exact lt_irrefl _ hF
  · -- the direction `(1 : −1 : 1)`: `F₁ ≡ F₂ ≡ 1`
    have nF1 : ‖F1 - 1‖ < 1 := by
      have e : F1 - 1 = (p - 1) * y - (q + 1) * x + (x + y - 1) := by
        rw [hF1]
        ring
      rw [e]
      exact nlt_add (lt_sub (lt_of_le_of_lt (mul_small le_rfl (le_of_eq S.uy)) hp)
        (lt_of_le_of_lt (mul_small le_rfl (le_of_eq S.ux)) hq)) hs1
    have nF2 : ‖F2 - 1‖ < 1 := by
      have e : F2 - 1 = (x + y - 1) - (q + 1) * y := by
        rw [hF2]
        ring
      rw [e]
      exact lt_sub hs1 (lt_of_le_of_lt (mul_small le_rfl (le_of_eq S.uy)) hq)
    have b1 : ‖F1 ^ 7 - 1‖ < 1 := lt_of_le_of_lt (pow7_one_le nF1.le le_rfl) nF1
    have b2 : ‖F2 ^ 7 - 1‖ < 1 := lt_of_le_of_lt (pow7_one_le nF2.le le_rfl) nF2
    have hlt : ‖(y * F1 ^ 7 + x * F2 ^ 7) - 1‖ < ‖(1 : C7)‖ := by
      have e : (y * F1 ^ 7 + x * F2 ^ 7) - 1 =
          y * (F1 ^ 7 - 1) + x * (F2 ^ 7 - 1) + (x + y - 1) := by ring
      rw [e, norm_one]
      exact nlt_add (nlt_add (lt_of_le_of_lt (small_mul (le_of_eq S.uy) le_rfl) b1)
        (lt_of_le_of_lt (small_mul (le_of_eq S.ux) le_rfl) b2)) hs1
    have hEq := UCensus.norm_eq_of_sub_lt hlt
    rw [norm_one] at hEq
    rw [hEq] at hF
    exact lt_irrefl _ hF

end Point

/-! ## The statement at an embedding of a number field -/

section Field

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 1000000 in
/-- **No deep place for a boundary pair.** `K` is a number field of degree at most `41`,
`(x, y) ∈ K²` satisfies the Nahm equations of the matrix `(a b; b t) = (α/m, β/m; β/m, δ/m)`
with `m` prime to `7`, and `X, 1 + X, Y, 1 + Y` are global units. If `v(t) > 0` and the matrix
direction `(a/t : (b − 1)/t : 1)` reduces to `(0 : 0 : 1)` or `(1 : −1 : 1)`, then at every
embedding into `ℚ̄₇` the determinant `D = (a + X)(t + Y) − b²` satisfies `‖t‖ ≤ ‖D‖`. -/
theorem deep_emb (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq tq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : tq * m = δ) (ht0 : tq ≠ 0)
    {x y : K} (hx1 : x ≠ 1) (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ α * y ^ β)
    (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (gX : IsGlobalUnit (x / (1 - x))) (gX1 : IsGlobalUnit (1 + x / (1 - x)))
    (gY : IsGlobalUnit (y / (1 - y))) (gY1 : IsGlobalUnit (1 + y / (1 - y)))
    (σ : K →ₐ[ℚ] PadicAlgCl 7) (ht : ‖(tq : C7)‖ < 1)
    (hdir : (‖(aq : C7) / (tq : C7)‖ < 1 ∧ ‖((bq : C7) - 1) / (tq : C7)‖ < 1) ∨
      (‖(aq : C7) / (tq : C7) - 1‖ < 1 ∧ ‖((bq : C7) - 1) / (tq : C7) + 1‖ < 1)) :
    ‖(tq : C7)‖ ≤
      ‖((aq : C7) + emb σ (x / (1 - x))) * ((tq : C7) + emb σ (y / (1 - y))) -
        (bq : C7) ^ 2‖ := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  -- units at the embedding
  have aX : ‖emb σ (x / (1 - x))‖ = 1 := unit_norm_emb gX σ
  have aX1 : ‖emb σ (1 + x / (1 - x))‖ = 1 := unit_norm_emb gX1 σ
  have aY : ‖emb σ (y / (1 - y))‖ = 1 := unit_norm_emb gY σ
  have aY1 : ‖emb σ (1 + y / (1 - y))‖ = 1 := unit_norm_emb gY1 σ
  have n1x : ‖emb σ (1 - x)‖ = 1 := by
    have e : emb σ (1 + x / (1 - x)) * emb σ (1 - x) = 1 := by
      rw [← RingHom.map_mul (emb σ), h1X1, RingHom.map_one (emb σ)]
    have e2 := congrArg norm e
    rw [norm_mul, aX1, one_mul, norm_one] at e2
    exact e2
  have nx : ‖emb σ x‖ = 1 := by
    have e : emb σ (x / (1 - x)) * emb σ (1 - x) = emb σ x := by
      rw [← RingHom.map_mul (emb σ), hXx]
    have e2 := congrArg norm e
    rw [norm_mul, aX, n1x, mul_one] at e2
    exact e2.symm
  have n1y : ‖emb σ (1 - y)‖ = 1 := by
    have e : emb σ (1 + y / (1 - y)) * emb σ (1 - y) = 1 := by
      rw [← RingHom.map_mul (emb σ), h1Y1, RingHom.map_one (emb σ)]
    have e2 := congrArg norm e
    rw [norm_mul, aY1, one_mul, norm_one] at e2
    exact e2
  have ny : ‖emb σ y‖ = 1 := by
    have e : emb σ (y / (1 - y)) * emb σ (1 - y) = emb σ y := by
      rw [← RingHom.map_mul (emb σ), hYy]
    have e2 := congrArg norm e
    rw [norm_mul, aY, n1y, mul_one] at e2
    exact e2.symm
  have s1x : emb σ (1 - x) = 1 - emb σ x := by rw [map_sub (emb σ), map_one (emb σ)]
  have s1y : emb σ (1 - y) = 1 - emb σ y := by rw [map_sub (emb σ), map_one (emb σ)]
  rw [s1x] at n1x
  rw [s1y] at n1y
  have sX : emb σ (x / (1 - x)) = emb σ x / (1 - emb σ x) := by
    rw [map_div₀ (emb σ), s1x]
  have sY : emb σ (y / (1 - y)) = emb σ y / (1 - emb σ y) := by
    rw [map_div₀ (emb σ), s1y]
  -- the rational data
  have htC : (tq : C7) ≠ 0 := Rat.cast_ne_zero.mpr ht0
  have haC : (aq : C7) * m = α := by
    have h := congrArg (fun r : ℚ => (r : C7)) haq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hbC : (bq : C7) * m = β := by
    have h := congrArg (fun r : ℚ => (r : C7)) hbq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hdC : (tq : C7) * m = δ := by
    have h := congrArg (fun r : ℚ => (r : C7)) hdq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  obtain ⟨p, hp⟩ : ∃ p : C7, p = (aq : C7) / (tq : C7) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : C7, q = ((bq : C7) - 1) / (tq : C7) := ⟨_, rfl⟩
  rw [← hp, ← hq] at hdir
  have htp : (tq : C7) * p = (aq : C7) := by
    rw [hp, mul_comm]
    exact div_mul_cancel₀ _ htC
  have htq : 1 + (tq : C7) * q = (bq : C7) := by
    have e : (tq : C7) * q = (bq : C7) - 1 := by
      rw [hq, mul_comm]
      exact div_mul_cancel₀ _ htC
    rw [e]
    ring
  have hpq : ‖p‖ ≤ 1 ∧ ‖q‖ ≤ 1 := by
    rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.le, h2.le⟩
    · refine ⟨?_, ?_⟩
      · have e : p = (p - 1) + 1 := by ring
        rw [e]
        exact i_add h1.le i_one
      · have e : q = (q + 1) - 1 := by ring
        rw [e]
        exact i_sub h2.le i_one
  -- the point
  have S : BDeep (tq : C7) p q m α β δ (emb σ x) (emb σ y) := by
    refine ⟨hm, ?_, ?_, hdC, ht, htC, hpq.1, hpq.2, nx, n1x, ny, n1y, ?_, ?_⟩
    · rw [htp]
      exact haC
    · rw [htq]
      exact hbC
    · have e := congrArg (emb σ) E1
      simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
    · have e := congrArg (emb σ) E2
      simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
  -- denominators of valuations
  have hden : ∀ N1 N2 : ℤ, emb σ x ^ N1 * emb σ y ^ N2 - 1 ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 41 ∧ ∃ N : ℤ,
        (n : ℝ) * val (emb σ x ^ N1 * emb σ y ^ N2 - 1) = (N : ℝ) := by
    intro N1 N2 h0
    have e : emb σ (x ^ N1 * y ^ N2 - 1) = emb σ x ^ N1 * emb σ y ^ N2 - 1 := by
      simp only [map_sub, map_mul, map_one, map_zpow₀]
    have hw : x ^ N1 * y ^ N2 - 1 ≠ 0 := by
      intro h
      rw [h, map_zero (emb σ)] at e
      exact h0 e.symm
    obtain ⟨n, hn1, hn, N, hN⟩ := val_denom_emb σ hw
    rw [e] at hN
    exact ⟨n, hn1, hn.trans hdeg, N, hN⟩
  -- the period of the residue of `x`
  have uX1 : 1 + x / (1 - x) ≠ 0 ∧ IsIntegral ℤ (1 + x / (1 - x)) ∧
      IsIntegral ℤ (1 + x / (1 - x))⁻¹ := gX1
  have hinv : (1 + x / (1 - x))⁻¹ = 1 - x :=
    mul_left_cancel₀ uX1.1 ((mul_inv_cancel₀ uX1.1).trans h1X1.symm)
  have hi1 : IsIntegral ℤ (1 - x) := by
    rw [← hinv]
    exact uX1.2.2
  have hxi : IsIntegral ℤ x := by
    have e : x = 1 - (1 - x) := by ring
    rw [e]
    exact IsIntegral.sub isIntegral_one hi1
  obtain ⟨f, hper⟩ := Per24.period_emb σ hxi
  have h := S.not_deep hdir hden hper
  rw [htp, htq, ← sX, ← sY] at h
  exact h

end Field

end NahmDR.BPDeep
