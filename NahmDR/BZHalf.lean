import NahmDR.B0Loc
import NahmDR.FP24Log
import NahmDR.Frob24a
import NahmDR.Thm221

/-!
# Row U1.bzero.int: the half valuation at the rank-zero centre (Lemma 12.2)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 12.2 (parity
of the centre contribution): if `b ≡ 0` and `a ≡ 2, 4, 6` modulo `7`, then at any place over the
rank-zero centre `(X, Y) ≡ (-a, -d)` the element `h = a + X` has valuation `1/2`. Consequently the
number of places over the centre is even.

The paper uses the `7`-adic logarithm and the bound `e ≤ 4` on the ramification. Here the proof is
multiplicative and needs no a priori bound on `h`. Let `x₀ = a/(a - 1)`, `y₀ = d/(d - 1)` be the
rational base point (`X₀ = -a`, `Y₀ = -d`), `s = x/x₀ - 1`, `t = y/y₀ - 1`, so `‖s‖ = ‖a + X‖`,
`‖t‖ = ‖d + Y‖`. The first Nahm equation reads (`B0Loc.nahm_zero`)

  `K · (1 - X₀ s)^m (1 + s)^{-α} · (1 + t)^{-β} = 1`,   `K = (1 - x₀)^m x₀^{-α} y₀^{-β}`.

* `F_sub_one`: `‖(1 - X₀ s)^m (1 + s)^{-α} - 1‖ = ‖s‖²`, because `α + m X₀ = 0` and the quadratic
  coefficient `α (1 + X₀)/2` is a unit. So `‖a + X‖² = ‖K (1 + t)^{-β} - 1‖` (`side_rel`).
* `zpow7_dev`: `‖(1 + t)^{-β} - 1‖ ≤ max (‖t‖/7) ‖t‖⁷`, as `7 ∣ β`.
* `K_norm`: `K` is a principal unit and `K⁶ - 1 = (m ξ₁ - α ξₓ) + O(7²)` with
  `ξ₁ = (1 - x₀)⁶ - 1`, `ξₓ = x₀⁶ - 1` (`K6_dev`), and
  `(1 - x₀)(m ξ₁ - α ξₓ) = -7 m W(x₀)`, `W(z) = z - 3z² + 5z³ - 5z⁴ + 3z⁵ - z⁶`
  (`= (1 - z⁷ - (1 - z)⁷)/7`). So `‖K - 1‖ ≤ 1/7`, with equality when `W(x₀)` is a unit, that is
  when `x₀ ≡ 2, 4, 6` (`Wp_unit_two` for `a ≡ 2`).
* `boot`: the two relations `S² ≤ max (1/7) T⁷`, `T² ≤ max (1/7) S⁷` give `S², T² ≤ 1/7`; then
  `‖(1 + t)^{-β} - 1‖ < 1/7` and `‖a + X‖² = ‖K - 1‖ = 1/7` (`half_norm`).
* `even_centre`: the norm of `a + X` is a rational number, so its valuation `(#centre)/2` is an
  integer.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra NahmDR.ProdExtra NahmDR.Ncap

open NahmDR.Cubic22 (i_add i_neg i_sub i_mul i_pow i_one n2 n3)

namespace NahmDR.BZ

/-! ## Real numbers -/

/-- The bootstrap: `S² ≤ max (1/7) T⁷` and `T² ≤ max (1/7) S⁷` give `S² ≤ 1/7`. -/
theorem boot {S T : ℝ} (hS0 : 0 ≤ S) (hS1 : S < 1) (hT0 : 0 ≤ T) (hT1 : T < 1)
    (h1 : S ^ 2 ≤ max 7⁻¹ (T ^ 7)) (h2 : T ^ 2 ≤ max 7⁻¹ (S ^ 7)) : S ^ 2 ≤ 7⁻¹ := by
  rcases le_max_iff.mp h1 with h | h
  · exact h
  · by_contra hc
    have hc' : (7⁻¹ : ℝ) < S ^ 2 := not_le.mp hc
    have hT5 : T ^ 5 ≤ 1 := pow_le_one₀ hT0 hT1.le
    have hT72 : T ^ 7 ≤ T ^ 2 := by
      have e : T ^ 7 = T ^ 2 * T ^ 5 := by ring
      rw [e]
      have h3 : T ^ 2 * T ^ 5 ≤ T ^ 2 * 1 := mul_le_mul_of_nonneg_left hT5 (by positivity)
      rwa [mul_one] at h3
    have h3 : (7⁻¹ : ℝ) < T ^ 2 := lt_of_lt_of_le hc' (h.trans hT72)
    rcases le_max_iff.mp h2 with h' | h'
    · exact absurd h3 (not_lt.mpr h')
    · have hS2pos : (0 : ℝ) < S ^ 2 := lt_trans (by norm_num) hc'
      have hS5 : S ^ 5 < 1 := pow_lt_one₀ hS0 hS1 (by norm_num)
      have hS72 : S ^ 7 < S ^ 2 := by
        have e : S ^ 7 = S ^ 2 * S ^ 5 := by ring
        rw [e]
        have h4 : S ^ 2 * S ^ 5 < S ^ 2 * 1 := mul_lt_mul_of_pos_left hS5 hS2pos
        rwa [mul_one] at h4
      linarith

/-! ## The quadratic leading term -/

/-- The product of two series `2 + s p₁ + s² p₂ + s³ p₃`. -/
theorem two_series {s p1 p2 p3 q1 q2 q3 : C7} (hs : ‖s‖ ≤ 1) (h1 : ‖p1‖ ≤ 1) (h2 : ‖p2‖ ≤ 1)
    (h3 : ‖p3‖ ≤ 1) (k1 : ‖q1‖ ≤ 1) (k2 : ‖q2‖ ≤ 1) (k3 : ‖q3‖ ≤ 1) :
    ∃ R : C7, ‖R‖ ≤ 1 ∧
      (2 + s * p1 + s ^ 2 * p2 + s ^ 3 * p3) * (2 + s * q1 + s ^ 2 * q2 + s ^ 3 * q3) =
        4 + s * (2 * p1 + 2 * q1) + s ^ 2 * (2 * p2 + 2 * q2 + p1 * q1) + s ^ 3 * R := by
  refine ⟨2 * p3 + 2 * q3 + p1 * q2 + p2 * q1 + s * (p1 * q3 + p2 * q2 + p3 * q1) +
    s ^ 2 * (p2 * q3 + p3 * q2) + s ^ 3 * (p3 * q3), ?_, by ring⟩
  exact i_add (i_add (i_add (i_add (i_add (i_add (i_mul n2 h3) (i_mul n2 k3)) (i_mul h1 k2))
    (i_mul h2 k1)) (i_mul hs (i_add (i_add (i_mul h1 k3) (i_mul h2 k2)) (i_mul h3 k1))))
    (i_mul (i_pow hs 2) (i_add (i_mul h2 k3) (i_mul h3 k2)))) (i_mul (i_pow hs 3) (i_mul h3 k3))

/-- **The quadratic leading term**: if `α + m X₀ = 0` and `α (1 + X₀)` is a unit, then
`‖(1 - X₀ s)^m (1 + s)^{-α} - 1‖ = ‖s‖²` for `‖s‖ < 1`. -/
theorem F_sub_one {m : ℕ} {α : ℤ} {X0 s : C7} (hs : ‖s‖ < 1) (iX0 : ‖X0‖ ≤ 1)
    (h0 : (α : C7) + (m : C7) * X0 = 0) (hu : ‖(α : C7) * (1 + X0)‖ = 1) :
    ‖(1 - X0 * s) ^ m * (1 + s) ^ (-α) - 1‖ = ‖s‖ ^ 2 := by
  have hs1 : ‖s‖ ≤ 1 := hs.le
  have hXs : ‖-(X0 * s)‖ < 1 := by
    rw [norm_neg, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) iX0) hs
  obtain ⟨S1, hS1, e1⟩ := Val7.binom_zpow2 hXs (m : ℤ)
  obtain ⟨S2, hS2, e2⟩ := Val7.binom_zpow2 hs (-α)
  rw [zpow_natCast, Int.cast_natCast] at e1
  rw [Int.cast_neg] at e2
  have eP : (1 : C7) - X0 * s = 1 + -(X0 * s) := sub_eq_add_neg _ _
  rw [eP]
  obtain ⟨P, hP⟩ : ∃ P : C7, P = (1 + -(X0 * s)) ^ m := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : C7, Q = (1 + s) ^ (-α) := ⟨_, rfl⟩
  rw [← hP] at e1 ⊢
  rw [← hQ] at e2 ⊢
  have im : ‖(m : C7)‖ ≤ 1 := norm_nat_le m
  have iα : ‖(α : C7)‖ ≤ 1 := norm_int_le α
  have b1 : ‖-(2 * (m : C7) * X0)‖ ≤ 1 := i_neg (i_mul (i_mul n2 im) iX0)
  have b2 : ‖(m : C7) * ((m : C7) - 1) * X0 ^ 2‖ ≤ 1 :=
    i_mul (i_mul im (i_sub im i_one)) (i_pow iX0 2)
  have b3 : ‖-(X0 ^ 3 * S1)‖ ≤ 1 := i_neg (i_mul (i_pow iX0 3) hS1)
  have c1 : ‖-(2 * (α : C7))‖ ≤ 1 := i_neg (i_mul n2 iα)
  have c2 : ‖(α : C7) * ((α : C7) + 1)‖ ≤ 1 := i_mul iα (i_add iα i_one)
  have e1' : 2 * P = 2 + s * -(2 * (m : C7) * X0) + s ^ 2 * ((m : C7) * ((m : C7) - 1) * X0 ^ 2) +
      s ^ 3 * -(X0 ^ 3 * S1) := by
    rw [e1]
    ring
  have e2' : 2 * Q = 2 + s * -(2 * (α : C7)) + s ^ 2 * ((α : C7) * ((α : C7) + 1)) +
      s ^ 3 * S2 := by
    rw [e2]
    ring
  obtain ⟨R, hR, eR⟩ := two_series hs1 b1 b2 b3 c1 c2 hS2
  have eR' : 2 * P * (2 * Q) = 4 + s * (2 * -(2 * (m : C7) * X0) + 2 * -(2 * (α : C7))) +
      s ^ 2 * (2 * ((m : C7) * ((m : C7) - 1) * X0 ^ 2) + 2 * ((α : C7) * ((α : C7) + 1)) +
        -(2 * (m : C7) * X0) * -(2 * (α : C7))) + s ^ 3 * R := by
    rw [e1', e2']
    exact eR
  have key : (4 : C7) * (P * Q - 1) = s ^ 2 * (2 * ((α : C7) * (1 + X0))) + s ^ 3 * R := by
    linear_combination eR' +
      (-4 * s + s ^ 2 * (2 * ((α : C7) + (m : C7) * X0) - 2 * X0)) * h0
  have n4 : ‖((4 : ℕ) : C7)‖ = 1 := C7.norm_natCast_eq_one (by norm_num)
  rw [Nat.cast_ofNat] at n4
  have hc : ‖(2 : C7) * ((α : C7) * (1 + X0))‖ = 1 := by
    rw [norm_mul, Val7.norm_two, hu, one_mul]
  have hn : ‖s ^ 2 * (2 * ((α : C7) * (1 + X0))) + s ^ 3 * R‖ = ‖s‖ ^ 2 := by
    by_cases hs0 : s = 0
    · first
        | (rw [hs0, zero_pow two_ne_zero, zero_pow three_ne_zero, zero_mul, zero_mul, add_zero,
            norm_zero, zero_pow two_ne_zero])
        | simp [hs0]
    · have hpos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
      have hlt : ‖s ^ 3 * R‖ < ‖s ^ 2 * (2 * ((α : C7) * (1 + X0)))‖ := by
        rw [norm_mul, norm_mul, hc, mul_one, norm_pow, norm_pow]
        have h3 : ‖s‖ ^ 3 * ‖R‖ ≤ ‖s‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hR (by positivity)
        rw [mul_one] at h3
        have h4 : ‖s‖ ^ 3 < ‖s‖ ^ 2 := by
          have e3 : ‖s‖ ^ 3 = ‖s‖ ^ 2 * ‖s‖ := by ring
          rw [e3]
          have h5 : ‖s‖ ^ 2 * ‖s‖ < ‖s‖ ^ 2 * 1 := mul_lt_mul_of_pos_left hs (pow_pos hpos 2)
          rwa [mul_one] at h5
        exact lt_of_le_of_lt h3 h4
      rw [nadd_of_lt hlt, norm_mul, hc, mul_one, norm_pow]
  have e4 : ‖P * Q - 1‖ = ‖(4 : C7) * (P * Q - 1)‖ := by rw [norm_mul, n4, one_mul]
  rw [e4, key, hn]

/-! ## Powers by multiples of seven -/

/-- `‖(1 + a)⁷ - 1‖ ≤ max (‖a‖/7) ‖a‖⁷`. -/
theorem pow7_dev {a : C7} (ha : ‖a‖ ≤ 1) {r : ℝ} (h1 : 7⁻¹ * ‖a‖ ≤ r) (h2 : ‖a‖ ^ 7 ≤ r) :
    ‖(1 + a) ^ 7 - 1‖ ≤ r := by
  rw [seven_identity]
  refine nle_add ?_ ?_
  · rw [norm_mul, C7.norm_seven, norm_mul]
    have hP := norm_septic_le ha
    have h3 : ‖a‖ * ‖(1 + 3 * a + 5 * a ^ 2 + 5 * a ^ 3 + 3 * a ^ 4 + a ^ 5 : C7)‖ ≤ ‖a‖ * 1 :=
      mul_le_mul_of_nonneg_left hP (norm_nonneg _)
    rw [mul_one] at h3
    exact (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans h1
  · rw [norm_pow]
    exact h2

/-- **A power by a multiple of `7`** of a principal unit. -/
theorem zpow7_dev {a : C7} (ha : ‖a‖ < 1) {r : ℝ} (hr : r < 1) (h1 : 7⁻¹ * ‖a‖ ≤ r)
    (h2 : ‖a‖ ^ 7 ≤ r) {β : ℤ} (hβ : (7 : ℤ) ∣ β) : ‖(1 + a) ^ β - 1‖ ≤ r := by
  have hw : ‖(1 + a) ^ 7 - 1‖ ≤ r := pow7_dev ha.le h1 h2
  have hw1 : ‖(1 + a) ^ 7 - 1‖ < 1 := lt_of_le_of_lt hw hr
  have hu : ‖(1 + a) ^ 7‖ = 1 := norm_eq_one_of_norm_sub_one_lt hw1
  obtain ⟨k, rfl⟩ := hβ
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [show (7 : ℤ) * (j : ℤ) = ((7 * j : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul]
    exact (norm_pow_sub_one_le hw1 j).trans hw
  · have hu' : ‖(1 + a) ^ (7 * j)‖ = 1 := by rw [pow_mul, norm_pow, hu, one_pow]
    rw [show (7 : ℤ) * -(j : ℤ) = -((7 * j : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      norm_inv_sub_one hu', pow_mul]
    exact (norm_pow_sub_one_le hw1 j).trans hw

/-! ## The constant of the first Nahm series -/

/-- Fermat for a rational unit. -/
theorem rat_pow_six {q : ℚ} (hq : ‖(q : C7)‖ = 1) : ‖(q : C7) ^ 6 - 1‖ ≤ 7⁻¹ := by
  have nR : ‖(q : C7)‖ = ‖(q : ℚ_[7])‖ := by rw [← map_ratCast ιQ, norm_ιQ]
  have hq' : ‖(q : ℚ_[7])‖ = 1 := by rw [← nR]; exact hq
  have h := End24.padic_pow_six hq'
  have e : (q : C7) ^ 6 - 1 = ιQ ((q : ℚ_[7]) ^ 6 - 1) := by
    rw [map_sub, map_pow, map_one, map_ratCast]
  rw [e, norm_ιQ]
  exact h

/-- **The sixth power of the constant** of the first Nahm series at a base point `(x₀, y₀)` whose
sixth powers are `≡ 1` modulo `7`: `K⁶ - 1 = m ξ₁ - α ξₓ + O(7²)`. -/
theorem K6_dev {m : ℕ} {α β : ℤ} {x0 y0 : C7} (hx : ‖x0 ^ 6 - 1‖ ≤ 7⁻¹)
    (h1x : ‖(1 - x0) ^ 6 - 1‖ ≤ 7⁻¹) (hy : ‖y0 ^ 6 - 1‖ ≤ 7⁻¹) (hβ : (7 : ℤ) ∣ β) :
    ‖((1 - x0) ^ m * x0 ^ (-α) * y0 ^ (-β)) ^ 6 - 1 -
        ((m : C7) * ((1 - x0) ^ 6 - 1) - (α : C7) * (x0 ^ 6 - 1))‖ ≤ 7⁻¹ ^ 2 := by
  have h7 : (7⁻¹ : ℝ) < 1 := by norm_num
  have h70 : (0 : ℝ) ≤ 7⁻¹ := by norm_num
  have e77 : (7⁻¹ : ℝ) ^ 2 = 7⁻¹ * 7⁻¹ := sq _
  have e1 : ((1 - x0) ^ m) ^ 6 = ((1 - x0) ^ 6) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
  have e2 : (x0 ^ (-α)) ^ 6 = (x0 ^ 6) ^ (-α) := Frob24.zpow_pow_comm x0 (-α) 6
  have e3 : (y0 ^ (-β)) ^ 6 = (y0 ^ 6) ^ (-β) := Frob24.zpow_pow_comm y0 (-β) 6
  rw [mul_pow, mul_pow, e1, e2, e3]
  obtain ⟨u, hu⟩ : ∃ u : C7, u = (1 - x0) ^ 6 - 1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : C7, w = x0 ^ 6 - 1 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : C7, z = y0 ^ 6 - 1 := ⟨_, rfl⟩
  have eu : (1 - x0) ^ 6 = 1 + u := by rw [hu]; ring
  have ew : x0 ^ 6 = 1 + w := by rw [hw]; ring
  have ez : y0 ^ 6 = 1 + z := by rw [hz]; ring
  rw [← hu] at h1x
  rw [← hw] at hx
  rw [← hz] at hy
  rw [← hu, ← hw, eu, ew, ez]
  have su : ‖u‖ < 1 := lt_of_le_of_lt h1x h7
  have sw : ‖w‖ < 1 := lt_of_le_of_lt hx h7
  have sz : ‖z‖ < 1 := lt_of_le_of_lt hy h7
  have A := Frob24.one_add_zpow su (m : ℤ)
  rw [zpow_natCast, Int.cast_natCast] at A
  have B := Frob24.one_add_zpow sw (-α)
  rw [Int.cast_neg] at B
  have Cz := Frob24.one_add_zpow sz (-β)
  have A1 := Frob24.one_add_zpow_le su (m : ℤ)
  rw [zpow_natCast] at A1
  have B1 := Frob24.one_add_zpow_le sw (-α)
  have nu1 : ‖1 + u‖ = 1 := by
    have h := nadd_of_lt (x := 1) (y := u) (by rwa [norm_one])
    rwa [norm_one] at h
  have nw1 : ‖1 + w‖ = 1 := by
    have h := nadd_of_lt (x := 1) (y := w) (by rwa [norm_one])
    rwa [norm_one] at h
  obtain ⟨P, hP⟩ : ∃ P : C7, P = (1 + u) ^ m := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : C7, Q = (1 + w) ^ (-α) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : C7, T = (1 + z) ^ (-β) := ⟨_, rfl⟩
  rw [← hP] at A A1 ⊢
  rw [← hQ] at B B1 ⊢
  rw [← hT] at Cz ⊢
  have hu2 : ‖u‖ ^ 2 ≤ 7⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1x 2
  have hw2 : ‖w‖ ^ 2 ≤ 7⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hz2 : ‖z‖ ^ 2 ≤ 7⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have nβ : ‖((-β : ℤ) : C7)‖ ≤ 7⁻¹ := norm_int_dvd7 (dvd_neg.mpr hβ)
  have hT1 : ‖T - 1‖ ≤ 7⁻¹ ^ 2 := by
    have e : T - 1 = (T - 1 - ((-β : ℤ) : C7) * z) + ((-β : ℤ) : C7) * z := by ring
    rw [e]
    refine nle_add (Cz.trans hz2) ?_
    rw [norm_mul, e77]
    exact mul_le_mul nβ hy (norm_nonneg _) h70
  have hPQ : ‖(P - 1) * (Q - 1)‖ ≤ 7⁻¹ ^ 2 := by
    rw [norm_mul, e77]
    exact mul_le_mul (A1.trans h1x) (B1.trans hx) (norm_nonneg _) h70
  have nP : ‖P‖ = 1 := by rw [hP, norm_pow, nu1, one_pow]
  have nQ : ‖Q‖ = 1 := by rw [hQ, norm_zpow, nw1, one_zpow]
  have hPQT : ‖P * Q * (T - 1)‖ ≤ 7⁻¹ ^ 2 := by
    rw [norm_mul, norm_mul, nP, nQ, one_mul, one_mul]
    exact hT1
  have key : P * Q * T - 1 - ((m : C7) * u - (α : C7) * w) =
      (P - 1 - (m : C7) * u) + (Q - 1 - -(α : C7) * w) + (P - 1) * (Q - 1) +
        P * Q * (T - 1) := by
    ring
  rw [key]
  exact nle_add (nle_add (nle_add (A.trans hu2) (B.trans hw2)) hPQ) hPQT

/-- `W(z) = z - 3z² + 5z³ - 5z⁴ + 3z⁵ - z⁶ = (1 - z⁷ - (1 - z)⁷)/7`. -/
def Wp (z : C7) : C7 := z - 3 * z ^ 2 + 5 * z ^ 3 - 5 * z ^ 4 + 3 * z ^ 5 - z ^ 6

theorem seven_Wp (z : C7) : 7 * Wp z = 1 - z ^ 7 - (1 - z) ^ 7 := by
  unfold Wp
  ring

theorem Wp_int {z : C7} (hz : ‖z‖ ≤ 1) : ‖Wp z‖ ≤ 1 := by
  unfold Wp
  exact i_sub (i_add (i_sub (i_add (i_sub hz (i_mul n3 (i_pow hz 2)))
    (i_mul Val7.n5 (i_pow hz 3))) (i_mul Val7.n5 (i_pow hz 4))) (i_mul n3 (i_pow hz 5)))
    (i_pow hz 6)

/-- `W` is `1`-Lipschitz on the unit disc. -/
theorem Wp_close {z c : C7} (hz : ‖z‖ ≤ 1) (hc : ‖c‖ ≤ 1) : ‖Wp z - Wp c‖ ≤ ‖z - c‖ := by
  have e : Wp z - Wp c = (z - c) * (1 - 3 * (z + c) + 5 * (z ^ 2 + z * c + c ^ 2) -
      5 * (z ^ 3 + z ^ 2 * c + z * c ^ 2 + c ^ 3) +
      3 * (z ^ 4 + z ^ 3 * c + z ^ 2 * c ^ 2 + z * c ^ 3 + c ^ 4) -
      (z ^ 5 + z ^ 4 * c + z ^ 3 * c ^ 2 + z ^ 2 * c ^ 3 + z * c ^ 4 + c ^ 5)) := by
    unfold Wp
    ring
  have t1 : ‖z + c‖ ≤ 1 := i_add hz hc
  have t2 : ‖z ^ 2 + z * c + c ^ 2‖ ≤ 1 := i_add (i_add (i_pow hz 2) (i_mul hz hc)) (i_pow hc 2)
  have t3 : ‖z ^ 3 + z ^ 2 * c + z * c ^ 2 + c ^ 3‖ ≤ 1 :=
    i_add (i_add (i_add (i_pow hz 3) (i_mul (i_pow hz 2) hc)) (i_mul hz (i_pow hc 2)))
      (i_pow hc 3)
  have t4 : ‖z ^ 4 + z ^ 3 * c + z ^ 2 * c ^ 2 + z * c ^ 3 + c ^ 4‖ ≤ 1 :=
    i_add (i_add (i_add (i_add (i_pow hz 4) (i_mul (i_pow hz 3) hc))
      (i_mul (i_pow hz 2) (i_pow hc 2))) (i_mul hz (i_pow hc 3))) (i_pow hc 4)
  have t5 : ‖z ^ 5 + z ^ 4 * c + z ^ 3 * c ^ 2 + z ^ 2 * c ^ 3 + z * c ^ 4 + c ^ 5‖ ≤ 1 :=
    i_add (i_add (i_add (i_add (i_add (i_pow hz 5) (i_mul (i_pow hz 4) hc))
      (i_mul (i_pow hz 3) (i_pow hc 2))) (i_mul (i_pow hz 2) (i_pow hc 3)))
      (i_mul hz (i_pow hc 4))) (i_pow hc 5)
  rw [e, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact i_sub (i_add (i_sub (i_add (i_sub i_one (i_mul n3 t1)) (i_mul Val7.n5 t2))
    (i_mul Val7.n5 t3)) (i_mul n3 t4)) t5

theorem Wp_two : Wp 2 = -18 := by
  unfold Wp
  first
    | norm_num
    | ring

/-- `W(x₀)` is a unit for `x₀ ≡ 2`. -/
theorem Wp_unit_of_two {z : C7} (hz : ‖z - 2‖ < 1) : ‖Wp z‖ = 1 := by
  have n18 : ‖((18 : ℕ) : C7)‖ = 1 := C7.norm_natCast_eq_one (by norm_num)
  rw [Nat.cast_ofNat] at n18
  have hW2 : ‖Wp 2‖ = 1 := by rw [Wp_two, norm_neg, n18]
  have i2 : ‖(2 : C7)‖ ≤ 1 := n2
  have iz : ‖z‖ ≤ 1 := by
    have e : z = 2 + (z - 2) := by ring
    rw [e]
    exact i_add i2 hz.le
  have hlt : ‖Wp z - Wp 2‖ < ‖Wp 2‖ := by
    rw [hW2]
    exact lt_of_le_of_lt (Wp_close iz i2) hz
  have e : Wp z = Wp 2 + (Wp z - Wp 2) := by ring
  rw [e, nadd_of_lt hlt, hW2]

/-- **The constant is a principal unit of level one**, and exactly so when `W(x₀)` is a unit. -/
theorem K_norm {m : ℕ} {α β : ℤ} (hm : Nat.Coprime 7 m) {x0 y0 Kc : C7}
    (hx : ‖x0 ^ 6 - 1‖ ≤ 7⁻¹) (h1x : ‖(1 - x0) ^ 6 - 1‖ ≤ 7⁻¹) (hy : ‖y0 ^ 6 - 1‖ ≤ 7⁻¹)
    (hβ : (7 : ℤ) ∣ β) (n1x0 : ‖1 - x0‖ = 1) (ix0 : ‖x0‖ ≤ 1)
    (hαx : (α : C7) * (1 - x0) = -((m : C7) * x0))
    (hK : Kc = (1 - x0) ^ m * x0 ^ (-α) * y0 ^ (-β)) (hK1 : ‖Kc - 1‖ < 1) :
    ‖Kc - 1‖ ≤ 7⁻¹ ∧ (‖Wp x0‖ = 1 → ‖Kc - 1‖ = 7⁻¹) := by
  have h72 : (7⁻¹ : ℝ) ^ 2 < 7⁻¹ := by norm_num
  have hdev := K6_dev (m := m) (α := α) hx h1x hy hβ
  rw [← hK] at hdev
  obtain ⟨L, hL⟩ : ∃ L : C7,
      L = (m : C7) * ((1 - x0) ^ 6 - 1) - (α : C7) * (x0 ^ 6 - 1) := ⟨_, rfl⟩
  rw [← hL] at hdev
  have eL : (1 - x0) * L = -((m : C7) * (7 * Wp x0)) := by
    rw [hL]
    linear_combination (-(x0 ^ 6 - 1)) * hαx + (m : C7) * seven_Wp x0
  have um : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one hm
  have nL : ‖L‖ = 7⁻¹ * ‖Wp x0‖ := by
    have h := congrArg norm eL
    rw [norm_mul, n1x0, one_mul, norm_neg, norm_mul, norm_mul, um, one_mul, C7.norm_seven] at h
    exact h
  have nL1 : ‖L‖ ≤ 7⁻¹ := by
    rw [nL]
    have h := mul_le_mul_of_nonneg_left (Wp_int ix0) (by norm_num : (0 : ℝ) ≤ 7⁻¹)
    rwa [mul_one] at h
  have u6 : ‖(((6 : ℕ) : ℤ) : C7)‖ = 1 := by
    rw [Int.cast_natCast]
    exact C7.norm_natCast_eq_one (N := 6) (by decide)
  have h6 := Val7.zpow_unit hK1 u6
  have e1 : (1 : C7) + (Kc - 1) = Kc := by ring
  rw [e1, zpow_natCast] at h6
  have e6 : Kc ^ 6 - 1 = L + (Kc ^ 6 - 1 - L) := by ring
  constructor
  · rw [← h6, e6]
    exact nle_add nL1 (hdev.trans h72.le)
  · intro hW
    have nL7 : ‖L‖ = 7⁻¹ := by rw [nL, hW, mul_one]
    have hlt : ‖Kc ^ 6 - 1 - L‖ < ‖L‖ := by
      rw [nL7]
      exact lt_of_le_of_lt hdev h72
    rw [← h6, e6, nadd_of_lt hlt, nL7]

/-! ## One Nahm equation at the centre -/

/-- **One Nahm equation at the rank-zero centre.** With `x₀ = a/(a - 1)`: there are a constant
`K ≡ 1` modulo `7` (exactly of level one if `W(x₀)` is a unit) and a unit `T`, the `(-β)`-th power
of a principal unit `1 + t` with `‖t‖ = ‖d + Y‖`, such that `‖a + X‖² = ‖K T - 1‖`. -/
theorem side_rel {m : ℕ} {α β : ℤ} (hm : Nat.Coprime 7 m) {aq dq : ℚ}
    (ha : (aq : C7) * m = α) (hβ : (7 : ℤ) ∣ β) {x y X Y : C7} (hXx : X * (1 - x) = x)
    (hYy : Y * (1 - y) = y) (ux : ‖x‖ = 1) (u1x : ‖1 - x‖ = 1) (uy : ‖y‖ = 1)
    (u1y : ‖1 - y‖ = 1) (uX : ‖X‖ = 1) (uX1 : ‖1 + X‖ = 1) (uY : ‖Y‖ = 1) (uY1 : ‖1 + Y‖ = 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (hh : ‖(aq : C7) + X‖ < 1)
    (hj : ‖(dq : C7) + Y‖ < 1) :
    ∃ Kc T : C7, ‖Kc - 1‖ ≤ 7⁻¹ ∧
      (‖Wp ((aq / (aq - 1) : ℚ) : C7)‖ = 1 → ‖Kc - 1‖ = 7⁻¹) ∧
      (∀ r : ℝ, r < 1 → 7⁻¹ * ‖(dq : C7) + Y‖ ≤ r → ‖(dq : C7) + Y‖ ^ 7 ≤ r → ‖T - 1‖ ≤ r) ∧
      ‖(aq : C7) + X‖ ^ 2 = ‖Kc * T - 1‖ := by
  have ne : ∀ {z : C7}, ‖z‖ = 1 → z ≠ 0 := fun {z} hz h => by
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  -- `a`, `a - 1`, `d`, `d - 1` are units
  have ua : ‖(aq : C7)‖ = 1 := by
    have e : (aq : C7) = -X + ((aq : C7) + X) := by ring
    have hlt : ‖(aq : C7) + X‖ < ‖-X‖ := by rw [norm_neg, uX]; exact hh
    have h := nadd_of_lt hlt
    rw [← e, norm_neg, uX] at h
    exact h
  have ua1 : ‖(aq : C7) - 1‖ = 1 := by
    have e : (aq : C7) - 1 = -(1 + X) + ((aq : C7) + X) := by ring
    have hlt : ‖(aq : C7) + X‖ < ‖-(1 + X)‖ := by rw [norm_neg, uX1]; exact hh
    have h := nadd_of_lt hlt
    rw [← e, norm_neg, uX1] at h
    exact h
  have ud : ‖(dq : C7)‖ = 1 := by
    have e : (dq : C7) = -Y + ((dq : C7) + Y) := by ring
    have hlt : ‖(dq : C7) + Y‖ < ‖-Y‖ := by rw [norm_neg, uY]; exact hj
    have h := nadd_of_lt hlt
    rw [← e, norm_neg, uY] at h
    exact h
  have ud1 : ‖(dq : C7) - 1‖ = 1 := by
    have e : (dq : C7) - 1 = -(1 + Y) + ((dq : C7) + Y) := by ring
    have hlt : ‖(dq : C7) + Y‖ < ‖-(1 + Y)‖ := by rw [norm_neg, uY1]; exact hj
    have h := nadd_of_lt hlt
    rw [← e, norm_neg, uY1] at h
    exact h
  have ha1 : (aq : C7) - 1 ≠ 0 := ne ua1
  have hd1 : (dq : C7) - 1 ≠ 0 := ne ud1
  -- the base point
  obtain ⟨x0, hx0⟩ : ∃ x0 : C7, x0 = ((aq / (aq - 1) : ℚ) : C7) := ⟨_, rfl⟩
  obtain ⟨y0, hy0⟩ : ∃ y0 : C7, y0 = ((dq / (dq - 1) : ℚ) : C7) := ⟨_, rfl⟩
  rw [← hx0]
  have e0 : x0 * ((aq : C7) - 1) = (aq : C7) := by
    rw [hx0, Rat.cast_div, Rat.cast_sub, Rat.cast_one]
    exact div_mul_cancel₀ _ ha1
  have f0 : y0 * ((dq : C7) - 1) = (dq : C7) := by
    rw [hy0, Rat.cast_div, Rat.cast_sub, Rat.cast_one]
    exact div_mul_cancel₀ _ hd1
  have nx0 : ‖x0‖ = 1 := by
    have h := congrArg norm e0
    rw [norm_mul, ua1, mul_one, ua] at h
    exact h
  have ny0 : ‖y0‖ = 1 := by
    have h := congrArg norm f0
    rw [norm_mul, ud1, mul_one, ud] at h
    exact h
  have e1x0 : (1 - x0) * ((aq : C7) - 1) = -1 := by linear_combination (-1 : C7) * e0
  have f1y0 : (1 - y0) * ((dq : C7) - 1) = -1 := by linear_combination (-1 : C7) * f0
  have n1x0 : ‖1 - x0‖ = 1 := by
    have h := congrArg norm e1x0
    rw [norm_mul, ua1, mul_one, norm_neg, norm_one] at h
    exact h
  have n1y0 : ‖1 - y0‖ = 1 := by
    have h := congrArg norm f1y0
    rw [norm_mul, ud1, mul_one, norm_neg, norm_one] at h
    exact h
  have hX0 : -(aq : C7) * (1 - x0) = x0 := by linear_combination e0
  have hY0 : -(dq : C7) * (1 - y0) = y0 := by linear_combination f0
  have hx00 : x0 ≠ 0 := ne nx0
  have hy00 : y0 ≠ 0 := ne ny0
  -- the deviations
  obtain ⟨s, hsd⟩ : ∃ s : C7, s = x / x0 - 1 := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t : C7, t = y / y0 - 1 := ⟨_, rfl⟩
  have ns : ‖s‖ = ‖(aq : C7) + X‖ := by
    have e : x / x0 - 1 = (x - x0) / x0 := by rw [sub_div, div_self hx00]
    have dx : x - x0 = ((aq : C7) + X) * (1 - x) * (1 - x0) := by
      linear_combination (-(1 - x0)) * hXx + (1 - x) * hX0
    rw [hsd, e, norm_div, nx0, div_one, dx, norm_mul, norm_mul, u1x, n1x0, mul_one, mul_one]
  have nt : ‖t‖ = ‖(dq : C7) + Y‖ := by
    have e : y / y0 - 1 = (y - y0) / y0 := by rw [sub_div, div_self hy00]
    have dy : y - y0 = ((dq : C7) + Y) * (1 - y) * (1 - y0) := by
      linear_combination (-(1 - y0)) * hYy + (1 - y) * hY0
    rw [htd, e, norm_div, ny0, div_one, dy, norm_mul, norm_mul, u1y, n1y0, mul_one, mul_one]
  have hs : ‖s‖ < 1 := by rw [ns]; exact hh
  have ht : ‖t‖ < 1 := by rw [nt]; exact hj
  -- the Nahm equation at the base point
  obtain ⟨Kc, hKc⟩ : ∃ Kc : C7, Kc = (1 - x0) ^ m * x0 ^ (-α) * y0 ^ (-β) := ⟨_, rfl⟩
  have hz := B0Loc.nahm_zero hx00 hy00 (ne n1x0) hX0 hKc (ne ux) (ne uy) E1
  rw [← hsd, ← htd] at hz
  -- the quadratic term
  have h0 : (α : C7) + (m : C7) * -(aq : C7) = 0 := by linear_combination (-1 : C7) * ha
  have um : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one hm
  have hu : ‖(α : C7) * (1 + -(aq : C7))‖ = 1 := by
    have e : (α : C7) * (1 + -(aq : C7)) = -((aq : C7) * (m : C7) * ((aq : C7) - 1)) := by
      rw [← ha]
      ring
    rw [e, norm_neg, norm_mul, norm_mul, ua, um, ua1, one_mul, one_mul]
  have iX0 : ‖-(aq : C7)‖ ≤ 1 := by rw [norm_neg, ua]
  have nF := F_sub_one hs iX0 h0 hu
  obtain ⟨F, hF⟩ : ∃ F : C7, F = (1 - -(aq : C7) * s) ^ m * (1 + s) ^ (-α) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : C7, T = (1 + t) ^ (-β) := ⟨_, rfl⟩
  rw [← hF] at nF hz
  rw [← hT] at hz
  -- norms
  have nt1 : ‖1 + t‖ = 1 := by
    have h := nadd_of_lt (x := 1) (y := t) (by rwa [norm_one])
    rwa [norm_one] at h
  have nT : ‖T‖ = 1 := by rw [hT, norm_zpow, nt1, one_zpow]
  have nK : ‖Kc‖ = 1 := by
    rw [hKc, norm_mul, norm_mul, norm_pow, norm_zpow, norm_zpow, n1x0, nx0, ny0, one_pow,
      one_zpow, one_zpow, mul_one, mul_one]
  have nT1 : ‖T - 1‖ ≤ ‖t‖ := by
    rw [hT]
    exact Frob24.one_add_zpow_le ht (-β)
  have nF1 : ‖F - 1‖ < 1 := by
    rw [nF]
    exact pow_lt_one₀ (norm_nonneg _) hs two_ne_zero
  -- `K` is a principal unit
  have hFT : ‖F * T - 1‖ < 1 := by
    have e : F * T - 1 = (F - 1) * T + (T - 1) := by ring
    rw [e]
    refine nlt_add ?_ (lt_of_le_of_lt nT1 ht)
    rw [norm_mul, nT, mul_one]
    exact nF1
  have hK1 : ‖Kc - 1‖ < 1 := B0Loc.near_one_of nK.le hFT (by linear_combination hz)
  -- Fermat at the base point
  have px : ‖x0 ^ 6 - 1‖ ≤ 7⁻¹ := by
    rw [hx0]
    exact rat_pow_six (by rw [← hx0]; exact nx0)
  have py : ‖y0 ^ 6 - 1‖ ≤ 7⁻¹ := by
    rw [hy0]
    exact rat_pow_six (by rw [← hy0]; exact ny0)
  have p1x : ‖(1 - x0) ^ 6 - 1‖ ≤ 7⁻¹ := by
    have ec : ((1 - aq / (aq - 1) : ℚ) : C7) = 1 - x0 := by
      rw [hx0, Rat.cast_sub, Rat.cast_one]
    rw [← ec]
    exact rat_pow_six (by rw [ec]; exact n1x0)
  have hαx : (α : C7) * (1 - x0) = -((m : C7) * x0) := by
    linear_combination (-(1 - x0)) * ha - (m : C7) * hX0
  obtain ⟨kA, kB⟩ := K_norm hm px p1x py hβ n1x0 nx0.le hαx hKc hK1
  refine ⟨Kc, T, kA, kB, ?_, ?_⟩
  · intro r hr h1 h2
    rw [← nt] at h1 h2
    rw [hT]
    exact zpow7_dev ht hr h1 h2 (dvd_neg.mpr hβ)
  · have e : Kc * T * (F - 1) = -(Kc * T - 1) := by linear_combination hz
    have h := congrArg norm e
    rw [norm_mul, norm_mul, nK, nT, one_mul, one_mul, norm_neg, nF, ns] at h
    exact h

/-! ## The half valuation -/

/-- **Lemma 12.2.** At a place over the rank-zero centre, if `W(a/(a - 1))` is a unit (that is,
`a ≡ 2, 4, 6`), then `‖a + X‖² = 1/7`. -/
theorem half_norm {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) {aq dq : ℚ}
    (ha : (aq : C7) * m = α) (hd : (dq : C7) * m = δ) (hβ : (7 : ℤ) ∣ β) {x y X Y : C7}
    (hXx : X * (1 - x) = x) (hYy : Y * (1 - y) = y) (ux : ‖x‖ = 1) (u1x : ‖1 - x‖ = 1)
    (uy : ‖y‖ = 1) (u1y : ‖1 - y‖ = 1) (uX : ‖X‖ = 1) (uX1 : ‖1 + X‖ = 1) (uY : ‖Y‖ = 1)
    (uY1 : ‖1 + Y‖ = 1) (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hh : ‖(aq : C7) + X‖ < 1) (hj : ‖(dq : C7) + Y‖ < 1)
    (hW : ‖Wp ((aq / (aq - 1) : ℚ) : C7)‖ = 1) : ‖(aq : C7) + X‖ ^ 2 = 7⁻¹ := by
  have h7 : (7⁻¹ : ℝ) < 1 := by norm_num
  obtain ⟨K1, T1, kA, kB, kT, kS⟩ := side_rel hm ha hβ hXx hYy ux u1x uy u1y uX uX1 uY uY1 E1
    hh hj
  obtain ⟨K2, T2, lA, -, lT, lS⟩ := side_rel hm hd hβ hYy hXx uy u1y ux u1x uY uY1 uX uX1
    (E2.trans (mul_comm _ _)) hj hh
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ‖(aq : C7) + X‖ := ⟨_, rfl⟩
  obtain ⟨Tn, hTn⟩ : ∃ Tn : ℝ, Tn = ‖(dq : C7) + Y‖ := ⟨_, rfl⟩
  rw [← hS] at kS lT hh ⊢
  rw [← hTn] at kT lS hj
  have hS0 : 0 ≤ S := by rw [hS]; exact norm_nonneg _
  have hT0 : 0 ≤ Tn := by rw [hTn]; exact norm_nonneg _
  have nK1 : ‖K1‖ = 1 := norm_eq_one_of_norm_sub_one_lt (lt_of_le_of_lt kA h7)
  have nK2 : ‖K2‖ = 1 := norm_eq_one_of_norm_sub_one_lt (lt_of_le_of_lt lA h7)
  -- the two crude bounds
  have cr : ∀ {Kc T : C7} {U V : ℝ}, ‖Kc‖ = 1 → ‖Kc - 1‖ ≤ 7⁻¹ → 0 ≤ V → V < 1 →
      (∀ r : ℝ, r < 1 → 7⁻¹ * V ≤ r → V ^ 7 ≤ r → ‖T - 1‖ ≤ r) → U ^ 2 = ‖Kc * T - 1‖ →
      U ^ 2 ≤ max 7⁻¹ (V ^ 7) := by
    intro Kc T U V nK kA' hV0 hV1 kT' kS'
    have hV7 : V ^ 7 < 1 := pow_lt_one₀ hV0 hV1 (by norm_num)
    have hT' : ‖T - 1‖ ≤ max 7⁻¹ (V ^ 7) := by
      refine kT' _ (max_lt h7 hV7) ?_ (le_max_right _ _)
      have h1 : 7⁻¹ * V ≤ 7⁻¹ * 1 := mul_le_mul_of_nonneg_left hV1.le (by norm_num)
      rw [mul_one] at h1
      exact h1.trans (le_max_left _ _)
    have e : Kc * T - 1 = Kc * (T - 1) + (Kc - 1) := by ring
    rw [kS', e]
    refine nle_add ?_ (kA'.trans (le_max_left _ _))
    rw [norm_mul, nK, one_mul]
    exact hT'
  have b1 : S ^ 2 ≤ max 7⁻¹ (Tn ^ 7) := cr nK1 kA hT0 hj kT kS
  have b2 : Tn ^ 2 ≤ max 7⁻¹ (S ^ 7) := cr nK2 lA hS0 hh lT lS
  have hT2 : Tn ^ 2 ≤ 7⁻¹ := boot hT0 hj hS0 hh b2 b1
  -- the refined bound
  have e7 : Tn ^ 7 = (Tn ^ 2) ^ 3 * Tn := by ring
  have h3 : (Tn ^ 2) ^ 3 ≤ (7⁻¹ : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hT2 3
  have h4 : (7⁻¹ : ℝ) ^ 3 ≤ 7⁻¹ := by norm_num
  have h5 : Tn ^ 7 ≤ 7⁻¹ * Tn := by
    rw [e7]
    exact mul_le_mul_of_nonneg_right (h3.trans h4) hT0
  have h6 : 7⁻¹ * Tn < 7⁻¹ := by
    have h := mul_lt_mul_of_pos_left hj (by norm_num : (0 : ℝ) < 7⁻¹)
    rwa [mul_one] at h
  have hT1 : ‖T1 - 1‖ ≤ 7⁻¹ * Tn := kT _ (lt_trans h6 h7) le_rfl h5
  have nK17 : ‖K1 - 1‖ = 7⁻¹ := kB hW
  have hlt : ‖K1 * (T1 - 1)‖ < ‖K1 - 1‖ := by
    rw [norm_mul, nK1, one_mul, nK17]
    exact lt_of_le_of_lt hT1 h6
  have e : K1 * T1 - 1 = (K1 - 1) + K1 * (T1 - 1) := by ring
  rw [kS, e, nadd_of_lt hlt, nK17]

/-- `W(a/(a - 1))` is a unit for `a ≡ 2`. -/
theorem Wp_unit_two {aq : ℚ} (ca : ‖(aq : C7) - 2‖ < 1) :
    ‖Wp ((aq / (aq - 1) : ℚ) : C7)‖ = 1 := by
  have n21 : ‖(aq : C7) - 1‖ = 1 := by
    have e : (aq : C7) - 1 = 1 + ((aq : C7) - 2) := by ring
    have hlt : ‖(aq : C7) - 2‖ < ‖(1 : C7)‖ := by rw [norm_one]; exact ca
    have h := nadd_of_lt hlt
    rw [← e, norm_one] at h
    exact h
  have ha1 : (aq : C7) - 1 ≠ 0 := fun h => by
    rw [h, norm_zero] at n21
    exact zero_ne_one n21
  apply Wp_unit_of_two
  have e0 : ((aq / (aq - 1) : ℚ) : C7) * ((aq : C7) - 1) = (aq : C7) := by
    rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one]
    exact div_mul_cancel₀ _ ha1
  have e : (((aq / (aq - 1) : ℚ) : C7) - 2) * ((aq : C7) - 1) = -((aq : C7) - 2) := by
    linear_combination e0
  have h := congrArg norm e
  rw [norm_mul, n21, mul_one, norm_neg] at h
  rw [h]
  exact ca

/-! ## Parity -/

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- **Parity of the centre contribution** (Lemma 12.2): if `‖a + X‖² = 1/7` at the places of a
set `Cs` and `‖a + X‖ = 1` at the others, then `Cs` has an even number of places. -/
theorem even_centre (aq : ℚ) (X : K) (Cs : Finset (K →ₐ[ℚ] PadicAlgCl 7))
    (hhalf : ∀ σ ∈ Cs, ‖(aq : C7) + emb σ X‖ ^ 2 = 7⁻¹)
    (hunit : ∀ σ, σ ∉ Cs → ‖(aq : C7) + emb σ X‖ = 1) : Even Cs.card := by
  classical
  obtain ⟨z, hzd⟩ : ∃ z : K, z = (aq : K) + X := ⟨_, rfl⟩
  have hz : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ z = (aq : C7) + emb σ X := fun σ => by
    rw [hzd, map_add (emb σ), map_ratCast (emb σ)]
  have hprod := Thm221.prod_emb_eq_norm z
  obtain ⟨q, hq⟩ : ∃ q : ℚ, q = Algebra.norm ℚ z := ⟨_, rfl⟩
  rw [← hq] at hprod
  have hA : ∀ σ ∈ Cs, ‖emb σ z‖ ^ 2 = (7⁻¹ : ℝ) := fun σ hσ => by
    rw [hz σ]
    exact hhalf σ hσ
  have h1 : ∏ σ ∈ Cs, ‖emb σ z‖ ^ 2 = (7⁻¹ : ℝ) ^ Cs.card := by
    rw [Finset.prod_congr rfl hA, Finset.prod_const]
  have h2 : ∏ σ ∈ Csᶜ, ‖emb σ z‖ ^ 2 = 1 := by
    refine Finset.prod_eq_one fun σ hσ => ?_
    rw [hz σ, hunit σ (Finset.mem_compl.mp hσ), one_pow]
  have h3 : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ z‖ ^ 2 = (7⁻¹ : ℝ) ^ Cs.card := by
    rw [← Finset.prod_mul_prod_compl Cs (fun σ => ‖emb σ z‖ ^ 2), h1, h2, mul_one]
  have hsq : ‖(q : C7)‖ ^ 2 = (7⁻¹ : ℝ) ^ Cs.card := by
    rw [← hprod, norm_prod, ← Finset.prod_pow, h3]
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, norm_zero] at hsq
    have hp : (0 : ℝ) < (7⁻¹ : ℝ) ^ Cs.card := pow_pos (by norm_num) _
    rw [← hsq] at hp
    norm_num at hp
  obtain ⟨n, hn⟩ := Val7.val_rat hq0
  have e1 : Val7.val ((q : C7) ^ 2) = 2 * (n : ℝ) := by rw [Val7.val_sq, hn]
  have hl : Real.logb 7 7 = 1 := Real.logb_self_eq_one (by norm_num)
  have e2 : Val7.val ((q : C7) ^ 2) = (Cs.card : ℝ) := by
    unfold Val7.val
    rw [norm_pow, hsq, Real.logb_pow, Real.logb_inv, hl]
    ring
  have e3 : (Cs.card : ℝ) = 2 * (n : ℝ) := e2.symm.trans e1
  have e4 : ((Cs.card : ℕ) : ℤ) = 2 * n := by exact_mod_cast e3
  have e5 : Cs.card % 2 = 0 := by omega
  exact Nat.even_iff.mpr e5

end NahmDR.BZ
