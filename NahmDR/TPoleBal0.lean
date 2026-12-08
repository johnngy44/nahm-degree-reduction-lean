import NahmDR.TPoleBalR

/-!
# Proposition 11.20: the balanced case with cancellation (Section 11.28)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 11.20.

Balanced case `s + 2 v(K) = A`, `A ≤ 0`, `A ≤ 2 v(J)`, `s ≥ 2`, with `v(R) + s ≥ A`, exact
`‖h K²‖ = 7^{-A}` and cancellation in the cubic constant, `‖12J² - 1 - 12hK²‖ < 7^{-A}` (without
cancellation `TPoleCount.tpole_card_le_three` applies). On the disc `‖v‖ ≤ ‖c‖ = 7^{-7/24}`, with
`aₙ` the coefficients of `fSer24`:

* `‖aₙ‖ ≤ 7^{-(A + 3ρ - 3T)}` for all `n` (`tp_bal0_le`);
* `‖aₙ‖ < 7^{-(A + 5ρ - 3T)}` for `n > 5` (`tp_bal0_tail_lt`), while `a₄` or `a₅` reaches that
  level (`tp_bal0_top`): with `p₁, p₂` the linear and quadratic coefficients of `U(c·t)`,
  `3p₁·a₄ - a₅ ≡ τ³c³ (p₂ - p₁²)·12hK²` and `p₂ - p₁² = c²(1 - h²)/12`. So the Weierstrass degree
  is at most five;
* `‖a₀‖ = 7^{-A}` (`tp_bal0_zero`), from `a₀ ≡ 12J² - 1`;
* `‖a₁‖ = 7^{-(A + ρ - T)}` (`tp_bal0_one`), from `a₁ ≡ 3τc (12J² - 1 - 4hK²)` and
  `12J² - 1 - 4hK² = (12J² - 1 - 12hK²) + 8hK²`.

If five nonunit places of one valuation existed, the Newton-polygon lemma
`StrassmannC.circle_zeros_full` on their circle would give `‖a₁‖⁵ ≤ ‖a₀‖⁴ ‖a₅‖`, i.e.
`5(A + ρ - T) ≥ 5A + 3ρ - 3T`, i.e. `ρ ≥ T`: impossible as `T ≥ 1`. Hence
`tpole_card_le_four_bal0`: at most four nonunit places. This is the argument of Proposition 11.20
(`v(a_{1,1}) > A` and `v(a_{3,3}) > A` are incompatible), with the Weierstrass preparation
replaced by `circle_zeros_full`.
-/

set_option linter.unusedSectionVars false

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Chart1 NahmDR.Depth11

namespace NahmDR.Shift11

/-! ## Small tools -/

theorem tp_norm_three : ‖(3 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 3) (by decide)

theorem tp_norm_five : ‖(5 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 5) (by decide)

theorem tp_norm_eight : ‖(8 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 8) (by decide)

/-- An element within `< M` of an element of norm `M` has norm `M`. -/
theorem tp_norm_of_sub_lt {x L : C7} {M : ℝ} (hL : ‖L‖ = M) (h : ‖x - L‖ < M) : ‖x‖ = M := by
  have e : x = L + (x - L) := by ring
  rw [e]
  exact tp_eq_add hL h

/-- If `q·P₄ - P₅` has norm `W` with `‖q‖ < 1`, then `P₄` or `P₅` has norm at least `W`, and so
does its sum with anything of norm `< W`. -/
theorem tp_top_of_combo {P4 P5 E4 E5 q : C7} {W : ℝ} (hW : 0 < W) (hq : ‖q‖ < 1)
    (hcombo : ‖q * P4 - P5‖ = W) (hE4 : ‖E4‖ < W) (hE5 : ‖E5‖ < W) :
    W ≤ ‖P4 + E4‖ ∨ W ≤ ‖P5 + E5‖ := by
  by_cases h5 : W ≤ ‖P5‖
  · right
    rw [tp_eq_add (rfl : ‖P5‖ = ‖P5‖) (hE5.trans_le h5)]
    exact h5
  · left
    have h5' : ‖P5‖ < W := not_le.mp h5
    have h3 : ‖q * P4‖ = W := by
      have e : q * P4 = (q * P4 - P5) + P5 := by ring
      rw [e]
      exact tp_eq_add hcombo h5'
    have hP4pos : 0 < ‖P4‖ := by
      by_contra hneg
      have h0 : ‖P4‖ = 0 := le_antisymm (not_lt.mp hneg) (norm_nonneg _)
      rw [norm_mul, h0, mul_zero] at h3
      exact hW.ne h3
    have hP4 : W < ‖P4‖ := by
      calc W = ‖q‖ * ‖P4‖ := by rw [← norm_mul, h3]
        _ < 1 * ‖P4‖ := mul_lt_mul_of_pos_right hq hP4pos
        _ = ‖P4‖ := one_mul _
    rw [tp_eq_add (rfl : ‖P4‖ = ‖P4‖) (hE4.trans hP4)]
    exact hP4.le

/-- A constant monomial has Gauss valuation at least `A` when `v(R) + s ≥ A`. -/
theorem exponent_ge_i0 (m : PMono) (hm : m.ok = true) (hi : m.i = 0) {s T b c cR A : ℝ}
    (hs : 2 ≤ s) (hA0 : A ≤ 0) (hAb : A ≤ 2 * b) (hc : s + 2 * c = A) (hRA : A ≤ cR + s) :
    A ≤ (m.i : ℝ) * (7 / 24) + m.l * s - m.d * T + m.j * b + m.k * c + m.q * cR := by
  obtain ⟨-, hdi, -⟩ := m.ok_cases hm
  have hd0 : m.d = 0 := by omega
  have h1 := exponent_ge_bal0 m hm (T := T) (cR := cR) hs hA0 hAb hc hRA
  have hir : (m.i : ℝ) = 0 := by rw [hi]; norm_num
  have hdr : (m.d : ℝ) = 0 := by rw [hd0]; norm_num
  have he : (m.k : ℝ) + 2 * m.q ≤ 2 * m.l := by exact_mod_cast m.excess_nonneg hm
  rw [hdr] at h1 ⊢
  linarith

/-! ## The principal part in low and middle degrees -/

/-- The principal monomials have `v`-degree at least three. -/
theorem tp_prin_low (hp : ℤ_[7]) (c τ J K R : C7) {n : ℕ} (hn : n < 3) :
    (FprinMonos.map fun m => (PowerSeries.coeff n) (termSeries hp c τ J K R m)).sum = 0 := by
  have hn4 : n < 4 := by omega
  rw [tp_prin_sum hp c τ J K R n, tp_coeff_term_of_lt hp c τ J K R tpm1 hn,
    tp_coeff_term_of_lt hp c τ J K R tpm2 hn, tp_coeff_term_of_lt hp c τ J K R tpm3 hn,
    tp_coeff_term_of_lt hp c τ J K R tpm4 hn4, tp_coeff_term_of_lt hp c τ J K R tpm5 hn4]
  simp

/-- The principal part of the quartic coefficient. -/
theorem tp_prin_four_eq (hp : ℤ_[7]) (c τ J K R : C7) :
    (FprinMonos.map fun m => (PowerSeries.coeff 4) (termSeries hp c τ J K R m)).sum =
      τ ^ 3 * c ^ 3 * ((12 * J ^ 2 - 1) * (2 * (PowerSeries.coeff 1) (USerC hp c)) -
        12 * ιC hp * K ^ 2 * (3 * (PowerSeries.coeff 1) (USerC hp c)) +
        (12 * ιC hp * K ^ 2 + 24 * ιC hp * R) * c) := by
  have e1 : (PowerSeries.coeff 4) (termSeries hp c τ J K R tpm1) =
      kappa hp τ J K R tpm1 * c ^ 3 * (PowerSeries.coeff 1) (USerC hp c ^ 2) :=
    (coeff_termSeries hp c τ J K R tpm1 4).trans (if_pos (show tpm1.i ≤ 4 by decide))
  have e2 : (PowerSeries.coeff 4) (termSeries hp c τ J K R tpm2) =
      kappa hp τ J K R tpm2 * c ^ 3 * (PowerSeries.coeff 1) (USerC hp c ^ 2) :=
    (coeff_termSeries hp c τ J K R tpm2 4).trans (if_pos (show tpm2.i ≤ 4 by decide))
  have e3 : (PowerSeries.coeff 4) (termSeries hp c τ J K R tpm3) =
      kappa hp τ J K R tpm3 * c ^ 3 * (PowerSeries.coeff 1) (USerC hp c ^ 3) :=
    (coeff_termSeries hp c τ J K R tpm3 4).trans (if_pos (show tpm3.i ≤ 4 by decide))
  have e4 : (PowerSeries.coeff 4) (termSeries hp c τ J K R tpm4) = kappa hp τ J K R tpm4 * c ^ 4 :=
    tp_coeff_term_self hp c τ J K R tpm4
  have e5 : (PowerSeries.coeff 4) (termSeries hp c τ J K R tpm5) = kappa hp τ J K R tpm5 * c ^ 4 :=
    tp_coeff_term_self hp c τ J K R tpm5
  rw [tp_prin_sum hp c τ J K R 4, e1, e2, e3, e4, e5, tp_kappa_pm1, tp_kappa_pm2, tp_kappa_pm3,
    tp_kappa_pm4, tp_kappa_pm5, coeff_one_USerC_sq, coeff_one_USerC_cube]
  ring

/-- The principal part of the quintic coefficient. -/
theorem tp_prin_five_eq (hp : ℤ_[7]) (c τ J K R : C7) :
    (FprinMonos.map fun m => (PowerSeries.coeff 5) (termSeries hp c τ J K R m)).sum =
      τ ^ 3 * c ^ 3 * ((12 * J ^ 2 - 1) * (2 * (PowerSeries.coeff 2) (USerC hp c) +
          (PowerSeries.coeff 1) (USerC hp c) ^ 2) -
        12 * ιC hp * K ^ 2 * (3 * (PowerSeries.coeff 2) (USerC hp c) +
          3 * (PowerSeries.coeff 1) (USerC hp c) ^ 2) +
        (12 * ιC hp * K ^ 2 + 24 * ιC hp * R) * c *
          (3 * (PowerSeries.coeff 1) (USerC hp c))) := by
  have e1 : (PowerSeries.coeff 5) (termSeries hp c τ J K R tpm1) =
      kappa hp τ J K R tpm1 * c ^ 3 * (PowerSeries.coeff 2) (USerC hp c ^ 2) :=
    (coeff_termSeries hp c τ J K R tpm1 5).trans (if_pos (show tpm1.i ≤ 5 by decide))
  have e2 : (PowerSeries.coeff 5) (termSeries hp c τ J K R tpm2) =
      kappa hp τ J K R tpm2 * c ^ 3 * (PowerSeries.coeff 2) (USerC hp c ^ 2) :=
    (coeff_termSeries hp c τ J K R tpm2 5).trans (if_pos (show tpm2.i ≤ 5 by decide))
  have e3 : (PowerSeries.coeff 5) (termSeries hp c τ J K R tpm3) =
      kappa hp τ J K R tpm3 * c ^ 3 * (PowerSeries.coeff 2) (USerC hp c ^ 3) :=
    (coeff_termSeries hp c τ J K R tpm3 5).trans (if_pos (show tpm3.i ≤ 5 by decide))
  have e4 : (PowerSeries.coeff 5) (termSeries hp c τ J K R tpm4) =
      kappa hp τ J K R tpm4 * c ^ 4 * (PowerSeries.coeff 1) (USerC hp c ^ 3) :=
    (coeff_termSeries hp c τ J K R tpm4 5).trans (if_pos (show tpm4.i ≤ 5 by decide))
  have e5 : (PowerSeries.coeff 5) (termSeries hp c τ J K R tpm5) =
      kappa hp τ J K R tpm5 * c ^ 4 * (PowerSeries.coeff 1) (USerC hp c ^ 3) :=
    (coeff_termSeries hp c τ J K R tpm5 5).trans (if_pos (show tpm5.i ≤ 5 by decide))
  rw [tp_prin_sum hp c τ J K R 5, e1, e2, e3, e4, e5, tp_kappa_pm1, tp_kappa_pm2, tp_kappa_pm3,
    tp_kappa_pm4, tp_kappa_pm5, coeff_two_USerC_sq, coeff_two_USerC_cube, coeff_one_USerC_cube]
  ring

/-- **The combination that cannot cancel.** `3p₁·P₄ - P₅ = τ³c³ [(5p₁² - 2p₂) G + (p₂ - p₁²)
12hK²]`, with `G = 12J² - 1 - 12hK²` the cubic constant. -/
theorem tp_bal_combo (hp : ℤ_[7]) (c τ J K R : C7) :
    3 * (PowerSeries.coeff 1) (USerC hp c) *
        (FprinMonos.map fun m => (PowerSeries.coeff 4) (termSeries hp c τ J K R m)).sum -
      (FprinMonos.map fun m => (PowerSeries.coeff 5) (termSeries hp c τ J K R m)).sum =
      τ ^ 3 * c ^ 3 *
        ((5 * (PowerSeries.coeff 1) (USerC hp c) ^ 2 - 2 * (PowerSeries.coeff 2) (USerC hp c)) *
            (12 * J ^ 2 - 1 - 12 * ιC hp * K ^ 2) +
          ((PowerSeries.coeff 2) (USerC hp c) - (PowerSeries.coeff 1) (USerC hp c) ^ 2) *
            (12 * ιC hp * K ^ 2)) := by
  rw [tp_prin_four_eq, tp_prin_five_eq]
  ring

/-! ## The coefficients in the cancellation case -/

section Bal0

variable {hp : ℤ_[7]} {c τ J K R : C7} {s T eJ eK eR A : ℝ}
  (H : TPoleHyp hp c τ J K R s T eJ eK eR) (B : TPoleBal s eJ eK A) (hRA : A ≤ eR + s)
  (hG : ‖12 * J ^ 2 - 1 - 12 * ιC hp * K ^ 2‖ < (7 : ℝ) ^ (-A))
  (hHK : ‖ιC hp * K ^ 2‖ = (7 : ℝ) ^ (-A))

include H B hRA hG hHK

theorem tp_bal0_h12 : ‖12 * ιC hp * K ^ 2‖ = (7 : ℝ) ^ (-A) := by
  rw [mul_assoc, norm_mul, C7.norm_twelve, one_mul]
  exact hHK

/-- `‖12J² - 1‖ = 7^{-A}`. -/
theorem tp_bal0_J : ‖12 * J ^ 2 - 1‖ = (7 : ℝ) ^ (-A) := by
  have e : 12 * J ^ 2 - 1 = (12 * J ^ 2 - 1 - 12 * ιC hp * K ^ 2) + 12 * ιC hp * K ^ 2 := by ring
  rw [e]
  exact tp_add_eq hG (tp_bal0_h12 H B hRA hG hHK)

/-- `‖12J² - 1 - 4hK²‖ = 7^{-A}`: the coefficient `a_{1,1}` cannot cancel together with
`a_{3,3}`. -/
theorem tp_bal0_J4 : ‖12 * J ^ 2 - 1 - 4 * ιC hp * K ^ 2‖ = (7 : ℝ) ^ (-A) := by
  have h8 : ‖8 * ιC hp * K ^ 2‖ = (7 : ℝ) ^ (-A) := by
    rw [mul_assoc, norm_mul, tp_norm_eight, one_mul]
    exact hHK
  have e : 12 * J ^ 2 - 1 - 4 * ιC hp * K ^ 2 =
      (12 * J ^ 2 - 1 - 12 * ιC hp * K ^ 2) + 8 * ιC hp * K ^ 2 := by ring
  rw [e]
  exact tp_add_eq hG h8

/-- No coefficient exceeds the cubic level. -/
theorem tp_bal0_le (n : ℕ) :
    ‖(PowerSeries.coeff n) (fSer24 hp c τ J K R)‖ ≤ (7 : ℝ) ^ (-(A + 3 * (7 / 24) - 3 * T)) := by
  have h4 : ‖kappa hp τ J K R tpm4‖ * ‖c‖ ^ 4 ≤ (7 : ℝ) ^ (-(A + 3 * (7 / 24) - 3 * T)) :=
    le_rpow7_of_le (tp_balw4 H B) (by linarith)
  have h5 : ‖kappa hp τ J K R tpm5‖ * ‖c‖ ^ 4 ≤ (7 : ℝ) ^ (-(A + 3 * (7 / 24) - 3 * T)) :=
    le_rpow7_of_le (tp_w5 H) (by linarith)
  have h53 : (7 : ℝ) ^ (-(A + 5 * (7 / 24) - 3 * T)) ≤ (7 : ℝ) ^ (-(A + 3 * (7 / 24) - 3 * T)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [tp_coeff_fSer24]
  exact tp_add_le (tp_prin_le H (tp_balw1 H B) (tp_balw2 H B) (tp_balw3 H B) h4 h5
    (rpow7_pos _).le n) ((tp_bal0_err_lt H B hRA n).le.trans h53)

/-- Beyond degree five every coefficient is strictly below the quintic level. -/
theorem tp_bal0_tail_lt {n : ℕ} (hn : 5 < n) :
    ‖(PowerSeries.coeff n) (fSer24 hp c τ J K R)‖ < (7 : ℝ) ^ (-(A + 5 * (7 / 24) - 3 * T)) := by
  rw [tp_coeff_fSer24]
  refine ultra_add_lt ?_ (tp_bal0_err_lt H B hRA n)
  have hW3 : (0 : ℝ) < (7 : ℝ) ^ (-(A + 3 * (7 / 24) - 3 * T)) := rpow7_pos _
  have hc3 : ∀ m : PMono, ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i ≤
      (7 : ℝ) ^ (-(A + 3 * (7 / 24) - 3 * T)) → m.i + 3 ≤ n →
      ‖(PowerSeries.coeff n) (termSeries hp c τ J K R m)‖ <
        (7 : ℝ) ^ (-(A + 5 * (7 / 24) - 3 * T)) := fun m hW hmn => by
    have h := tp_term_lt_c2 H hW3 m hW hmn
    rwa [tp_lvl3_c2 H A] at h
  have h65 : (7 : ℝ) ^ (-(A + 6 * (7 / 24) - 3 * T)) < (7 : ℝ) ^ (-(A + 5 * (7 / 24) - 3 * T)) :=
    rpow7_lt_rpow7.mpr (by linarith)
  have hc4 : ∀ m : PMono, ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i ≤
      (7 : ℝ) ^ (-(A + 4 * (7 / 24) - 3 * T)) → m.i + 2 ≤ n →
      ‖(PowerSeries.coeff n) (termSeries hp c τ J K R m)‖ <
        (7 : ℝ) ^ (-(A + 5 * (7 / 24) - 3 * T)) := fun m hW hmn => by
    have h := tp_term_le_c2 H m hW hmn
    rw [tp_lvl4_c2 H A] at h
    exact h.trans_lt h65
  have h5 : ‖kappa hp τ J K R tpm5‖ * ‖c‖ ^ 4 ≤ (7 : ℝ) ^ (-(A + 4 * (7 / 24) - 3 * T)) :=
    le_rpow7_of_le (tp_w5 H) (by linarith)
  have hn3 : 3 + 3 ≤ n := by omega
  have hn4 : 4 + 2 ≤ n := by omega
  rw [tp_prin_sum hp c τ J K R n]
  exact ultra_add_lt (hc3 tpm1 (tp_balw1 H B) hn3) (ultra_add_lt (hc3 tpm2 (tp_balw2 H B) hn3)
    (ultra_add_lt (hc3 tpm3 (tp_balw3 H B) hn3) (ultra_add_lt (hc4 tpm4 (tp_balw4 H B) hn4)
      (ultra_add_lt (hc4 tpm5 h5 hn4) (by rw [norm_zero]; exact rpow7_pos _)))))

/-- **The quartic or the quintic coefficient reaches the quintic level.** -/
theorem tp_bal0_top :
    (7 : ℝ) ^ (-(A + 5 * (7 / 24) - 3 * T)) ≤ ‖(PowerSeries.coeff 4) (fSer24 hp c τ J K R)‖ ∨
      (7 : ℝ) ^ (-(A + 5 * (7 / 24) - 3 * T)) ≤ ‖(PowerSeries.coeff 5) (fSer24 hp c τ J K R)‖ := by
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr H.c_ne
  have hc1 : ‖c‖ < 1 := norm_lt_one_of_seven H.hc6
  have hh1 : ‖hp‖ < 1 := by
    rw [← norm_ιC, H.hh]
    exact rpow7_lt_one (by linarith [H.hs])
  have hp1 : ‖(PowerSeries.coeff 1) (USerC hp c)‖ ≤ ‖c‖ := norm_coeff_USerC_le_c hp H.hc le_rfl
  have hp2 : ‖(PowerSeries.coeff 2) (USerC hp c)‖ ≤ ‖c‖ ^ 2 :=
    norm_coeff_USerC_le_c2 hp H.hc le_rfl
  have hD : ‖(PowerSeries.coeff 2) (USerC hp c) - (PowerSeries.coeff 1) (USerC hp c) ^ 2‖ =
      ‖c‖ ^ 2 := norm_coeff_two_sub_sq hp hh1 c
  have hX : ‖5 * (PowerSeries.coeff 1) (USerC hp c) ^ 2 -
      2 * (PowerSeries.coeff 2) (USerC hp c)‖ ≤ ‖c‖ ^ 2 := by
    rw [sub_eq_add_neg]
    refine tp_add_le ?_ ?_
    · rw [norm_mul, norm_pow, tp_norm_five, one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) hp1 2
    · rw [norm_neg, norm_mul, C7.norm_two, one_mul]
      exact hp2
  have hXG : ‖(5 * (PowerSeries.coeff 1) (USerC hp c) ^ 2 -
      2 * (PowerSeries.coeff 2) (USerC hp c)) * (12 * J ^ 2 - 1 - 12 * ιC hp * K ^ 2)‖ <
      ‖c‖ ^ 2 * (7 : ℝ) ^ (-A) := by
    rw [norm_mul]
    calc ‖5 * (PowerSeries.coeff 1) (USerC hp c) ^ 2 - 2 * (PowerSeries.coeff 2) (USerC hp c)‖ *
          ‖12 * J ^ 2 - 1 - 12 * ιC hp * K ^ 2‖
        ≤ ‖c‖ ^ 2 * ‖12 * J ^ 2 - 1 - 12 * ιC hp * K ^ 2‖ :=
          mul_le_mul_of_nonneg_right hX (norm_nonneg _)
      _ < ‖c‖ ^ 2 * (7 : ℝ) ^ (-A) := mul_lt_mul_of_pos_left hG (pow_pos hcpos 2)
  have hDH : ‖((PowerSeries.coeff 2) (USerC hp c) - (PowerSeries.coeff 1) (USerC hp c) ^ 2) *
      (12 * ιC hp * K ^ 2)‖ = ‖c‖ ^ 2 * (7 : ℝ) ^ (-A) := by
    rw [norm_mul, hD, tp_bal0_h12 H B hRA hG hHK]
  have hin := tp_add_eq hXG hDH
  have hcombo : ‖3 * (PowerSeries.coeff 1) (USerC hp c) *
        (FprinMonos.map fun m => (PowerSeries.coeff 4) (termSeries hp c τ J K R m)).sum -
      (FprinMonos.map fun m => (PowerSeries.coeff 5) (termSeries hp c τ J K R m)).sum‖ =
      (7 : ℝ) ^ (-(A + 5 * (7 / 24) - 3 * T)) := by
    rw [tp_bal_combo hp c τ J K R, norm_mul, norm_mul, norm_pow, norm_pow, hin, H.hτ, H.hc,
      rpow7_npow, rpow7_npow, rpow7_npow, rpow7_mul, rpow7_mul, rpow7_mul]
    congr 1
    push_cast
    ring
  have hq : ‖3 * (PowerSeries.coeff 1) (USerC hp c)‖ < 1 := by
    rw [norm_mul, tp_norm_three, one_mul]
    exact hp1.trans_lt hc1
  rw [tp_coeff_fSer24 hp c τ J K R 4, tp_coeff_fSer24 hp c τ J K R 5]
  exact tp_top_of_combo (rpow7_pos _) hq hcombo (tp_bal0_err_lt H B hRA 4)
    (tp_bal0_err_lt H B hRA 5)

/-- No coefficient beyond degree five is the largest. -/
theorem tp_bal0_tail (n : ℕ) (hn : 5 < n) :
    ∃ j, j ≤ 5 ∧ ‖(PowerSeries.coeff n) (fSer24 hp c τ J K R)‖ <
      ‖(PowerSeries.coeff j) (fSer24 hp c τ J K R)‖ := by
  have hlt := tp_bal0_tail_lt H B hRA hG hHK hn
  rcases tp_bal0_top H B hRA hG hHK with h | h
  · exact ⟨4, by norm_num, hlt.trans_le h⟩
  · exact ⟨5, le_rfl, hlt.trans_le h⟩

/-- **The constant coefficient.** `‖a₀‖ = 7^{-A}`. -/
theorem tp_bal0_zero : ‖(PowerSeries.coeff 0) (fSer24 hp c τ J K R)‖ = (7 : ℝ) ^ (-A) := by
  have hnl : ∀ m ∈ Ecert, m.lead0 = false →
      ‖(PowerSeries.coeff 0) (termSeries hp c τ J K R m)‖ < (7 : ℝ) ^ (-A) := by
    intro m hm hl
    have hok : m.ok = true := List.all_eq_true.mp Ecert_ok m hm
    have hR : m.okR = true := List.all_eq_true.mp Ecert_okR m hm
    by_cases hi : m.i = 0
    · exact (norm_coeff_termSeries_le hp c τ J K R H.hc6 m 0).trans_lt
        (lt_rpow7_of_lt (tp_weight_le H m)
          (exponent_gt_lead0 m hok hR hi hl B.hs2 B.hA0 B.hAJ B.hE))
    · rw [tp_coeff_term_of_lt hp c τ J K R m (Nat.pos_of_ne_zero hi), norm_zero]
      exact rpow7_pos _
  have hsmall := norm_sum_sub_filter_lt Ecert PMono.lead0
    (fun m => (PowerSeries.coeff 0) (termSeries hp c τ J K R m)) (rpow7_pos (-A)) hnl
  have hlead : ((Ecert.filter PMono.lead0).map
      fun m => (PowerSeries.coeff 0) (termSeries hp c τ J K R m)).sum = 12 * J ^ 2 - 1 := by
    have e1 : (PowerSeries.coeff 0) (termSeries hp c τ J K R lm01) =
        kappa hp τ J K R lm01 * c ^ 0 := tp_coeff_term_self hp c τ J K R lm01
    have e2 : (PowerSeries.coeff 0) (termSeries hp c τ J K R lm02) =
        kappa hp τ J K R lm02 * c ^ 0 := tp_coeff_term_self hp c τ J K R lm02
    rw [Ecert_lead0]
    show (PowerSeries.coeff 0) (termSeries hp c τ J K R lm01) +
      ((PowerSeries.coeff 0) (termSeries hp c τ J K R lm02) + 0) = _
    rw [e1, e2, tp_kappa_lm01, tp_kappa_lm02]
    ring
  rw [hlead] at hsmall
  rw [tp_coeff_fSer24, tp_prin_low hp c τ J K R (by norm_num : (0 : ℕ) < 3), zero_add]
  exact tp_norm_of_sub_lt (tp_bal0_J H B hRA hG hHK) hsmall

/-- **The linear coefficient.** `‖a₁‖ = 7^{-(A + ρ - T)}`. -/
theorem tp_bal0_one :
    ‖(PowerSeries.coeff 1) (fSer24 hp c τ J K R)‖ = (7 : ℝ) ^ (-(A + 7 / 24 - T)) := by
  have hT := H.hT
  have hnl : ∀ m ∈ Ecert, m.lead1 = false →
      ‖(PowerSeries.coeff 1) (termSeries hp c τ J K R m)‖ < (7 : ℝ) ^ (-(A + 7 / 24 - T)) := by
    intro m hm hl
    have hok : m.ok = true := List.all_eq_true.mp Ecert_ok m hm
    have hR : m.okR = true := List.all_eq_true.mp Ecert_okR m hm
    rcases Nat.lt_or_ge m.i 2 with hlt | hge
    · rcases Nat.eq_zero_or_pos m.i with hi0 | hipos
      · have hW : ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i ≤ (7 : ℝ) ^ (-A) :=
          le_rpow7_of_le (tp_weight_le H m)
            (exponent_ge_i0 m hok hi0 B.hs2 B.hA0 B.hAJ B.hE hRA)
        have hlt1 : m.i < 1 := by omega
        have h := tp_term_le_c H m hW hlt1
        refine h.trans_lt ?_
        rw [H.hc, rpow7_mul]
        exact rpow7_lt_rpow7.mpr (by linarith)
      · have hi1 : m.i = 1 := by omega
        exact (norm_coeff_termSeries_le hp c τ J K R H.hc6 m 1).trans_lt
          (lt_rpow7_of_lt (tp_weight_le H m)
            (exponent_gt_lead1 m hok hR hi1 hl B.hs2 H.hT B.hA0 B.hAJ B.hE hRA))
    · have h1lt : 1 < m.i := by omega
      rw [tp_coeff_term_of_lt hp c τ J K R m h1lt, norm_zero]
      exact rpow7_pos _
  have hsmall := norm_sum_sub_filter_lt Ecert PMono.lead1
    (fun m => (PowerSeries.coeff 1) (termSeries hp c τ J K R m))
    (rpow7_pos (-(A + 7 / 24 - T))) hnl
  have hlead : ((Ecert.filter PMono.lead1).map
      fun m => (PowerSeries.coeff 1) (termSeries hp c τ J K R m)).sum =
      τ * c * (3 * (12 * J ^ 2 - 1 - 4 * ιC hp * K ^ 2)) := by
    have e1 : (PowerSeries.coeff 1) (termSeries hp c τ J K R lm11) =
        kappa hp τ J K R lm11 * c ^ 1 := tp_coeff_term_self hp c τ J K R lm11
    have e2 : (PowerSeries.coeff 1) (termSeries hp c τ J K R lm12) =
        kappa hp τ J K R lm12 * c ^ 1 := tp_coeff_term_self hp c τ J K R lm12
    have e3 : (PowerSeries.coeff 1) (termSeries hp c τ J K R lm13) =
        kappa hp τ J K R lm13 * c ^ 1 := tp_coeff_term_self hp c τ J K R lm13
    rw [Ecert_lead1]
    show (PowerSeries.coeff 1) (termSeries hp c τ J K R lm11) +
      ((PowerSeries.coeff 1) (termSeries hp c τ J K R lm12) +
        ((PowerSeries.coeff 1) (termSeries hp c τ J K R lm13) + 0)) = _
    rw [e1, e2, e3, tp_kappa_lm11, tp_kappa_lm12, tp_kappa_lm13]
    ring
  have hnorm : ‖τ * c * (3 * (12 * J ^ 2 - 1 - 4 * ιC hp * K ^ 2))‖ =
      (7 : ℝ) ^ (-(A + 7 / 24 - T)) := by
    rw [norm_mul, norm_mul, norm_mul, tp_norm_three, one_mul, tp_bal0_J4 H B hRA hG hHK, H.hτ,
      H.hc, rpow7_mul, rpow7_mul]
    congr 1
    ring
  rw [hlead] at hsmall
  rw [tp_coeff_fSer24, tp_prin_low hp c τ J K R (by norm_num : (1 : ℕ) < 3), zero_add]
  exact tp_norm_of_sub_lt hnorm hsmall

end Bal0

/-! ## Proposition 11.20 -/

/-- **Proposition 11.20** (the balanced case with cancellation): if `s + 2 v(K) = A`, `A ≤ 0`,
`A ≤ 2 v(J)`, `s ≥ 2`, `v(R) + s ≥ A`, `‖hK²‖ = 7^{-A}`, the cubic constant cancels,
`‖12J² - 1 - 12hK²‖ < 7^{-A}`, and all nonunit places have the same valuation, then at most four
nonunit places lie on the disc `v(1 - y) ≥ 7/24`. -/
theorem tpole_card_le_four_bal0 (hp : ℤ_[7]) (hhp0 : hp ≠ 0) (τ J K R : C7)
    {s T eJ eK eR A : ℝ} (hs2 : 2 ≤ s) (hT : 1 ≤ T) (hh : ‖hp‖ = (7 : ℝ) ^ (-s))
    (hτ : ‖τ‖ = (7 : ℝ) ^ (-(-T))) (hJ : ‖J‖ ≤ (7 : ℝ) ^ (-eJ)) (hK : ‖K‖ ≤ (7 : ℝ) ^ (-eK))
    (hR : ‖R‖ ≤ (7 : ℝ) ^ (-eR)) (hA0 : A ≤ 0) (hAJ : A ≤ 2 * eJ) (hE : s + 2 * eK = A)
    (hRA : A ≤ eR + s)
    (hG : ‖12 * J ^ 2 - 1 - 12 * ιC hp * K ^ 2‖ < (7 : ℝ) ^ (-A))
    (hHK : ‖ιC hp * K ^ 2‖ = (7 : ℝ) ^ (-A))
    {N M : ℕ} (hN : Nat.Coprime 7 N) (hNM : (N : ℤ_[7]) * hp = M) (S : Finset C7) {r : ℝ}
    (hr : ∀ v ∈ S, ‖v‖ = r)
    (hS : ∀ v ∈ S, v ≠ 0 ∧ ‖v‖ ≤ (7 : ℝ) ^ (-(7 / 24 : ℝ)) ∧
      ∃ Xv : C7, ‖1 + Xv‖ < 1 ∧ (-Xv) ^ N = (1 - v) ^ M ∧
      hessDet 1 (-ιC hp) τ Xv ((1 - v) / v) ≠ 0 ∧
      lam 1 (-ιC hp) τ (J - ιC hp * K) (-(ιC hp * J) + τ * K) Xv ((1 - v) / v) 1 =
        Rscalar (ιC hp) τ J K R) :
    S.card ≤ 4 := by
  classical
  by_contra hcard
  have h5 : 5 ≤ S.card := by omega
  obtain ⟨c, hc⟩ := exists_norm_rho
  have H : TPoleHyp hp c τ J K R s T eJ eK eR :=
    ⟨hc, by rw [norm_ιC]; exact hh, hτ, hJ, hK, hR, by linarith, hT⟩
  have B : TPoleBal s eJ eK A := ⟨hs2, hA0, hAJ, hE⟩
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr H.c_ne
  -- a point of `S` and its circle
  obtain ⟨v₀, hv₀S⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hv₀0, hv₀c, -⟩ := hS v₀ hv₀S
  have hv₀c' : ‖v₀‖ ≤ ‖c‖ := by rw [hc]; exact hv₀c
  have hv₀pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀0
  have hv₀6 : 7 * ‖v₀‖ ^ 6 < 1 := by
    have h6 : ‖v₀‖ ^ 6 ≤ ‖c‖ ^ 6 := pow_le_pow_left₀ (norm_nonneg _) hv₀c' 6
    have := H.hc6
    linarith
  -- the coefficients on the circle of `v₀`
  have hb : ∀ n, (PowerSeries.coeff n) (fSer24 hp v₀ τ J K R) =
      (v₀ / c) ^ n * (PowerSeries.coeff n) (fSer24 hp c τ J K R) := fun n => by
    have hcn : c ^ n ≠ 0 := pow_ne_zero n H.c_ne
    rw [tp_coeff_fSer24_scale hp v₀ τ J K R n, tp_coeff_fSer24_scale hp c τ J K R n, div_pow]
    calc v₀ ^ n * (PowerSeries.coeff n) (fSer24 hp 1 τ J K R)
        = v₀ ^ n * (PowerSeries.coeff n) (fSer24 hp 1 τ J K R) * (c ^ n / c ^ n) := by
          rw [div_self hcn, mul_one]
      _ = v₀ ^ n / c ^ n * (c ^ n * (PowerSeries.coeff n) (fSer24 hp 1 τ J K R)) := by ring
  have hx0 : 0 < ‖v₀ / c‖ := by
    rw [norm_div]
    exact div_pos hv₀pos hcpos
  have hx1 : ‖v₀ / c‖ ≤ 1 := by
    rw [norm_div, div_le_one hcpos]
    exact hv₀c'
  have hbn : ∀ n, ‖(PowerSeries.coeff n) (fSer24 hp v₀ τ J K R)‖ =
      ‖v₀ / c‖ ^ n * ‖(PowerSeries.coeff n) (fSer24 hp c τ J K R)‖ := fun n => by
    rw [hb n, norm_mul, norm_pow]
  -- no coefficient beyond degree five is the largest on that circle
  have htail : ∀ n, 5 < n → ∃ j, j ≤ 5 ∧ ‖(PowerSeries.coeff n) (fSer24 hp v₀ τ J K R)‖ <
      ‖(PowerSeries.coeff j) (fSer24 hp v₀ τ J K R)‖ := by
    intro n hn
    obtain ⟨j, hj, hlt⟩ := tp_bal0_tail H B hRA hG hHK n hn
    refine ⟨j, hj, ?_⟩
    rw [hbn n, hbn j]
    calc ‖v₀ / c‖ ^ n * ‖(PowerSeries.coeff n) (fSer24 hp c τ J K R)‖
        < ‖v₀ / c‖ ^ n * ‖(PowerSeries.coeff j) (fSer24 hp c τ J K R)‖ :=
          mul_lt_mul_of_pos_left hlt (pow_pos hx0 n)
      _ ≤ ‖v₀ / c‖ ^ j * ‖(PowerSeries.coeff j) (fSer24 hp c τ J K R)‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx0.le hx1 (by omega))
            (norm_nonneg _)
  -- five zeros on the unit circle of the rescaled series
  obtain ⟨θ, hθ0, hθ1, hcθ, hθc⟩ := tp_exists_theta hv₀6
  have hnull := null_coeff_fSer24 hp hv₀6 τ J K R hθ0 hθ1 hcθ hθc
  have hinj : Function.Injective fun v : C7 => v / v₀ := fun v w hvw =>
    (div_left_inj' hv₀0).mp hvw
  have hzeros : ∀ x ∈ S.image (fun v : C7 => v / v₀), ‖x‖ = 1 ∧
      StrassmannC.ev (fun n => (PowerSeries.coeff n) (fSer24 hp v₀ τ J K R)) x = 0 := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    show ‖v / v₀‖ = 1 ∧
      StrassmannC.ev (fun n => (PowerSeries.coeff n) (fSer24 hp v₀ τ J K R)) (v / v₀) = 0
    obtain ⟨hv0, -, Xv, hX1, hXN, hdet, hlam⟩ := hS v hv
    have hvv : ‖v‖ = ‖v₀‖ := (hr v hv).trans (hr v₀ hv₀S).symm
    refine ⟨?_, tp_zero hp v₀ τ J K R hv₀6 hv₀0 hhp0 hN hNM hv0 hvv.le hX1 hXN hdet hlam⟩
    rw [norm_div, hvv, div_self hv₀pos.ne']
  have hcard5 : 5 ≤ (S.image fun v : C7 => v / v₀).card := by
    rw [Finset.card_image_of_injective S hinj]
    exact h5
  obtain ⟨h50', hle0'⟩ := StrassmannC.circle_zeros_full hnull 5 htail _ hzeros hcard5
  have h50 : ‖(PowerSeries.coeff 5) (fSer24 hp v₀ τ J K R)‖ =
      ‖(PowerSeries.coeff 0) (fSer24 hp v₀ τ J K R)‖ := h50'
  have h10 : ‖(PowerSeries.coeff 1) (fSer24 hp v₀ τ J K R)‖ ≤
      ‖(PowerSeries.coeff 0) (fSer24 hp v₀ τ J K R)‖ := hle0' 1
  -- back to the radius `‖c‖`
  have hZ0 := tp_bal0_zero H B hRA hG hHK
  have hZ1 := tp_bal0_one H B hRA hG hHK
  have hZ5 := tp_bal0_le H B hRA hG hHK 5
  have e0 : ‖(PowerSeries.coeff 0) (fSer24 hp v₀ τ J K R)‖ =
      ‖(PowerSeries.coeff 0) (fSer24 hp c τ J K R)‖ := by
    rw [hbn 0, pow_zero, one_mul]
  have hx5 : ‖v₀ / c‖ ^ 5 * ‖(PowerSeries.coeff 5) (fSer24 hp c τ J K R)‖ =
      ‖(PowerSeries.coeff 0) (fSer24 hp c τ J K R)‖ := by
    rw [← hbn 5, ← e0]
    exact h50
  have hx1' : ‖v₀ / c‖ * ‖(PowerSeries.coeff 1) (fSer24 hp c τ J K R)‖ ≤
      ‖(PowerSeries.coeff 0) (fSer24 hp c τ J K R)‖ := by
    have h := h10
    rw [hbn 1, pow_one, e0] at h
    exact h
  have key : ‖(PowerSeries.coeff 1) (fSer24 hp c τ J K R)‖ ^ 5 ≤
      ‖(PowerSeries.coeff 0) (fSer24 hp c τ J K R)‖ ^ 4 *
        ‖(PowerSeries.coeff 5) (fSer24 hp c τ J K R)‖ := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hx0 5)
    calc ‖v₀ / c‖ ^ 5 * ‖(PowerSeries.coeff 1) (fSer24 hp c τ J K R)‖ ^ 5
        = (‖v₀ / c‖ * ‖(PowerSeries.coeff 1) (fSer24 hp c τ J K R)‖) ^ 5 := by ring
      _ ≤ ‖(PowerSeries.coeff 0) (fSer24 hp c τ J K R)‖ ^ 5 :=
          pow_le_pow_left₀ (mul_nonneg hx0.le (norm_nonneg _)) hx1' 5
      _ = ‖(PowerSeries.coeff 0) (fSer24 hp c τ J K R)‖ ^ 4 *
            (‖v₀ / c‖ ^ 5 * ‖(PowerSeries.coeff 5) (fSer24 hp c τ J K R)‖) := by
          rw [hx5]
          ring
      _ = ‖v₀ / c‖ ^ 5 * (‖(PowerSeries.coeff 0) (fSer24 hp c τ J K R)‖ ^ 4 *
            ‖(PowerSeries.coeff 5) (fSer24 hp c τ J K R)‖) := by ring
  rw [hZ0, hZ1] at key
  have key2 : ((7 : ℝ) ^ (-(A + 7 / 24 - T))) ^ 5 ≤
      ((7 : ℝ) ^ (-A)) ^ 4 * (7 : ℝ) ^ (-(A + 3 * (7 / 24) - 3 * T)) :=
    key.trans (mul_le_mul_of_nonneg_left hZ5 (pow_nonneg (rpow7_pos _).le 4))
  rw [rpow7_npow, rpow7_npow, rpow7_mul] at key2
  have key3 := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 7)).mp key2
  push_cast at key3
  linarith

end NahmDR.Shift11
