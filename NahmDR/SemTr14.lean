import NahmDR.Sem14
import NahmDR.Mod14

/-!
# The rationality test at a point: the contradiction from computed data (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
Setting of `Sem14`: `t` a point of the disc with `‖t‖³ = 1/7`, `σ = ‖t‖`, series `R, D, G` over
`O7` (the block `Ψ₁`, the Hessian, the series of `Disc14`) with hats `R̂, D̂, Ĝ` agreeing modulo
`49` below the degrees `6, 5, 6`, `7 ∣ R̂₀, R̂₁, R̂₂`, `7 ∣ D̂₀, D̂₁`, `‖D̂₂‖ = 1`.

Suppose `G(t) = 0` and `R(t) = r D(t)³` with `r ∈ ℚ` (the value `λ₁ = Ψ₁/D³` is rational).
Then `‖D(t)‖ = σ²` and `‖R(t)‖ ≤ σ³` give `‖7r‖ ≤ 1`; so `7r` is `7`-integral with a digit
`ρ ∈ {0, …, 6}`, `‖7r - ρ‖ ≤ 1/7`, and `7R(t) - ρD(t)³ = (7r - ρ)D(t)³ = O(σ⁹)`. The hats give
the same value to `σ⁹`. Hence if `7R̂ = Q_R Ĝ + c_R + E_R` and `D̂³ = Q_D Ĝ + c_D + E_D` with the
weights of `Sem14` (`7 ∣ Q₀, Q₁, Q₂`, `7^{min(3, ⌊(11 - n)/3⌋)} ∣ Eₙ`), then for every `ρ` the
remainder `c_R - ρ c_D` must be `O(σ⁹)` at `t`; if for every `ρ` its coefficients have norm at
most `7⁻³` or exactly `7⁻²`, and one has norm `7⁻²`, this is impossible (`tr_core`).

`tail_core` is the second half of `Sem14.t2_core`: a hat `F̂` with `‖F̂(t)‖ ≤ σ⁹` and
`‖Ĝ(t)‖ ≤ σ⁶` cannot have a remainder with a dominant term. `coprime_den_of_norm_le`: a rational
of norm at most `1` in `ℂ₇` is `7`-integral.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra NahmDR.SP14
  NahmDR.Mod14 NahmDR.Sem14

namespace NahmDR.SemTr14

/-! ## Rationals of norm at most one -/

theorem nle_subT {x y : C7} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact nle_add hx (by rw [norm_neg]; exact hy)

theorem norm_int_eq_one {z : ℤ} (h : Nat.Coprime 7 z.natAbs) : ‖(z : C7)‖ = 1 := by
  rcases Int.natAbs_eq z with e | e
  · rw [e, Int.cast_natCast]
    exact C7.norm_natCast_eq_one h
  · rw [e, Int.cast_neg, Int.cast_natCast, norm_neg]
    exact C7.norm_natCast_eq_one h

/-- **A rational of norm at most one is `7`-integral.** -/
theorem coprime_den_of_norm_le {q : ℚ} (h : ‖(q : C7)‖ ≤ 1) : Nat.Coprime 7 q.den := by
  by_contra hc
  have h7 : 7 ∣ q.den := (Nat.Prime.dvd_iff_not_coprime (by norm_num : Nat.Prime 7)).mpr hc
  have hnum : Nat.Coprime 7 q.num.natAbs :=
    (Nat.Coprime.coprime_dvd_right h7 q.reduced).symm
  have hn : ‖(q.num : C7)‖ = 1 := norm_int_eq_one hnum
  have hd : ‖((q.den : ℕ) : C7)‖ ≤ 7⁻¹ := norm_nat_dvd7 h7
  have hd0 : ((q.den : ℕ) : C7) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hdpos : 0 < ‖((q.den : ℕ) : C7)‖ := norm_pos_iff.mpr hd0
  have e : (q : C7) = (q.num : C7) / ((q.den : ℕ) : C7) := by
    rw [Rat.cast_def]
  rw [e, norm_div, hn] at h
  have h1 : 1 ≤ ‖((q.den : ℕ) : C7)‖ := by
    rwa [div_le_one hdpos] at h
  linarith

/-- The residue of a `7`-integral rational: a digit `ρ < 7` with `‖q - ρ‖ ≤ 1/7`. -/
theorem digit_of_rat {q : ℚ} (hq : Nat.Coprime 7 q.den) :
    (qmod 1 q).val < 7 ∧ ‖(q : C7) - (((qmod 1 q).val : ℕ) : C7)‖ ≤ 7⁻¹ := by
  refine ⟨by simpa using ZMod.val_lt (qmod 1 q), ?_⟩
  have h : πk 1 (qO q hq) = πk 1 ((((qmod 1 q).val : ℕ) : O7)) := by
    rw [πk_qO, ← ιk_natCast, ZMod.natCast_zmod_val]
  rw [πk_eq, coe_qO] at h
  have e : ((((qmod 1 q).val : ℕ) : O7) : C7) = (((qmod 1 q).val : ℕ) : C7) := rfl
  rw [e] at h
  exact h.trans_eq (pow_one _)

section Sigma

variable {t : O7} (ht : ‖(t : C7)‖ < 1) (hs3 : ‖(t : C7)‖ ^ 3 = 7⁻¹)

include hs3

/-- **`‖D̂(t)‖ = σ²`** if `7 ∣ D̂₀, D̂₁` and `‖D̂₂‖ = 1`. -/
theorem dhat_norm (Dh : PowerSeries O7)
    (h0 : ‖((coeff 0 Dh : O7) : C7)‖ ≤ 7⁻¹) (h1 : ‖((coeff 1 Dh : O7) : C7)‖ ≤ 7⁻¹)
    (h2 : ‖((coeff 2 Dh : O7) : C7)‖ = 1) : ‖((evO t ht Dh : O7) : C7)‖ = ‖(t : C7)‖ ^ 2 := by
  have hrest : ‖((evO t ht (Dh - C (coeff 2 Dh) * X ^ 2) : O7) : C7)‖ ≤ ‖(t : C7)‖ ^ 3 := by
    refine norm_ev_le _ ht (pow_nonneg (norm_nonneg _) _) fun n => ?_
    rw [map_sub, coeff_C_mul_X_pow]
    by_cases hn2 : n = 2
    · subst hn2
      rw [if_pos rfl, sub_self, ZeroMemClass.coe_zero, norm_zero, zero_mul]
      exact pow_nonneg (norm_nonneg _) _
    · rw [if_neg hn2, sub_zero]
      rcases Nat.lt_or_ge n 2 with hn | hn
      · have hb : ‖((coeff n Dh : O7) : C7)‖ ≤ 7⁻¹ := by
          interval_cases n
          · exact h0
          · exact h1
        calc ‖((coeff n Dh : O7) : C7)‖ * ‖(t : C7)‖ ^ n ≤ 7⁻¹ * ‖(t : C7)‖ ^ n :=
              mul_le_mul_of_nonneg_right hb (pow_nonneg (norm_nonneg _) _)
          _ = ‖(t : C7)‖ ^ (3 + n) := by rw [← hs3, ← pow_add]
          _ ≤ ‖(t : C7)‖ ^ 3 := sig_anti hs3 (by omega)
      · calc ‖((coeff n Dh : O7) : C7)‖ * ‖(t : C7)‖ ^ n ≤ 1 * ‖(t : C7)‖ ^ n :=
              mul_le_mul_of_nonneg_right (mem_O7.mp (coeff n Dh).2) (pow_nonneg (norm_nonneg _) _)
          _ = ‖(t : C7)‖ ^ n := one_mul _
          _ ≤ ‖(t : C7)‖ ^ 3 := sig_anti hs3 (by omega)
  have e1 : evO t ht (Dh - C (coeff 2 Dh) * X ^ 2) = evO t ht Dh - coeff 2 Dh * t ^ 2 := by
    rw [map_sub, map_mul, map_pow, NahmDR.TCount.evO_C, NahmDR.TCount.evO_X]
  have e2 : ((evO t ht Dh : O7) : C7) = ((coeff 2 Dh : O7) : C7) * (t : C7) ^ 2 +
      ((evO t ht (Dh - C (coeff 2 Dh) * X ^ 2) : O7) : C7) := by
    rw [e1]
    simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    ring
  have n2 : ‖((coeff 2 Dh : O7) : C7) * (t : C7) ^ 2‖ = ‖(t : C7)‖ ^ 2 := by
    rw [norm_mul, norm_pow, h2, one_mul]
  have hlt : ‖((evO t ht (Dh - C (coeff 2 Dh) * X ^ 2) : O7) : C7)‖ <
      ‖((coeff 2 Dh : O7) : C7) * (t : C7) ^ 2‖ := by
    rw [n2]
    exact lt_of_le_of_lt hrest (sig_strict hs3 (by norm_num))
  rw [e2, nadd_of_lt hlt, n2]

/-- **The remainder of a hat with a small value** cannot have a dominant term
(the second half of `Sem14.t2_core`). -/
theorem tail_core (Fh Qh Gh ch : PowerSeries O7) (zc : ∀ n, 3 ≤ n → coeff n ch = 0)
    (sQ : ∀ n < 3, ‖((coeff n Qh : O7) : C7)‖ ≤ 7⁻¹)
    (sE : ∀ n < 9, ‖((coeff n (Fh - Qh * Gh - ch) : O7) : C7)‖ ≤ 7⁻¹ ^ min 3 ((11 - n) / 3))
    (hc : ∀ n < 3, ‖((coeff n ch : O7) : C7)‖ ≤ 7⁻¹ ^ 3 ∨ ‖((coeff n ch : O7) : C7)‖ = 7⁻¹ ^ 2)
    (hc' : ∃ n < 3, ‖((coeff n ch : O7) : C7)‖ = 7⁻¹ ^ 2)
    (nF : ‖((evO t ht Fh : O7) : C7)‖ ≤ ‖(t : C7)‖ ^ 9)
    (nG : ‖((evO t ht Gh : O7) : C7)‖ ≤ ‖(t : C7)‖ ^ 6) : False := by
  have σ0 : 0 ≤ ‖(t : C7)‖ := norm_nonneg _
  have hpos : 0 < ‖(t : C7)‖ := sig_pos hs3
  have nQ := hat_le ht hs3 Qh (j := 3) le_rfl sQ
  -- the remainder is `O(σ⁹)`
  obtain ⟨Es, hEs⟩ : ∃ E : PowerSeries O7, E = Fh - Qh * Gh - ch := ⟨_, rfl⟩
  have nE : ‖((evO t ht Es : O7) : C7)‖ ≤ ‖(t : C7)‖ ^ 9 := by
    refine norm_ev_le Es ht (pow_nonneg σ0 _) fun n => ?_
    by_cases hn : n < 9
    · have h := sE n hn
      rw [← hEs] at h
      calc ‖((coeff n Es : O7) : C7)‖ * ‖(t : C7)‖ ^ n
          ≤ 7⁻¹ ^ min 3 ((11 - n) / 3) * ‖(t : C7)‖ ^ n :=
            mul_le_mul_of_nonneg_right h (pow_nonneg σ0 _)
        _ = ‖(t : C7)‖ ^ (3 * min 3 ((11 - n) / 3) + n) := by rw [sev_pow hs3, ← pow_add]
        _ ≤ ‖(t : C7)‖ ^ 9 := sig_anti hs3 (by interval_cases n <;> decide)
    · push_neg at hn
      calc ‖((coeff n Es : O7) : C7)‖ * ‖(t : C7)‖ ^ n ≤ 1 * ‖(t : C7)‖ ^ n :=
            mul_le_mul_of_nonneg_right (mem_O7.mp (coeff n Es).2) (pow_nonneg σ0 _)
        _ = ‖(t : C7)‖ ^ n := one_mul _
        _ ≤ ‖(t : C7)‖ ^ 9 := sig_anti hs3 hn
  have vE : ((evO t ht Es : O7) : C7) = ((evO t ht Fh : O7) : C7) -
      ((evO t ht Qh : O7) : C7) * ((evO t ht Gh : O7) : C7) - ((evO t ht ch : O7) : C7) := by
    rw [hEs, map_sub, map_sub, map_mul]
    simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul]
  -- so `ĉ(t)` is `O(σ⁹)`
  have ncv : ‖((evO t ht ch : O7) : C7)‖ ≤ ‖(t : C7)‖ ^ 9 := by
    have e : ((evO t ht ch : O7) : C7) = ((evO t ht Fh : O7) : C7) +
        -(((evO t ht Qh : O7) : C7) * ((evO t ht Gh : O7) : C7)) +
        -((evO t ht Es : O7) : C7) := by
      rw [vE]
      ring
    rw [e]
    refine nle_add (nle_add nF ?_) ?_
    · rw [norm_neg, norm_mul]
      calc ‖((evO t ht Qh : O7) : C7)‖ * ‖((evO t ht Gh : O7) : C7)‖
          ≤ ‖(t : C7)‖ ^ 3 * ‖(t : C7)‖ ^ 6 := mul_le_mul nQ nG (norm_nonneg _) (pow_nonneg σ0 _)
        _ = ‖(t : C7)‖ ^ 9 := by rw [← pow_add]
    · rw [norm_neg]
      exact nE
  -- but its dominant term is larger
  have vc : ((evO t ht ch : O7) : C7) = ((coeff 0 ch : O7) : C7) +
      ((coeff 1 ch : O7) : C7) * (t : C7) + ((coeff 2 ch : O7) : C7) * (t : C7) ^ 2 := by
    rw [ev_poly ch ht zc]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
  have tb : ∀ n < 3, ‖((coeff n ch : O7) : C7) * (t : C7) ^ n‖ ≤ ‖(t : C7)‖ ^ (3 * 2 + n) := by
    intro n hn
    rw [norm_mul, norm_pow]
    rcases hc n hn with h | h
    · calc ‖((coeff n ch : O7) : C7)‖ * ‖(t : C7)‖ ^ n ≤ 7⁻¹ ^ 3 * ‖(t : C7)‖ ^ n :=
          mul_le_mul_of_nonneg_right h (pow_nonneg σ0 _)
        _ = ‖(t : C7)‖ ^ (3 * 3 + n) := by rw [sev_pow hs3, ← pow_add]
        _ ≤ ‖(t : C7)‖ ^ (3 * 2 + n) := sig_anti hs3 (by omega)
    · rw [h, sev_pow hs3, ← pow_add]
  have ts : ∀ n < 3, ‖((coeff n ch : O7) : C7)‖ ≤ 7⁻¹ ^ 3 →
      ‖((coeff n ch : O7) : C7) * (t : C7) ^ n‖ ≤ ‖(t : C7)‖ ^ 9 := by
    intro n hn h
    rw [norm_mul, norm_pow]
    calc ‖((coeff n ch : O7) : C7)‖ * ‖(t : C7)‖ ^ n ≤ 7⁻¹ ^ 3 * ‖(t : C7)‖ ^ n :=
          mul_le_mul_of_nonneg_right h (pow_nonneg σ0 _)
      _ = ‖(t : C7)‖ ^ (3 * 3 + n) := by rw [sev_pow hs3, ← pow_add]
      _ ≤ ‖(t : C7)‖ ^ 9 := sig_anti hs3 (by omega)
  have te : ∀ n < 3, ‖((coeff n ch : O7) : C7)‖ = 7⁻¹ ^ 2 →
      ‖((coeff n ch : O7) : C7) * (t : C7) ^ n‖ = ‖(t : C7)‖ ^ (3 * 2 + n) := by
    intro n hn h
    rw [norm_mul, norm_pow, h, sev_pow hs3, ← pow_add]
  have b1 := tb 1 (by norm_num)
  have b2 := tb 2 (by norm_num)
  rw [pow_one] at b1
  have big : ‖(t : C7)‖ ^ 9 < ‖((coeff 0 ch : O7) : C7) + ((coeff 1 ch : O7) : C7) * (t : C7) +
      ((coeff 2 ch : O7) : C7) * (t : C7) ^ 2‖ := by
    apply quad_big
    rcases hc 0 (by norm_num) with h0 | h0
    · rcases hc 1 (by norm_num) with h1 | h1
      · -- the dominant term is `ĉ₂ s²`
        obtain ⟨k, hk, hk2⟩ := hc'
        have h2 : ‖((coeff 2 ch : O7) : C7)‖ = 7⁻¹ ^ 2 := by
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
          · rw [hk2] at h0
            norm_num at h0
          · rw [hk2] at h1
            norm_num at h1
          · exact hk2
        have e2 := te 2 (by norm_num) h2
        have a0 := ts 0 (by norm_num) h0
        have a1 := ts 1 (by norm_num) h1
        rw [pow_zero, mul_one] at a0
        rw [pow_one] at a1
        right
        right
        refine ⟨?_, ?_, ?_⟩
        · rw [e2]
          exact lt_of_le_of_lt a0 (sig_strict hs3 (by norm_num))
        · rw [e2]
          exact lt_of_le_of_lt a1 (sig_strict hs3 (by norm_num))
        · rw [e2]
          exact sig_strict hs3 (by norm_num)
      · -- the dominant term is `ĉ₁ s`
        have e1 := te 1 (by norm_num) h1
        have a0 := ts 0 (by norm_num) h0
        rw [pow_zero, mul_one] at a0
        rw [pow_one] at e1
        right
        left
        refine ⟨?_, ?_, ?_⟩
        · rw [e1]
          exact lt_of_le_of_lt a0 (sig_strict hs3 (by norm_num))
        · rw [e1]
          exact lt_of_le_of_lt b2 (sig_strict hs3 (by norm_num))
        · rw [e1]
          exact sig_strict hs3 (by norm_num)
    · -- the dominant term is `ĉ₀`
      have e0 := te 0 (by norm_num) h0
      rw [pow_zero, mul_one] at e0
      left
      refine ⟨?_, ?_, ?_⟩
      · rw [e0]
        exact lt_of_le_of_lt b1 (sig_strict hs3 (by norm_num))
      · rw [e0]
        exact lt_of_le_of_lt b2 (sig_strict hs3 (by norm_num))
      · rw [e0]
        exact sig_strict hs3 (by norm_num)
  rw [← vc] at big
  exact absurd ncv (not_le.mpr big)

/-- **The rationality test** (module docstring). -/
theorem tr_core (Rs Ds Gs Rh Dh Gh QR cR QD cD : PowerSeries O7) (c7 : O7)
    (h7c : (c7 : C7) = 7) (zR : ∀ n, 6 ≤ n → coeff n Rh = 0) (zD : ∀ n, 5 ≤ n → coeff n Dh = 0)
    (zG : ∀ n, 6 ≤ n → coeff n Gh = 0) (zcR : ∀ n, 3 ≤ n → coeff n cR = 0)
    (zcD : ∀ n, 3 ≤ n → coeff n cD = 0)
    (cR' : ∀ n < 6, ‖((coeff n Rs : O7) : C7) - ((coeff n Rh : O7) : C7)‖ ≤ 7⁻¹ ^ 2)
    (cD' : ∀ n < 5, ‖((coeff n Ds : O7) : C7) - ((coeff n Dh : O7) : C7)‖ ≤ 7⁻¹ ^ 2)
    (cG' : ∀ n < 6, ‖((coeff n Gs : O7) : C7) - ((coeff n Gh : O7) : C7)‖ ≤ 7⁻¹ ^ 2)
    (sR : ∀ n < 3, ‖((coeff n Rh : O7) : C7)‖ ≤ 7⁻¹)
    (sD0 : ‖((coeff 0 Dh : O7) : C7)‖ ≤ 7⁻¹) (sD1 : ‖((coeff 1 Dh : O7) : C7)‖ ≤ 7⁻¹)
    (uD : ‖((coeff 2 Dh : O7) : C7)‖ = 1)
    (sQR : ∀ n < 3, ‖((coeff n QR : O7) : C7)‖ ≤ 7⁻¹)
    (sQD : ∀ n < 3, ‖((coeff n QD : O7) : C7)‖ ≤ 7⁻¹)
    (sER : ∀ n < 9, ‖((coeff n (C c7 * Rh - QR * Gh - cR) : O7) : C7)‖ ≤
      7⁻¹ ^ min 3 ((11 - n) / 3))
    (sED : ∀ n < 9, ‖((coeff n (Dh * Dh * Dh - QD * Gh - cD) : O7) : C7)‖ ≤
      7⁻¹ ^ min 3 ((11 - n) / 3))
    (hc : ∀ ρ : ℕ, ρ < 7 → ∀ n < 3, ‖((coeff n (cR - C (ρ : O7) * cD) : O7) : C7)‖ ≤ 7⁻¹ ^ 3 ∨
      ‖((coeff n (cR - C (ρ : O7) * cD) : O7) : C7)‖ = 7⁻¹ ^ 2)
    (hc' : ∀ ρ : ℕ, ρ < 7 → ∃ n < 3, ‖((coeff n (cR - C (ρ : O7) * cD) : O7) : C7)‖ = 7⁻¹ ^ 2)
    (hG : evO t ht Gs = 0) {r : ℚ}
    (hr : ((evO t ht Rs : O7) : C7) = (r : C7) * ((evO t ht Ds : O7) : C7) ^ 3) : False := by
  have σ0 : 0 ≤ ‖(t : C7)‖ := norm_nonneg _
  have hpos : 0 < ‖(t : C7)‖ := sig_pos hs3
  -- the hats approximate the values
  have eR := close_ev ht hs3 Rs Rh (N := 6) (K := 6) le_rfl le_rfl zR cR'
  have eD := close_ev ht hs3 Ds Dh (N := 5) (K := 5) le_rfl (by norm_num) zD cD'
  have eG := close_ev ht hs3 Gs Gh (N := 6) (K := 6) le_rfl le_rfl zG cG'
  have nRh := hat_le ht hs3 Rh (j := 3) le_rfl sR
  have nDh := dhat_norm ht hs3 Dh sD0 sD1 uD
  -- `‖D(t)‖ = σ²`, `‖R(t)‖ ≤ σ³`
  have nDs : ‖((evO t ht Ds : O7) : C7)‖ = ‖(t : C7)‖ ^ 2 := by
    have hlt : ‖((evO t ht Ds : O7) : C7) - ((evO t ht Dh : O7) : C7)‖ <
        ‖((evO t ht Dh : O7) : C7)‖ := by
      rw [nDh]
      exact lt_of_le_of_lt eD (sig_strict hs3 (by norm_num))
    have e := nadd_of_lt hlt
    have e2 : ((evO t ht Dh : O7) : C7) + (((evO t ht Ds : O7) : C7) - ((evO t ht Dh : O7) : C7)) =
        ((evO t ht Ds : O7) : C7) := by ring
    rw [e2, nDh] at e
    exact e
  have nRs : ‖((evO t ht Rs : O7) : C7)‖ ≤ ‖(t : C7)‖ ^ 3 := by
    have e : ((evO t ht Rs : O7) : C7) = ((evO t ht Rh : O7) : C7) +
        (((evO t ht Rs : O7) : C7) - ((evO t ht Rh : O7) : C7)) := by ring
    rw [e]
    exact nle_add nRh (eR.trans (sig_anti hs3 (by norm_num)))
  -- `‖7r‖ ≤ 1`
  have s6 : ‖(t : C7)‖ ^ 6 = 7⁻¹ ^ 2 := by
    have e6 : ‖(t : C7)‖ ^ 6 = (‖(t : C7)‖ ^ 3) ^ 2 := by ring
    rw [e6, hs3]
  have nr : ‖(r : C7)‖ ≤ 7 := by
    have h := nRs
    rw [hr, norm_mul, norm_pow, nDs, ← pow_mul] at h
    rw [show (2 * 3 : ℕ) = 6 by norm_num, s6] at h
    have h3 : ‖(t : C7)‖ ^ 3 = 7⁻¹ := hs3
    rw [h3] at h
    have h49 : (0 : ℝ) < 7⁻¹ ^ 2 := by norm_num
    have := (le_div_iff₀ h49).mpr h
    calc ‖(r : C7)‖ ≤ 7⁻¹ / 7⁻¹ ^ 2 := this
      _ = 7 := by norm_num
  have nr' : ‖(((7 * r : ℚ)) : C7)‖ ≤ 1 := by
    rw [Rat.cast_mul, norm_mul, Rat.cast_ofNat, C7.norm_seven]
    calc 7⁻¹ * ‖(r : C7)‖ ≤ 7⁻¹ * 7 := mul_le_mul_of_nonneg_left nr (by norm_num)
      _ = 1 := by norm_num
  have h7r := coprime_den_of_norm_le nr'
  obtain ⟨hρ7, hρ⟩ := digit_of_rat h7r
  set ρ : ℕ := (qmod 1 (7 * r)).val with hρdef
  -- `7R(t) - ρD(t)³ = (7r - ρ) D(t)³ = O(σ⁹)`
  have nF0 : ‖7 * ((evO t ht Rs : O7) : C7) - (ρ : C7) * ((evO t ht Ds : O7) : C7) ^ 3‖ ≤
      ‖(t : C7)‖ ^ 9 := by
    have e : 7 * ((evO t ht Rs : O7) : C7) - (ρ : C7) * ((evO t ht Ds : O7) : C7) ^ 3 =
        (((7 * r : ℚ) : C7) - (ρ : C7)) * ((evO t ht Ds : O7) : C7) ^ 3 := by
      rw [hr, Rat.cast_mul, Rat.cast_ofNat]
      ring
    rw [e, norm_mul, norm_pow, nDs, ← pow_mul]
    calc ‖((7 * r : ℚ) : C7) - (ρ : C7)‖ * ‖(t : C7)‖ ^ (2 * 3) ≤ 7⁻¹ * ‖(t : C7)‖ ^ (2 * 3) :=
          mul_le_mul_of_nonneg_right hρ (pow_nonneg σ0 _)
      _ = ‖(t : C7)‖ ^ 9 := by rw [← hs3, ← pow_add]
  -- the hat value
  have hρc : (((ρ : ℕ) : O7) : C7) = (ρ : C7) := rfl
  obtain ⟨Fh, hFh⟩ : ∃ F : PowerSeries O7, F = C c7 * Rh - C (ρ : O7) * (Dh * Dh * Dh) := ⟨_, rfl⟩
  have vF : ((evO t ht Fh : O7) : C7) = 7 * ((evO t ht Rh : O7) : C7) -
      (ρ : C7) * ((evO t ht Dh : O7) : C7) ^ 3 := by
    rw [hFh]
    simp only [map_sub, map_mul, NahmDR.TCount.evO_C, AddSubgroupClass.coe_sub,
      MulMemClass.coe_mul, h7c, hρc]
    ring
  have nF : ‖((evO t ht Fh : O7) : C7)‖ ≤ ‖(t : C7)‖ ^ 9 := by
    have e : ((evO t ht Fh : O7) : C7) =
        (7 * ((evO t ht Rs : O7) : C7) - (ρ : C7) * ((evO t ht Ds : O7) : C7) ^ 3) +
        (7 * (((evO t ht Rh : O7) : C7) - ((evO t ht Rs : O7) : C7)) +
          (ρ : C7) * ((((evO t ht Ds : O7) : C7) - ((evO t ht Dh : O7) : C7)) *
            (((evO t ht Ds : O7) : C7) ^ 2 + ((evO t ht Ds : O7) : C7) * ((evO t ht Dh : O7) : C7) +
              ((evO t ht Dh : O7) : C7) ^ 2))) := by
      rw [vF]
      ring
    rw [e]
    refine nle_add nF0 (nle_add ?_ ?_)
    · rw [norm_mul, C7.norm_seven]
      have h1 : ‖((evO t ht Rh : O7) : C7) - ((evO t ht Rs : O7) : C7)‖ ≤ ‖(t : C7)‖ ^ 6 := by
        rw [norm_sub_rev]
        exact eR
      calc 7⁻¹ * ‖((evO t ht Rh : O7) : C7) - ((evO t ht Rs : O7) : C7)‖
          ≤ 7⁻¹ * ‖(t : C7)‖ ^ 6 := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = ‖(t : C7)‖ ^ 9 := by rw [← hs3, ← pow_add]
    · rw [norm_mul, norm_mul]
      have hρ1 : ‖(ρ : C7)‖ ≤ 1 := norm_nat_le ρ
      have hsq : ‖((evO t ht Ds : O7) : C7) ^ 2 + ((evO t ht Ds : O7) : C7) * ((evO t ht Dh : O7) : C7) +
          ((evO t ht Dh : O7) : C7) ^ 2‖ ≤ ‖(t : C7)‖ ^ 4 := by
        refine nle_add (nle_add ?_ ?_) ?_
        · exact le_of_eq (by rw [norm_pow, nDs, ← pow_mul])
        · exact le_of_eq (by rw [norm_mul, nDs, nDh, ← pow_add])
        · exact le_of_eq (by rw [norm_pow, nDh, ← pow_mul])
      calc ‖(ρ : C7)‖ * (‖((evO t ht Ds : O7) : C7) - ((evO t ht Dh : O7) : C7)‖ *
            ‖((evO t ht Ds : O7) : C7) ^ 2 + ((evO t ht Ds : O7) : C7) * ((evO t ht Dh : O7) : C7) +
              ((evO t ht Dh : O7) : C7) ^ 2‖)
          ≤ 1 * (‖(t : C7)‖ ^ 5 * ‖(t : C7)‖ ^ 4) :=
            mul_le_mul hρ1 (mul_le_mul eD hsq (norm_nonneg _) (pow_nonneg σ0 _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
        _ = ‖(t : C7)‖ ^ 9 := by rw [one_mul, ← pow_add]
  -- `Ĝ(t)` is `O(σ⁶)`
  have nG : ‖((evO t ht Gh : O7) : C7)‖ ≤ ‖(t : C7)‖ ^ 6 := by
    rw [hG, ZeroMemClass.coe_zero, zero_sub, norm_neg] at eG
    exact eG
  -- the combined division
  have hρle : ‖((ρ : O7) : C7)‖ ≤ 1 := by
    rw [hρc]
    exact norm_nat_le ρ
  refine tail_core ht hs3 Fh (QR - C (ρ : O7) * QD) Gh (cR - C (ρ : O7) * cD) ?_ ?_ ?_
    (hc ρ hρ7) (hc' ρ hρ7) nF nG
  · intro n hn
    rw [map_sub, coeff_C_mul, zcR n hn, zcD n hn, mul_zero, sub_zero]
  · intro n hn
    rw [map_sub, coeff_C_mul, AddSubgroupClass.coe_sub, MulMemClass.coe_mul]
    refine nle_subT (sQR n hn) ?_
    rw [norm_mul]
    calc ‖((ρ : O7) : C7)‖ * ‖((coeff n QD : O7) : C7)‖ ≤ 1 * 7⁻¹ :=
          mul_le_mul hρle (sQD n hn) (norm_nonneg _) (by norm_num)
      _ = 7⁻¹ := one_mul _
  · intro n hn
    have e : Fh - (QR - C (ρ : O7) * QD) * Gh - (cR - C (ρ : O7) * cD) =
        (C c7 * Rh - QR * Gh - cR) - C (ρ : O7) * (Dh * Dh * Dh - QD * Gh - cD) := by
      rw [hFh]
      ring
    rw [e, map_sub, coeff_C_mul, AddSubgroupClass.coe_sub, MulMemClass.coe_mul]
    refine nle_subT (sER n hn) ?_
    rw [norm_mul]
    calc ‖((ρ : O7) : C7)‖ * ‖((coeff n (Dh * Dh * Dh - QD * Gh - cD) : O7) : C7)‖
        ≤ 1 * 7⁻¹ ^ min 3 ((11 - n) / 3) :=
          mul_le_mul hρle (sED n hn) (norm_nonneg _) (by norm_num)
      _ = 7⁻¹ ^ min 3 ((11 - n) / 3) := one_mul _

end Sigma

end NahmDR.SemTr14
