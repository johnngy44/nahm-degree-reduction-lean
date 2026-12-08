import NahmDR.SP14

/-!
# The single-point test: the contradiction from computed data (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
Let `t` be a point of the disc with `‖t‖³ = 1/7` (`σ = ‖t‖`), and let `R, D, A, J, G` be series
over `O7` (in the application: the blocks `Ψ₁`, the Hessian `D`, `A_G`, `J₂` along the curve and the
series `G` of `Disc14`). Suppose computed polynomials `R̂, D̂, Â, Ĵ, Ĝ` (the hats)

* agree with the series modulo `49` below the degrees `6, 5, 4, 5, 6`,
* have `7 ∣ R̂₀, R̂₁, R̂₂`, `7 ∣ D̂₀, D̂₁`, `7 ∣ Â₀`, `7 ∣ Ĵ₀, Ĵ₁`,

and that `F̂ = 36/5 R̂² + D̂R̂Â + D̂²Ĵ = Q̂Ĝ + ĉ + Ê` with `7 ∣ Q̂₀, Q̂₁, Q̂₂`,
`7^{min(3, ⌊(11 − n)/3⌋)} ∣ Êₙ` for `n < 9`, and `ĉ = ĉ₀ + ĉ₁s + ĉ₂s²` with every `ĉₖ` zero or of
norm `7⁻²`, not all zero. Then `G(t) = 0` and `36/5 R(t)² + D(t)R(t)A(t) + D(t)²J(t) = 0` are
incompatible (`t2_core`): the hats give the second value to `σ⁹` (`SP14.psi_close`), the reduction
against `Ĝ` makes `ĉ(t) = O(σ⁹)` (`SP14.reduce_small`), but the dominant term of `ĉ(t)` has norm
`σ^{6 + k} ≥ σ⁸` (`SP14.quad_big`). If `‖D̂₂‖ = 1` then `D(t) ≠ 0` (`dP_ne_zero`), which is what the
divided form of `Ψ₂` (`Div14.psi2_div`) needs.

`t2key` is the step `key` of `Disc14.disc_core` as a standalone statement: a solution in the residue
disc gives a zero of `G` and the branch form of its second coordinate.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Chart1 NahmDR.FlatExtra
  NahmDR.Cubic22 NahmDR.Soft22 NahmDR.Disc14 NahmDR.SP14

namespace NahmDR.Sem14

/-! ## Values of series and of polynomials -/

/-- The value of a series is at most the largest weighted coefficient. -/
theorem norm_ev_le (f : PowerSeries O7) {t : O7} (ht : ‖(t : C7)‖ < 1) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ n, ‖((coeff n f : O7) : C7)‖ * ‖(t : C7)‖ ^ n ≤ K) :
    ‖((evO t ht f : O7) : C7)‖ ≤ K := by
  rw [coe_evO_eq_ev]
  show ‖∑' n, ((coeff n f : O7) : C7) * (t : C7) ^ n‖ ≤ K
  refine StrassmannC.norm_tsum_le hK fun n => ?_
  rw [norm_mul, norm_pow]
  exact h n

/-- The value of a polynomial (coefficients zero from `N` on) is a finite sum. -/
theorem ev_poly (f : PowerSeries O7) {t : O7} (ht : ‖(t : C7)‖ < 1) {N : ℕ}
    (hf : ∀ n, N ≤ n → coeff n f = 0) :
    ((evO t ht f : O7) : C7) = ∑ n ∈ Finset.range N, ((coeff n f : O7) : C7) * (t : C7) ^ n := by
  rw [coe_evO_eq_ev]
  show ∑' n, ((coeff n f : O7) : C7) * (t : C7) ^ n = _
  have hz : ∀ n ∉ Finset.range N, ((coeff n f : O7) : C7) * (t : C7) ^ n = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [hf n hn, ZeroMemClass.coe_zero, zero_mul]
  exact (hasSum_sum_of_ne_finset_zero hz).tsum_eq

section Sigma

variable {t : O7} (ht : ‖(t : C7)‖ < 1) (hs3 : ‖(t : C7)‖ ^ 3 = 7⁻¹)

include hs3

/-- **A hat with `7 ∣` its first `j` coefficients** (`j ≤ 3`) has value of norm at most `σʲ`. -/
theorem hat_le (f : PowerSeries O7) {j : ℕ} (hj : j ≤ 3)
    (h : ∀ n < j, ‖((coeff n f : O7) : C7)‖ ≤ 7⁻¹) :
    ‖((evO t ht f : O7) : C7)‖ ≤ ‖(t : C7)‖ ^ j := by
  refine norm_ev_le f ht (pow_nonneg (norm_nonneg _) _) fun n => ?_
  by_cases hn : n < j
  · calc ‖((coeff n f : O7) : C7)‖ * ‖(t : C7)‖ ^ n ≤ 7⁻¹ * ‖(t : C7)‖ ^ n :=
          mul_le_mul_of_nonneg_right (h n hn) (pow_nonneg (norm_nonneg _) _)
      _ = ‖(t : C7)‖ ^ (3 + n) := by rw [← hs3, ← pow_add]
      _ ≤ ‖(t : C7)‖ ^ j := sig_anti hs3 (by omega)
  · push_neg at hn
    calc ‖((coeff n f : O7) : C7)‖ * ‖(t : C7)‖ ^ n ≤ 1 * ‖(t : C7)‖ ^ n :=
          mul_le_mul_of_nonneg_right (mem_O7.mp (coeff n f).2) (pow_nonneg (norm_nonneg _) _)
      _ = ‖(t : C7)‖ ^ n := one_mul _
      _ ≤ ‖(t : C7)‖ ^ j := sig_anti hs3 hn

/-- **A hat agreeing modulo `49` below degree `N`** gives the value to `σᴷ` (`K ≤ N`, `K ≤ 6`). -/
theorem close_ev (f g : PowerSeries O7) {N K : ℕ} (hKN : K ≤ N) (hK : K ≤ 6)
    (hg : ∀ n, N ≤ n → coeff n g = 0)
    (hfg : ∀ n < N, ‖((coeff n f : O7) : C7) - ((coeff n g : O7) : C7)‖ ≤ 7⁻¹ ^ 2) :
    ‖((evO t ht f : O7) : C7) - ((evO t ht g : O7) : C7)‖ ≤ ‖(t : C7)‖ ^ K := by
  rw [ev_poly g ht hg, coe_evO_eq_ev]
  refine ev_close ht (fun n => ((coeff n f : O7) : C7)) (fun n => ((coeff n g : O7) : C7))
    (fun n => mem_O7.mp (coeff n f).2) hKN fun n hn => ?_
  calc ‖((coeff n f : O7) : C7) - ((coeff n g : O7) : C7)‖ * ‖(t : C7)‖ ^ n
      ≤ 7⁻¹ ^ 2 * ‖(t : C7)‖ ^ n :=
        mul_le_mul_of_nonneg_right (hfg n hn) (pow_nonneg (norm_nonneg _) _)
    _ = ‖(t : C7)‖ ^ (3 * 2 + n) := by rw [sev_pow hs3, ← pow_add]
    _ ≤ ‖(t : C7)‖ ^ K := sig_anti hs3 (by omega)

/-- **`D(t) ≠ 0`**: if `7 ∣ D̂₀, D̂₁` and `‖D̂₂‖ = 1`, then `‖D̂(t)‖ = σ²`, and `D(t)` is within `σ⁵`. -/
theorem dP_ne_zero (Ds Dh : PowerSeries O7)
    (hc : ‖((evO t ht Ds : O7) : C7) - ((evO t ht Dh : O7) : C7)‖ ≤ ‖(t : C7)‖ ^ 5)
    (h0 : ‖((coeff 0 Dh : O7) : C7)‖ ≤ 7⁻¹) (h1 : ‖((coeff 1 Dh : O7) : C7)‖ ≤ 7⁻¹)
    (h2 : ‖((coeff 2 Dh : O7) : C7)‖ = 1) : ((evO t ht Ds : O7) : C7) ≠ 0 := by
  have hpos : 0 < ‖(t : C7)‖ := sig_pos hs3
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
  have nDh : ‖((evO t ht Dh : O7) : C7)‖ = ‖(t : C7)‖ ^ 2 := by
    rw [e2, nadd_of_lt hlt, n2]
  have hlt2 : ‖((evO t ht Ds : O7) : C7) - ((evO t ht Dh : O7) : C7)‖ <
      ‖((evO t ht Dh : O7) : C7)‖ := by
    rw [nDh]
    exact lt_of_le_of_lt hc (sig_strict hs3 (by norm_num))
  intro hz
  have e3 := nadd_of_lt hlt2
  have e4 : ((evO t ht Dh : O7) : C7) + (((evO t ht Ds : O7) : C7) - ((evO t ht Dh : O7) : C7)) =
      ((evO t ht Ds : O7) : C7) := by ring
  rw [e4, hz, norm_zero, nDh] at e3
  exact (ne_of_lt (pow_pos hpos 2)) e3

/-- **The single-point test** (module docstring). -/
theorem t2_core (Rs Ds As Js Gs Rh Dh Ah Jh Gh Qh ch : PowerSeries O7) (c365 : O7)
    (h365 : (c365 : C7) = 36 / 5)
    (zR : ∀ n, 6 ≤ n → coeff n Rh = 0) (zD : ∀ n, 5 ≤ n → coeff n Dh = 0)
    (zA : ∀ n, 4 ≤ n → coeff n Ah = 0) (zJ : ∀ n, 5 ≤ n → coeff n Jh = 0)
    (zG : ∀ n, 6 ≤ n → coeff n Gh = 0) (zc : ∀ n, 3 ≤ n → coeff n ch = 0)
    (cR : ∀ n < 6, ‖((coeff n Rs : O7) : C7) - ((coeff n Rh : O7) : C7)‖ ≤ 7⁻¹ ^ 2)
    (cD : ∀ n < 5, ‖((coeff n Ds : O7) : C7) - ((coeff n Dh : O7) : C7)‖ ≤ 7⁻¹ ^ 2)
    (cA : ∀ n < 4, ‖((coeff n As : O7) : C7) - ((coeff n Ah : O7) : C7)‖ ≤ 7⁻¹ ^ 2)
    (cJ : ∀ n < 5, ‖((coeff n Js : O7) : C7) - ((coeff n Jh : O7) : C7)‖ ≤ 7⁻¹ ^ 2)
    (cG : ∀ n < 6, ‖((coeff n Gs : O7) : C7) - ((coeff n Gh : O7) : C7)‖ ≤ 7⁻¹ ^ 2)
    (sR : ∀ n < 3, ‖((coeff n Rh : O7) : C7)‖ ≤ 7⁻¹)
    (sD : ∀ n < 2, ‖((coeff n Dh : O7) : C7)‖ ≤ 7⁻¹)
    (sA : ∀ n < 1, ‖((coeff n Ah : O7) : C7)‖ ≤ 7⁻¹)
    (sJ : ∀ n < 2, ‖((coeff n Jh : O7) : C7)‖ ≤ 7⁻¹)
    (sQ : ∀ n < 3, ‖((coeff n Qh : O7) : C7)‖ ≤ 7⁻¹)
    (sE : ∀ n < 9, ‖((coeff n (C c365 * (Rh * Rh) + Dh * Rh * Ah + Dh * Dh * Jh - Qh * Gh - ch) :
      O7) : C7)‖ ≤ 7⁻¹ ^ min 3 ((11 - n) / 3))
    (hc : ∀ n < 3, coeff n ch = 0 ∨ ‖((coeff n ch : O7) : C7)‖ = 7⁻¹ ^ 2)
    (hc' : ∃ n < 3, coeff n ch ≠ 0)
    (hG : evO t ht Gs = 0)
    (hΨ : 36 / 5 * ((evO t ht Rs : O7) : C7) ^ 2 +
        ((evO t ht Ds : O7) : C7) * ((evO t ht Rs : O7) : C7) * ((evO t ht As : O7) : C7) +
        ((evO t ht Ds : O7) : C7) ^ 2 * ((evO t ht Js : O7) : C7) = 0) : False := by
  have σ0 : 0 ≤ ‖(t : C7)‖ := norm_nonneg _
  have σ1 : ‖(t : C7)‖ ≤ 1 := ht.le
  have hpos : 0 < ‖(t : C7)‖ := sig_pos hs3
  -- the hats approximate the values, and are small
  have eR := close_ev ht hs3 Rs Rh (N := 6) (K := 6) le_rfl le_rfl zR cR
  have eD := close_ev ht hs3 Ds Dh (N := 5) (K := 5) le_rfl (by norm_num) zD cD
  have eA := close_ev ht hs3 As Ah (N := 4) (K := 4) le_rfl (by norm_num) zA cA
  have eJ := close_ev ht hs3 Js Jh (N := 5) (K := 5) le_rfl (by norm_num) zJ cJ
  have eG := close_ev ht hs3 Gs Gh (N := 6) (K := 6) le_rfl le_rfl zG cG
  have nR := hat_le ht hs3 Rh (j := 3) le_rfl sR
  have nD := hat_le ht hs3 Dh (j := 2) (by norm_num) sD
  have nA := hat_le ht hs3 Ah (j := 1) (by norm_num) sA
  have nJ := hat_le ht hs3 Jh (j := 2) (by norm_num) sJ
  have nQ := hat_le ht hs3 Qh (j := 3) le_rfl sQ
  rw [pow_one] at nA
  -- the divided form at the hats is `O(σ⁹)`
  have hpc := psi_close σ0 σ1 eR nR eD nD eA nA eJ nJ
  rw [hΨ, zero_sub, norm_neg] at hpc
  obtain ⟨Fh, hFh⟩ : ∃ F : PowerSeries O7,
      F = C c365 * (Rh * Rh) + Dh * Rh * Ah + Dh * Dh * Jh := ⟨_, rfl⟩
  have vF : ((evO t ht Fh : O7) : C7) = 36 / 5 * ((evO t ht Rh : O7) : C7) ^ 2 +
      ((evO t ht Dh : O7) : C7) * ((evO t ht Rh : O7) : C7) * ((evO t ht Ah : O7) : C7) +
      ((evO t ht Dh : O7) : C7) ^ 2 * ((evO t ht Jh : O7) : C7) := by
    rw [hFh]
    simp only [map_add, map_mul, NahmDR.TCount.evO_C, AddMemClass.coe_add, MulMemClass.coe_mul,
      h365]
    ring
  have nF : ‖((evO t ht Fh : O7) : C7)‖ ≤ ‖(t : C7)‖ ^ 9 := by
    rw [vF]
    exact hpc
  -- `Ĝ(t)` is `O(σ⁶)` since `G(t) = 0`
  have nG : ‖((evO t ht Gh : O7) : C7)‖ ≤ ‖(t : C7)‖ ^ 6 := by
    rw [hG, ZeroMemClass.coe_zero, zero_sub, norm_neg] at eG
    exact eG
  -- the remainder is `O(σ⁹)`
  obtain ⟨Es, hEs⟩ : ∃ E : PowerSeries O7, E = Fh - Qh * Gh - ch := ⟨_, rfl⟩
  have nE : ‖((evO t ht Es : O7) : C7)‖ ≤ ‖(t : C7)‖ ^ 9 := by
    refine norm_ev_le Es ht (pow_nonneg σ0 _) fun n => ?_
    by_cases hn : n < 9
    · have h := sE n hn
      rw [← hFh, ← hEs] at h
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
    rcases hc n hn with h | h
    · rw [h, ZeroMemClass.coe_zero, zero_mul, norm_zero]
      exact pow_nonneg σ0 _
    · rw [norm_mul, norm_pow, h, sev_pow hs3, ← pow_add]
  have te : ∀ n < 3, coeff n ch ≠ 0 →
      ‖((coeff n ch : O7) : C7) * (t : C7) ^ n‖ = ‖(t : C7)‖ ^ (3 * 2 + n) := by
    intro n hn hne
    rcases hc n hn with h | h
    · exact absurd h hne
    · rw [norm_mul, norm_pow, h, sev_pow hs3, ← pow_add]
  have b1 := tb 1 (by norm_num)
  have b2 := tb 2 (by norm_num)
  rw [pow_one] at b1
  have z0 : ∀ n, coeff n ch = 0 → ‖((coeff n ch : O7) : C7) * (t : C7) ^ n‖ = 0 := by
    intro n h
    rw [h, ZeroMemClass.coe_zero, zero_mul, norm_zero]
  have big : ‖(t : C7)‖ ^ 9 < ‖((coeff 0 ch : O7) : C7) + ((coeff 1 ch : O7) : C7) * (t : C7) +
      ((coeff 2 ch : O7) : C7) * (t : C7) ^ 2‖ := by
    apply quad_big
    obtain ⟨k, hk, hk0⟩ := hc'
    by_cases h0 : coeff 0 ch = 0
    · by_cases h1 : coeff 1 ch = 0
      · have h2 : coeff 2 ch ≠ 0 := by
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
          · exact absurd h0 hk0
          · exact absurd h1 hk0
          · exact hk0
        have e2 := te 2 (by norm_num) h2
        have a0 := z0 0 h0
        have a1 := z0 1 h1
        rw [pow_zero, mul_one] at a0
        rw [pow_one] at a1
        right
        right
        refine ⟨?_, ?_, ?_⟩
        · rw [a0, e2]
          exact pow_pos hpos _
        · rw [a1, e2]
          exact pow_pos hpos _
        · rw [e2]
          exact sig_strict hs3 (by norm_num)
      · have e1 := te 1 (by norm_num) h1
        have a0 := z0 0 h0
        rw [pow_zero, mul_one] at a0
        rw [pow_one] at e1
        right
        left
        refine ⟨?_, ?_, ?_⟩
        · rw [a0, e1]
          exact pow_pos hpos _
        · rw [e1]
          exact lt_of_le_of_lt b2 (sig_strict hs3 (by norm_num))
        · rw [e1]
          exact sig_strict hs3 (by norm_num)
    · have e0 := te 0 (by norm_num) h0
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

end Sigma

/-! ## A solution in the residue disc gives a zero of `G` -/

/-- **The step `key` of `Disc14.disc_core`.** A solution `p` near `(x₀, y₀)`, with
`s = (p₁ − x₀)/x₀` and `ξ = −Xs`, gives `G(s) = 0` and `p₂ = y₀ C₁ (1 + ξ)^{e₁} (1 + s)^{e₂}`. -/
theorem t2key {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (hβ : ‖(β : C7)‖ = 1)
    {e0 e1 e2 e3 e4 f0 e5 : ℤ_[7]} (r0 : (β : ℤ_[7]) * e0 = ((-1 : ℤ) : ℤ_[7]))
    (r1 : (β : ℤ_[7]) * e1 = (m : ℤ_[7])) (r2 : (β : ℤ_[7]) * e2 = -(α : ℤ_[7]))
    (r3 : (m : ℤ_[7]) * e3 = (δ : ℤ_[7]) * e1)
    (r4 : (m : ℤ_[7]) * e4 = (β : ℤ_[7]) + (δ : ℤ_[7]) * e2)
    (r5 : (m : ℤ_[7]) * f0 = 1) (r6 : (m : ℤ_[7]) * e5 = (δ : ℤ_[7]) * e0)
    {x0 y0 X : C7} (hx00 : x0 ≠ 0) (hy00 : y0 ≠ 0) (h1x00 : 1 - x0 ≠ 0) (h1y00 : 1 - y0 ≠ 0)
    (ny0 : ‖y0‖ = 1) (hXx : X * (1 - x0) = x0)
    (YO : O7) (hYy : (YO : C7) * (1 - y0) = y0) (nY : ‖(YO : C7)‖ ≤ 1)
    {η1O η2O : O7} (h1 : ‖(η1O : C7)‖ < 1) (h2 : ‖(η2O : C7)‖ < 1)
    (E10 : x0 ^ α * y0 ^ β = (1 + (η1O : C7)) * (1 - x0) ^ m)
    (E20 : x0 ^ β * y0 ^ δ = (1 + (η2O : C7)) * (1 - y0) ^ m)
    (hκ : ‖-X‖ ≤ 1) (C1O C2O : O7) (hC1O : (C1O : C7) = cbr e0 h1)
    (hC2O : (C2O : C7) = cbr f0 h2 * cbr e5 h1)
    {p : C7 × C7} (E1 : (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β)
    (E2 : (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ) (cy : ‖p.2 - y0‖ < 1)
    (sO ξ : O7) (hs : ‖(sO : C7)‖ < 1) (hξ : ‖(ξ : C7)‖ < 1) (eξ : (ξ : C7) = -(X * (sO : C7)))
    (es : (sO : C7) = (p.1 - x0) / x0) :
    ((evO sO hs (Gc e1 e2 e3 e4 hκ YO C1O C2O) : O7) : C7) = 0 ∧
      p.2 = y0 * (cbr e0 h1 * (cbr e1 hξ * cbr e2 hs)) := by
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
  have e1y : 1 - p.2 = (1 - y0) * (1 + -((YO : C7) * t)) := by
    linear_combination hty + t * hYy
  have k1 : (1 + -(X * (sO : C7))) ^ m =
      (1 + (η1O : C7)) * ((1 + (sO : C7)) ^ α * (1 + t) ^ β) := by
    have h : (1 - x0) ^ m * (1 + -(X * (sO : C7))) ^ m =
        (1 - x0) ^ m * ((1 + (η1O : C7)) * ((1 + (sO : C7)) ^ α * (1 + t) ^ β)) := by
      calc (1 - x0) ^ m * (1 + -(X * (sO : C7))) ^ m = (1 - p.1) ^ m := by rw [e1x, mul_pow]
        _ = (x0 * (1 + (sO : C7))) ^ α * (y0 * (1 + t)) ^ β := by rw [E1, ← ex', ← ey']
        _ = x0 ^ α * (1 + (sO : C7)) ^ α * (y0 ^ β * (1 + t) ^ β) := by
          rw [mul_zpow, mul_zpow]
        _ = x0 ^ α * y0 ^ β * ((1 + (sO : C7)) ^ α * (1 + t) ^ β) :=
          mul_mul_mul_comm _ _ _ _
        _ = (1 + (η1O : C7)) * (1 - x0) ^ m * ((1 + (sO : C7)) ^ α * (1 + t) ^ β) := by
          rw [E10]
        _ = (1 - x0) ^ m * ((1 + (η1O : C7)) * ((1 + (sO : C7)) ^ α * (1 + t) ^ β)) := by
          ring
    exact mul_left_cancel₀ (pow_ne_zero m h1x00) h
  have k2 : (1 + -((YO : C7) * t)) ^ m =
      (1 + (η2O : C7)) * ((1 + t) ^ δ * (1 + (sO : C7)) ^ β) := by
    have h : (1 - y0) ^ m * (1 + -((YO : C7) * t)) ^ m =
        (1 - y0) ^ m * ((1 + (η2O : C7)) * ((1 + t) ^ δ * (1 + (sO : C7)) ^ β)) := by
      calc (1 - y0) ^ m * (1 + -((YO : C7) * t)) ^ m = (1 - p.2) ^ m := by rw [e1y, mul_pow]
        _ = (x0 * (1 + (sO : C7))) ^ β * (y0 * (1 + t)) ^ δ := by rw [E2, ← ex', ← ey']
        _ = x0 ^ β * (1 + (sO : C7)) ^ β * (y0 ^ δ * (1 + t) ^ δ) := by
          rw [mul_zpow, mul_zpow]
        _ = x0 ^ β * y0 ^ δ * ((1 + (sO : C7)) ^ β * (1 + t) ^ δ) :=
          mul_mul_mul_comm _ _ _ _
        _ = (1 + (η2O : C7)) * (1 - y0) ^ m * ((1 + (sO : C7)) ^ β * (1 + t) ^ δ) := by
          rw [E20]
        _ = (1 - y0) ^ m * ((1 + (η2O : C7)) * ((1 + t) ^ δ * (1 + (sO : C7)) ^ β)) := by
          ring
    exact mul_left_cancel₀ (pow_ne_zero m h1y00) h
  rw [← eξ] at k1
  obtain ⟨q1', q2'⟩ := disc_eq hm hβ r0 r1 r2 r3 r4 r5 r6 hξ hs h1 h2 nY nt k1 k2
  have eκ : (ξ : C7) = -X * (sO : C7) := by rw [eξ, neg_mul]
  have hv := coe_evO_Gc e1 e2 e3 e4 hκ YO C1O C2O hs hξ eκ
  rw [hC1O, hC2O, ← q1', ← q2'] at hv
  refine ⟨?_, ?_⟩
  · rw [hv]
    ring
  · rw [← q1']
    exact ey'

end NahmDR.Sem14
