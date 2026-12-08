import NahmDR.TPoleBalData
import NahmDR.TPoleBalU
import NahmDR.NewtonC

/-!
# The balanced case with a dominant inverse scalar (Section 11.24, (N))

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.24: "at
most `5` only in the balanced case `A = E`, where moreover `v₇(R) + s < A` gives at most `4`".

In the balanced case `s + 2 v(K) = A` (`A ≤ 0`, `A ≤ 2 v(J)`, `s ≥ 2`) the cubic coefficient of
the first-coefficient equation can cancel, so the count of `TPoleCount` (regime 3) does not apply.
If `v(R) + s < A` with `‖R‖ = 7^{-v(R)}`, the quartic monomial `24 R h U³ τ³ v⁴` is strictly
larger than every other contribution to the quartic coefficient and than every later coefficient:

* the cubic principal monomials contribute to degree `n ≥ 4` through the coefficients of `U²`,
  `U³` of positive degree, of norm `≤ ‖c‖` (`tp_term_le_c`), resp. `≤ ‖c‖²` from degree `5` on
  (`tp_term_le_c2`);
* the error monomials lie above the quintic level by the balanced certificate
  (`tp_balR_err_lt`, from `exponent_gt_bal`).

Hence no coefficient beyond degree `4` is the largest and Strassmann with a tail bound
(`StrassmannC.card_zeros_le_of_tail`) gives `tpole_card_le_four_balR`: at most four nonunit
places. No lower bound on `v(R)` is needed.
-/

set_option linter.unusedSectionVars false

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Chart1 NahmDR.Depth11

namespace NahmDR.Shift11

/-- The norm of a coefficient of `termSeries m` at or beyond its own degree. -/
theorem tp_norm_coeff_term (hp : ℤ_[7]) (c τ J K R : C7) (m : PMono) {n : ℕ} (hn : m.i ≤ n) :
    ‖(PowerSeries.coeff n) (termSeries hp c τ J K R m)‖ =
      ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i *
        ‖(PowerSeries.coeff (n - m.i)) (USerC hp c ^ m.u)‖ := by
  rw [coeff_termSeries, if_pos hn, norm_mul, norm_mul, norm_pow]

/-- **Strassmann with a tail bound, for `fSer24`.** If every coefficient beyond degree `d` is
strictly smaller than some coefficient of degree at most `d`, at most `d` nonunit places lie on
the closed disc of radius `‖c‖`. -/
theorem tp_count_of_tail (hp : ℤ_[7]) (hhp0 : hp ≠ 0) (c τ J K R : C7) (hc6 : 7 * ‖c‖ ^ 6 < 1)
    (hc0 : c ≠ 0) {N M : ℕ} (hN : Nat.Coprime 7 N) (hNM : (N : ℤ_[7]) * hp = M) (d : ℕ)
    (ht : ∀ n, d < n → ∃ j, j ≤ d ∧ ‖(PowerSeries.coeff n) (fSer24 hp c τ J K R)‖ <
      ‖(PowerSeries.coeff j) (fSer24 hp c τ J K R)‖)
    (S : Finset C7)
    (hS : ∀ v ∈ S, v ≠ 0 ∧ ‖v‖ ≤ ‖c‖ ∧ ∃ Xv : C7, ‖1 + Xv‖ < 1 ∧ (-Xv) ^ N = (1 - v) ^ M ∧
      hessDet 1 (-ιC hp) τ Xv ((1 - v) / v) ≠ 0 ∧
      lam 1 (-ιC hp) τ (J - ιC hp * K) (-(ιC hp * J) + τ * K) Xv ((1 - v) / v) 1 =
        Rscalar (ιC hp) τ J K R) :
    S.card ≤ d := by
  classical
  obtain ⟨θ, hθ0, hθ1, hcθ, hθc⟩ := tp_exists_theta hc6
  have hnull := null_coeff_fSer24 hp hc6 τ J K R hθ0 hθ1 hcθ hθc
  have hinj : Function.Injective fun v : C7 => v / c := fun v w hvw => (div_left_inj' hc0).mp hvw
  rw [← Finset.card_image_of_injective S hinj]
  refine StrassmannC.card_zeros_le_of_tail hnull d ht _ ?_
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  show ‖v / c‖ ≤ 1 ∧
    StrassmannC.ev (fun n => (PowerSeries.coeff n) (fSer24 hp c τ J K R)) (v / c) = 0
  obtain ⟨hv0, hvc, Xv, hX1, hXN, hdet, hlam⟩ := hS v hv
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  refine ⟨?_, tp_zero hp c τ J K R hc6 hc0 hhp0 hN hNM hv0 hvc hX1 hXN hdet hlam⟩
  rw [norm_div, div_le_one hcpos]
  exact hvc

/-- The balanced case: `s ≥ 2`, `A ≤ 0`, `A ≤ 2 e_J` and `s + 2 e_K = A`. -/
structure TPoleBal (s eJ eK A : ℝ) : Prop where
  hs2 : 2 ≤ s
  hA0 : A ≤ 0
  hAJ : A ≤ 2 * eJ
  hE : s + 2 * eK = A

section Bal

variable {hp : ℤ_[7]} {c τ J K R : C7} {s T eJ eK eR A : ℝ}
  (H : TPoleHyp hp c τ J K R s T eJ eK eR)

include H

/-! ## Graded bounds for one monomial -/

/-- Beyond its own degree a monomial contributes at most its weight times `‖c‖`. -/
theorem tp_term_le_c {M : ℝ} (m : PMono) (hW : ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i ≤ M) {n : ℕ}
    (hn : m.i < n) : ‖(PowerSeries.coeff n) (termSeries hp c τ J K R m)‖ ≤ M * ‖c‖ := by
  rw [tp_norm_coeff_term hp c τ J K R m hn.le]
  exact mul_le_mul hW (norm_coeff_USerC_pow_le_c hp H.hc6 H.hc m.u (by omega)) (norm_nonneg _)
    ((mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)).trans hW)

/-- Two degrees beyond its own, a monomial contributes at most its weight times `‖c‖²`. -/
theorem tp_term_le_c2 {M : ℝ} (m : PMono) (hW : ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i ≤ M) {n : ℕ}
    (hn : m.i + 2 ≤ n) :
    ‖(PowerSeries.coeff n) (termSeries hp c τ J K R m)‖ ≤ M * ‖c‖ ^ 2 := by
  have hle : m.i ≤ n := by omega
  rw [tp_norm_coeff_term hp c τ J K R m hle]
  exact mul_le_mul hW (norm_coeff_USerC_pow_le_c2 hp H.hc6 H.hc m.u (by omega)) (norm_nonneg _)
    ((mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)).trans hW)

/-- Three degrees beyond its own, a monomial contributes strictly less than a positive bound of
its weight times `‖c‖²`. -/
theorem tp_term_lt_c2 {M : ℝ} (hM : 0 < M) (m : PMono)
    (hW : ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i ≤ M) {n : ℕ} (hn : m.i + 3 ≤ n) :
    ‖(PowerSeries.coeff n) (termSeries hp c τ J K R m)‖ < M * ‖c‖ ^ 2 := by
  have hle : m.i ≤ n := by omega
  rw [tp_norm_coeff_term hp c τ J K R m hle]
  calc ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i *
        ‖(PowerSeries.coeff (n - m.i)) (USerC hp c ^ m.u)‖
      ≤ M * ‖(PowerSeries.coeff (n - m.i)) (USerC hp c ^ m.u)‖ :=
        mul_le_mul_of_nonneg_right hW (norm_nonneg _)
    _ < M * ‖c‖ ^ 2 :=
        mul_lt_mul_of_pos_left (norm_coeff_USerC_pow_lt_c2 hp H.hc6 H.hc m.u (by omega)) hM

/-- The weight of the quartic `R`-monomial, when `‖R‖ = 7^{-e_R}`. -/
theorem tp_w5_eq (hR : ‖R‖ = (7 : ℝ) ^ (-eR)) :
    ‖kappa hp τ J K R tpm5‖ * ‖c‖ ^ 4 = (7 : ℝ) ^ (-(eR + s + 4 * (7 / 24) - 3 * T)) := by
  rw [tp_kappa_pm5, norm_mul, norm_mul, norm_mul, norm_pow, C7.norm_24, H.hh, H.hτ, hR, H.hc,
    one_mul, rpow7_npow, rpow7_npow, rpow7_mul, rpow7_mul, rpow7_mul]
  congr 1
  push_cast
  ring

/-! ## Levels on the disc -/

theorem tp_lvl3_c (A : ℝ) :
    (7 : ℝ) ^ (-(A + 3 * (7 / 24) - 3 * T)) * ‖c‖ = (7 : ℝ) ^ (-(A + 4 * (7 / 24) - 3 * T)) := by
  rw [H.hc, rpow7_mul]
  congr 1
  ring

theorem tp_lvl3_c2 (A : ℝ) :
    (7 : ℝ) ^ (-(A + 3 * (7 / 24) - 3 * T)) * ‖c‖ ^ 2 =
      (7 : ℝ) ^ (-(A + 5 * (7 / 24) - 3 * T)) := by
  rw [H.hc, rpow7_npow, rpow7_mul]
  congr 1
  push_cast
  ring

theorem tp_lvl4_c (A : ℝ) :
    (7 : ℝ) ^ (-(A + 4 * (7 / 24) - 3 * T)) * ‖c‖ = (7 : ℝ) ^ (-(A + 5 * (7 / 24) - 3 * T)) := by
  rw [H.hc, rpow7_mul]
  congr 1
  ring

theorem tp_lvl4_c2 (A : ℝ) :
    (7 : ℝ) ^ (-(A + 4 * (7 / 24) - 3 * T)) * ‖c‖ ^ 2 =
      (7 : ℝ) ^ (-(A + 6 * (7 / 24) - 3 * T)) := by
  rw [H.hc, rpow7_npow, rpow7_mul]
  congr 1
  push_cast
  ring

variable (B : TPoleBal s eJ eK A)

include B

/-! ## The principal weights in the balanced case -/

theorem tp_balw1 :
    ‖kappa hp τ J K R tpm1‖ * ‖c‖ ^ 3 ≤ (7 : ℝ) ^ (-(A + 3 * (7 / 24) - 3 * T)) := by
  have h := B.hAJ
  exact le_rpow7_of_le (tp_w1 H) (by linarith)

theorem tp_balw2 :
    ‖kappa hp τ J K R tpm2‖ * ‖c‖ ^ 3 ≤ (7 : ℝ) ^ (-(A + 3 * (7 / 24) - 3 * T)) := by
  have h := B.hA0
  exact le_rpow7_of_le (tp_w2 H) (by linarith)

theorem tp_balw3 :
    ‖kappa hp τ J K R tpm3‖ * ‖c‖ ^ 3 ≤ (7 : ℝ) ^ (-(A + 3 * (7 / 24) - 3 * T)) := by
  have h := B.hE
  exact le_rpow7_of_le (tp_w3 H) (by linarith)

theorem tp_balw4 :
    ‖kappa hp τ J K R tpm4‖ * ‖c‖ ^ 4 ≤ (7 : ℝ) ^ (-(A + 4 * (7 / 24) - 3 * T)) := by
  have h := B.hE
  exact le_rpow7_of_le (tp_w4 H) (by linarith)

/-! ## The error monomials -/

/-- When `e_R + s ≥ A`, the error part of every coefficient is below the quintic level. -/
theorem tp_bal0_err_lt (hRA : A ≤ eR + s) (n : ℕ) :
    ‖(Ecert.map fun m => (PowerSeries.coeff n) (termSeries hp c τ J K R m)).sum‖ <
      (7 : ℝ) ^ (-(A + 5 * (7 / 24) - 3 * T)) := by
  refine norm_list_sum_lt' (rpow7_pos _) fun m hm => ?_
  have hok : m.ok = true := List.all_eq_true.mp Ecert_ok m hm
  have hB : m.okB = true := List.all_eq_true.mp Ecert_okB m hm
  have h1 := exponent_gt_bal m hok hB (cR := eR) B.hs2 H.hT B.hA0 B.hAJ B.hE
  have hq : (0 : ℝ) ≤ (m.q : ℝ) * (eR + s - A) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact (norm_coeff_termSeries_le hp c τ J K R H.hc6 m n).trans_lt
    (lt_rpow7_of_lt (tp_weight_le H m) (by linarith))

/-- When `e_R + s < A`, the error part of every coefficient is below the quartic `R`-level. -/
theorem tp_balR_err_lt (hRA : eR + s < A) (n : ℕ) :
    ‖(Ecert.map fun m => (PowerSeries.coeff n) (termSeries hp c τ J K R m)).sum‖ <
      (7 : ℝ) ^ (-(eR + s + 4 * (7 / 24) - 3 * T)) := by
  refine norm_list_sum_lt' (rpow7_pos _) fun m hm => ?_
  have hok : m.ok = true := List.all_eq_true.mp Ecert_ok m hm
  have hB : m.okB = true := List.all_eq_true.mp Ecert_okB m hm
  have h1 := exponent_gt_bal m hok hB (cR := eR) B.hs2 H.hT B.hA0 B.hAJ B.hE
  have hq1 : (m.q : ℝ) ≤ 1 := by exact_mod_cast m.q_le_one hok
  have g : (0 : ℝ) ≤ (1 - (m.q : ℝ)) * (A - eR - s) := mul_nonneg (by linarith) (by linarith)
  exact (norm_coeff_termSeries_le hp c τ J K R H.hc6 m n).trans_lt
    (lt_rpow7_of_lt (tp_weight_le H m) (by linarith))

/-! ## The inverse scalar dominates: `e_R + s < A` -/

/-- The principal part of the quartic coefficient has the norm of the `R`-monomial. -/
theorem tp_balR_prin_four (hRA : eR + s < A) (hR : ‖R‖ = (7 : ℝ) ^ (-eR)) :
    ‖(FprinMonos.map fun m => (PowerSeries.coeff 4) (termSeries hp c τ J K R m)).sum‖ =
      (7 : ℝ) ^ (-(eR + s + 4 * (7 / 24) - 3 * T)) := by
  have hlt : (7 : ℝ) ^ (-(A + 4 * (7 / 24) - 3 * T)) <
      (7 : ℝ) ^ (-(eR + s + 4 * (7 / 24) - 3 * T)) := rpow7_lt_rpow7.mpr (by linarith)
  have hc4 : ∀ m : PMono, ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i ≤
      (7 : ℝ) ^ (-(A + 3 * (7 / 24) - 3 * T)) → m.i < 4 →
      ‖(PowerSeries.coeff 4) (termSeries hp c τ J K R m)‖ <
        (7 : ℝ) ^ (-(eR + s + 4 * (7 / 24) - 3 * T)) := fun m hW hn => by
    have h := tp_term_le_c H m hW hn
    rw [tp_lvl3_c H A] at h
    exact h.trans_lt hlt
  have e5 : (PowerSeries.coeff 4) (termSeries hp c τ J K R tpm5) = kappa hp τ J K R tpm5 * c ^ 4 :=
    tp_coeff_term_self hp c τ J K R tpm5
  have t5 : ‖(PowerSeries.coeff 4) (termSeries hp c τ J K R tpm5) + 0‖ =
      (7 : ℝ) ^ (-(eR + s + 4 * (7 / 24) - 3 * T)) := by
    rw [add_zero, e5, norm_mul, norm_pow]
    exact tp_w5_eq H hR
  rw [tp_prin_sum hp c τ J K R 4]
  exact tp_add_eq (hc4 tpm1 (tp_balw1 H B) (by decide)) (tp_add_eq
    (hc4 tpm2 (tp_balw2 H B) (by decide)) (tp_add_eq (hc4 tpm3 (tp_balw3 H B) (by decide))
      (tp_add_eq (tp_term_lt H tpm4 ((tp_balw4 H B).trans_lt hlt) 4) t5)))

/-- **`e_R + s < A`.** The quartic coefficient of `fSer24` has the norm of the `R`-monomial and
every later coefficient is strictly smaller. -/
theorem tp_balR_coeffs (hRA : eR + s < A) (hR : ‖R‖ = (7 : ℝ) ^ (-eR)) :
    ‖(PowerSeries.coeff 4) (fSer24 hp c τ J K R)‖ =
        (7 : ℝ) ^ (-(eR + s + 4 * (7 / 24) - 3 * T)) ∧
      ∀ n, 4 < n → ‖(PowerSeries.coeff n) (fSer24 hp c τ J K R)‖ <
        (7 : ℝ) ^ (-(eR + s + 4 * (7 / 24) - 3 * T)) := by
  have hM : (0 : ℝ) < (7 : ℝ) ^ (-(eR + s + 4 * (7 / 24) - 3 * T)) := rpow7_pos _
  refine ⟨?_, fun n hn => ?_⟩
  · rw [tp_coeff_fSer24]
    exact tp_eq_add (tp_balR_prin_four H B hRA hR) (tp_balR_err_lt H B hRA 4)
  · rw [tp_coeff_fSer24]
    refine ultra_add_lt ?_ (tp_balR_err_lt H B hRA n)
    have h5lt : (7 : ℝ) ^ (-(A + 5 * (7 / 24) - 3 * T)) <
        (7 : ℝ) ^ (-(eR + s + 4 * (7 / 24) - 3 * T)) := rpow7_lt_rpow7.mpr (by linarith)
    have hc5 : ∀ m : PMono, ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i ≤
        (7 : ℝ) ^ (-(A + 3 * (7 / 24) - 3 * T)) → m.i + 2 ≤ n →
        ‖(PowerSeries.coeff n) (termSeries hp c τ J K R m)‖ <
          (7 : ℝ) ^ (-(eR + s + 4 * (7 / 24) - 3 * T)) := fun m hW hmn => by
      have h := tp_term_le_c2 H m hW hmn
      rw [tp_lvl3_c2 H A] at h
      exact h.trans_lt h5lt
    have h4 : ‖(PowerSeries.coeff n) (termSeries hp c τ J K R tpm4)‖ <
        (7 : ℝ) ^ (-(eR + s + 4 * (7 / 24) - 3 * T)) := by
      have h := tp_term_le_c H tpm4 (tp_balw4 H B) (n := n) hn
      rw [tp_lvl4_c H A] at h
      exact h.trans_lt h5lt
    have hn5 : 3 + 2 ≤ n := by omega
    rw [tp_prin_sum hp c τ J K R n]
    exact ultra_add_lt (hc5 tpm1 (tp_balw1 H B) hn5) (ultra_add_lt (hc5 tpm2 (tp_balw2 H B) hn5)
      (ultra_add_lt (hc5 tpm3 (tp_balw3 H B) hn5) (ultra_add_lt h4 (ultra_add_lt
        (tp_term_lt_of_gt H hM tpm5 (tp_w5_eq H hR).le hn) (by rw [norm_zero]; exact hM)))))

end Bal

/-- **The nonunit count, balanced case with a dominant inverse scalar** (Section 11.24, (N)):
if `s + 2 v(K) = A`, `A ≤ 0`, `A ≤ 2 v(J)`, `s ≥ 2` and `v(R) + s < A` with `‖R‖ = 7^{-v(R)}`,
at most four nonunit places lie on the disc `v(1 - y) ≥ 7/24`. -/
theorem tpole_card_le_four_balR (hp : ℤ_[7]) (hhp0 : hp ≠ 0) (τ J K R : C7)
    {s T eJ eK eR A : ℝ} (hs2 : 2 ≤ s) (hT : 1 ≤ T) (hh : ‖hp‖ = (7 : ℝ) ^ (-s))
    (hτ : ‖τ‖ = (7 : ℝ) ^ (-(-T))) (hJ : ‖J‖ ≤ (7 : ℝ) ^ (-eJ)) (hK : ‖K‖ ≤ (7 : ℝ) ^ (-eK))
    (hR : ‖R‖ = (7 : ℝ) ^ (-eR)) (hA0 : A ≤ 0) (hAJ : A ≤ 2 * eJ) (hE : s + 2 * eK = A)
    (hRA : eR + s < A)
    {N M : ℕ} (hN : Nat.Coprime 7 N) (hNM : (N : ℤ_[7]) * hp = M) (S : Finset C7)
    (hS : ∀ v ∈ S, v ≠ 0 ∧ ‖v‖ ≤ (7 : ℝ) ^ (-(7 / 24 : ℝ)) ∧
      ∃ Xv : C7, ‖1 + Xv‖ < 1 ∧ (-Xv) ^ N = (1 - v) ^ M ∧
      hessDet 1 (-ιC hp) τ Xv ((1 - v) / v) ≠ 0 ∧
      lam 1 (-ιC hp) τ (J - ιC hp * K) (-(ιC hp * J) + τ * K) Xv ((1 - v) / v) 1 =
        Rscalar (ιC hp) τ J K R) :
    S.card ≤ 4 := by
  obtain ⟨c, hc⟩ := exists_norm_rho
  have H : TPoleHyp hp c τ J K R s T eJ eK eR :=
    ⟨hc, by rw [norm_ιC]; exact hh, hτ, hJ, hK, hR.le, by linarith, hT⟩
  have B : TPoleBal s eJ eK A := ⟨hs2, hA0, hAJ, hE⟩
  obtain ⟨h4, hlt⟩ := tp_balR_coeffs H B hRA hR
  refine tp_count_of_tail hp hhp0 c τ J K R H.hc6 H.c_ne hN hNM 4
    (fun n hn => ⟨4, le_rfl, by rw [h4]; exact hlt n hn⟩) S fun v hv => ?_
  obtain ⟨hv0, hvc, hrest⟩ := hS v hv
  exact ⟨hv0, by rw [hc]; exact hvc, hrest⟩

end NahmDR.Shift11
