import NahmDR.TPoleSer5

/-!
# The Strassmann count at the nonunit places of the τ-pole chart (Section 11.24, estimate (N))

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.24, the
nonunit input (N), and the Gauss estimates following equation (11.4).

On the disc `v(1 - y) ≥ ρ = 7/24` the first coefficient equation is `24·Fpole(v, U(v), …) = 0`, and
`fSer24` (`TPoleSer5.lean`) is its power series in `t = v / c`, `‖c‖ = 7^{-7/24}`. Its coefficients
are sums over the monomial list `allMonos`; each monomial `κ · (c t)ⁱ · U(c t)ᵘ` contributes norm at
most its Gauss weight `‖κ‖·‖c‖ⁱ` in every degree, strictly less beyond degree `i`, and the 269 error
monomials have weight strictly below the principal ones (`TPoleGauss.exponent_gt`). Hence:

* `tpole_card_le_three`: if the constant of the braces dominates — `‖12J² - 1 - 12hK²‖ = 7^{-μ}`
  with `μ ≤ 0, 2v(J), s + 2v(K)` and `μ < v(R) + s + ρ` — the Weierstrass degree is `3`;
* `tpole_card_le_four`: if the linear term dominates or ties — `v(R) + s + ρ ≤ 0, 2v(J),
  s + 2v(K)` with `‖R‖ = 7^{-v(R)}` — the Weierstrass degree is `4`;
* `tpole_card_le_three_int`: for integral `J, K, R` with `12J² - 1` a unit, at most `3`.

The count is Strassmann's theorem (`StrassmannC.card_zeros_le`) on the closed disc of radius
`7^{-7/24}`; a point on the boundary circle is evaluated by rescaling to a slightly larger radius
(`ev_fSer24_closed`), where `TPoleSer5.ev_fSer24` applies.
-/

set_option linter.unusedSectionVars false

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Chart1 NahmDR.Depth11

namespace NahmDR.Shift11

/-! ## Small tools -/

theorem tp_add_le {x y : C7} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) : ‖x + y‖ ≤ M :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

/-- A strictly smaller summand does not change the norm (dominant term on the right). -/
theorem tp_add_eq {x y : C7} {M : ℝ} (hx : ‖x‖ < M) (hy : ‖y‖ = M) : ‖x + y‖ = M := by
  have hne : ‖x‖ ≠ ‖y‖ := by rw [hy]; exact hx.ne
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, hy, max_eq_right hx.le]

/-- A strictly smaller summand does not change the norm (dominant term on the left). -/
theorem tp_eq_add {x y : C7} {M : ℝ} (hx : ‖x‖ = M) (hy : ‖y‖ < M) : ‖x + y‖ = M := by
  have hne : ‖x‖ ≠ ‖y‖ := by rw [hx]; exact hy.ne'
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, hx, max_eq_left hy.le]

theorem le_rpow7_of_le {W x y : ℝ} (h : W ≤ (7 : ℝ) ^ (-x)) (hxy : y ≤ x) :
    W ≤ (7 : ℝ) ^ (-y) :=
  h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

theorem lt_rpow7_of_lt {W x y : ℝ} (h : W ≤ (7 : ℝ) ^ (-x)) (hxy : y < x) :
    W < (7 : ℝ) ^ (-y) :=
  h.trans_lt (rpow7_lt_rpow7.mpr hxy)

/-- `ℂ₇` has an element of norm `7^{-7/24}`: a `24`-th root of `7⁷`. -/
theorem exists_norm_rho : ∃ c : C7, ‖c‖ = (7 : ℝ) ^ (-(7 / 24 : ℝ)) := by
  obtain ⟨z, hz⟩ :=
    IsAlgClosed.exists_pow_nat_eq ((7 : PadicAlgCl 7) ^ (7 : ℕ)) (by norm_num : 0 < 24)
  have hcq : ‖ιA z‖ ^ 24 = ((7 : ℝ)⁻¹) ^ 7 := by
    rw [← norm_pow, ← map_pow, hz, map_pow, map_ofNat, norm_pow, C7.norm_seven]
  have hpow : ((7 : ℝ) ^ (-(7 / 24 : ℝ))) ^ 24 = ((7 : ℝ)⁻¹) ^ 7 := by
    rw [← Real.rpow_neg_one, rpow7_npow, rpow7_npow]
    norm_num
  exact ⟨ιA z, (pow_left_inj₀ (norm_nonneg _) (rpow7_pos _).le (by norm_num : (24 : ℕ) ≠ 0)).mp
    (hcq.trans hpow.symm)⟩

/-- The radius `7^{-7/24}` lies inside the disc `7‖c‖⁶ < 1` of the branch series. -/
theorem seven_mul_rho_lt {c : C7} (hc : ‖c‖ = (7 : ℝ) ^ (-(7 / 24 : ℝ))) : 7 * ‖c‖ ^ 6 < 1 := by
  have h1 : ‖c‖ ^ 6 < (7 : ℝ) ^ (-(1 : ℝ)) := by
    rw [hc, rpow7_npow]
    exact rpow7_lt_rpow7.mpr (by norm_num)
  rw [Real.rpow_neg_one] at h1
  have h2 := mul_lt_mul_of_pos_left h1 (by norm_num : (0 : ℝ) < 7)
  rwa [mul_inv_cancel₀ (by norm_num : (7 : ℝ) ≠ 0)] at h2

/-- The geometric decay rate `θ = 7^{1/6}‖c‖ < 1` of the series on a disc `7‖c‖⁶ < 1`. -/
theorem tp_exists_theta {c : C7} (hc6 : 7 * ‖c‖ ^ 6 < 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ‖c‖ ≤ θ ∧ 7 * ‖c‖ ^ 6 ≤ θ ^ 6 := by
  obtain ⟨θ, hθ0, hθ6⟩ := exists_sixth_root (7 * ‖c‖ ^ 6) (by positivity)
  refine ⟨θ, hθ0, ?_, ?_, hθ6.ge⟩
  · refine (pow_lt_pow_iff_left₀ hθ0 zero_le_one (by norm_num : (6 : ℕ) ≠ 0)).mp ?_
    rw [hθ6, one_pow]
    exact hc6
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) hθ0 (by norm_num : (6 : ℕ) ≠ 0)).mp ?_
    rw [hθ6]
    nlinarith [pow_nonneg (norm_nonneg c) 6]

/-! ## Rescaling the radius -/

theorem tp_USerC_rescale (hp : ℤ_[7]) (c : C7) : USerC hp c = rescale c (USerC hp 1) := by
  ext n
  rw [coeff_rescale, coeff_USerC, coeff_USerC, one_pow, mul_one, mul_comm]

theorem tp_rescale_C (c κ : C7) : rescale c (C κ) = C κ := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

/-- `termSeries` at radius `c` is the rescaling of `termSeries` at radius `1`. -/
theorem tp_termSeries_rescale (hp : ℤ_[7]) (c τ J K R : C7) (m : PMono) :
    termSeries hp c τ J K R m = rescale c (termSeries hp 1 τ J K R m) := by
  rw [termSeries, termSeries, map_mul, map_mul, map_pow, map_pow, map_mul, tp_rescale_C,
    tp_rescale_C, rescale_X, ← tp_USerC_rescale hp c, map_one, one_mul]

theorem tp_monoList_rescale (hp : ℤ_[7]) (c τ J K R : C7) (L : List PMono) :
    (L.map (termSeries hp c τ J K R)).sum =
      rescale c ((L.map (termSeries hp 1 τ J K R)).sum) := by
  induction L with
  | nil => simp
  | cons m L ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add, ih,
      tp_termSeries_rescale hp c τ J K R m]

/-- The coefficients of `fSer24` at radius `c` are `cⁿ` times those at radius `1`. -/
theorem tp_coeff_fSer24_scale (hp : ℤ_[7]) (c τ J K R : C7) (n : ℕ) :
    (PowerSeries.coeff n) (fSer24 hp c τ J K R) =
      c ^ n * (PowerSeries.coeff n) (fSer24 hp 1 τ J K R) := by
  have e : fSer24 hp c τ J K R = rescale c (fSer24 hp 1 τ J K R) :=
    tp_monoList_rescale hp c τ J K R allMonos
  rw [e, coeff_rescale]

/-- The value of the series does not depend on the radius used to write it. -/
theorem tp_ev_fSer24_scale (hp : ℤ_[7]) (c τ J K R : C7) {c' : C7} (hc' : c' ≠ 0) (t : C7) :
    StrassmannC.ev (fun n => (PowerSeries.coeff n) (fSer24 hp c τ J K R)) t =
      StrassmannC.ev (fun n => (PowerSeries.coeff n) (fSer24 hp c' τ J K R)) (c * t / c') := by
  rw [StrassmannC.ev, StrassmannC.ev]
  refine tsum_congr fun n => ?_
  show (PowerSeries.coeff n) (fSer24 hp c τ J K R) * t ^ n =
    (PowerSeries.coeff n) (fSer24 hp c' τ J K R) * (c * t / c') ^ n
  have hn : c' ^ n ≠ 0 := pow_ne_zero n hc'
  rw [tp_coeff_fSer24_scale hp c τ J K R n, tp_coeff_fSer24_scale hp c' τ J K R n, div_pow,
    mul_pow]
  calc c ^ n * (PowerSeries.coeff n) (fSer24 hp 1 τ J K R) * t ^ n
      = c' ^ n / c' ^ n * (c ^ n * (PowerSeries.coeff n) (fSer24 hp 1 τ J K R) * t ^ n) := by
        rw [div_self hn, one_mul]
    _ = c' ^ n * (PowerSeries.coeff n) (fSer24 hp 1 τ J K R) * (c ^ n * t ^ n / c' ^ n) := by
        ring

/-- **The series on the closed disc.** At every `v` with `‖v‖ ≤ ‖c‖` (boundary included), the
series `fSer24` at `t = v / c` sums to `24·Fpole(v, U(v), …)`. -/
theorem ev_fSer24_closed (hp : ℤ_[7]) (c τ J K R : C7) (hc6 : 7 * ‖c‖ ^ 6 < 1) (hc0 : c ≠ 0)
    {v : C7} (hv : ‖v‖ ≤ ‖c‖) :
    StrassmannC.ev (fun n => (PowerSeries.coeff n) (fSer24 hp c τ J K R)) (v / c) =
      24 * Fpole v (StrassmannC.ev (fun n => ιQ (uCoeff hp n)) v) (ιC hp) τ J K R := by
  obtain ⟨b, hb0, hb6⟩ := exists_sixth_root (1 / 7 : ℝ) (by norm_num)
  have hcb : ‖c‖ < b := by
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hb0 (by norm_num : (6 : ℕ) ≠ 0)).mp ?_
    rw [hb6]
    linarith
  obtain ⟨c', hc1, hc2⟩ := exists_norm_btwn (a := ‖c‖) (norm_pos_iff.mpr hc0) hcb
  have hc'6 : 7 * ‖c'‖ ^ 6 < 1 := by
    have h6 : ‖c'‖ ^ 6 < b ^ 6 := by gcongr
    rw [hb6] at h6
    linarith
  have hc'pos : 0 < ‖c'‖ := (norm_nonneg c).trans_lt hc1
  have hc'0 : c' ≠ 0 := norm_pos_iff.mp hc'pos
  obtain ⟨θ, hθ0, hθ1, hcθ, hθc⟩ := tp_exists_theta hc'6
  have htn : ‖v / c'‖ < 1 := by
    rw [norm_div, div_lt_one hc'pos]
    exact hv.trans_lt hc1
  obtain ⟨tO, htO⟩ : ∃ tO : O7, (tO : C7) = v / c' := ⟨⟨v / c', mem_O7.mpr htn.le⟩, rfl⟩
  have ht : ‖(tO : C7)‖ < 1 := by rw [htO]; exact htn
  have hct : c' * (tO : C7) = v := by
    rw [htO]
    field_simp
  have e0 : c * (v / c) = v := by field_simp
  have e1 : c * (v / c) / c' = (tO : C7) := by rw [e0, htO]
  rw [tp_ev_fSer24_scale hp c τ J K R hc'0 (v / c), e1,
    ev_fSer24 hp hc'6 τ J K R hθ0 hθ1 hcθ hθc ht, hct]

/-- **A nonunit place is a zero of the series.** If `v ≠ 0`, `‖v‖ ≤ ‖c‖`, and `X_v` is on the
principal branch of the first Nahm equation with `λ₁ = Rscalar`, then `fSer24` vanishes at
`t = v / c`. -/
theorem tp_zero (hp : ℤ_[7]) (c τ J K R : C7) (hc6 : 7 * ‖c‖ ^ 6 < 1) (hc0 : c ≠ 0)
    (hhp0 : hp ≠ 0) {N M : ℕ} (hN : Nat.Coprime 7 N) (hNM : (N : ℤ_[7]) * hp = M) {v : C7}
    (hv0 : v ≠ 0) (hv : ‖v‖ ≤ ‖c‖) {Xv : C7} (hX1 : ‖1 + Xv‖ < 1)
    (hXN : (-Xv) ^ N = (1 - v) ^ M)
    (hdet : hessDet 1 (-ιC hp) τ Xv ((1 - v) / v) ≠ 0)
    (hlam : lam 1 (-ιC hp) τ (J - ιC hp * K) (-(ιC hp * J) + τ * K) Xv ((1 - v) / v) 1 =
      Rscalar (ιC hp) τ J K R) :
    StrassmannC.ev (fun n => (PowerSeries.coeff n) (fSer24 hp c τ J K R)) (v / c) = 0 := by
  have hvn : ‖-v‖ < 1 := by
    rw [norm_neg]
    exact hv.trans_lt (norm_lt_one_of_seven hc6)
  obtain ⟨ξ, hξv⟩ : ∃ ξ : O7, (ξ : C7) = -v := ⟨⟨-v, mem_O7.mpr hvn.le⟩, rfl⟩
  have hξ : ‖(ξ : C7)‖ < 1 := by rw [hξv]; exact hvn
  have hbr := eq_br hp hξ hN hNM (u := -Xv)
    (by rw [show -Xv - 1 = -(1 + Xv) by ring, norm_neg]; exact hX1)
    (by rw [hXN, hξv, sub_eq_add_neg])
  have e1 := one_sub_br hp hξ
  rw [← hbr, hξv, neg_neg] at e1
  have hXv : Xv = ιC hp * v * StrassmannC.ev (fun n => ιQ (uCoeff hp n)) v - 1 := by
    have e2 : ιC hp = ιQ (hp : ℚ_[7]) := rfl
    rw [e2]
    linear_combination e1
  have hhC : ιC hp ≠ 0 := by
    intro h0
    apply hhp0
    rw [← norm_eq_zero, ← norm_ιC, h0, norm_zero]
  rw [hXv] at hdet hlam
  have hF := first_eq_pole v _ (ιC hp) τ J K R hv0 hhC hdet hlam
  rw [ev_fSer24_closed hp c τ J K R hc6 hc0 hv, hF, mul_zero]

/-! ## The coefficients of `fSer24` as monomial sums -/

theorem tp_coeff_monoList (hp : ℤ_[7]) (c τ J K R : C7) (L : List PMono) (n : ℕ) :
    (PowerSeries.coeff n) ((L.map (termSeries hp c τ J K R)).sum) =
      (L.map fun m => (PowerSeries.coeff n) (termSeries hp c τ J K R m)).sum := by
  induction L with
  | nil => simp
  | cons m L ih =>
    rw [List.map_cons, List.sum_cons, map_add, ih, List.map_cons, List.sum_cons]

/-- The degree-`n` coefficient of `fSer24`: principal monomials plus error monomials. -/
theorem tp_coeff_fSer24 (hp : ℤ_[7]) (c τ J K R : C7) (n : ℕ) :
    (PowerSeries.coeff n) (fSer24 hp c τ J K R) =
      (FprinMonos.map fun m => (PowerSeries.coeff n) (termSeries hp c τ J K R m)).sum +
        (Ecert.map fun m => (PowerSeries.coeff n) (termSeries hp c τ J K R m)).sum := by
  rw [fSer24, tp_coeff_monoList, allMonos, List.map_append, List.sum_append]

/-- The five principal monomials. -/
abbrev tpm1 : PMono := ⟨12, 3, 2, 0, 3, 2, 0, 0⟩
/-- `-U² τ³ v³`. -/
abbrev tpm2 : PMono := ⟨-1, 3, 2, 0, 3, 0, 0, 0⟩
/-- `-12 h K² U³ τ³ v³`. -/
abbrev tpm3 : PMono := ⟨-12, 3, 3, 1, 3, 0, 2, 0⟩
/-- `12 h K² U³ τ³ v⁴`. -/
abbrev tpm4 : PMono := ⟨12, 4, 3, 1, 3, 0, 2, 0⟩
/-- `24 R h U³ τ³ v⁴`. -/
abbrev tpm5 : PMono := ⟨24, 4, 3, 1, 3, 0, 0, 1⟩

theorem tp_prin_sum (hp : ℤ_[7]) (c τ J K R : C7) (n : ℕ) :
    (FprinMonos.map fun m => (PowerSeries.coeff n) (termSeries hp c τ J K R m)).sum =
      (PowerSeries.coeff n) (termSeries hp c τ J K R tpm1) +
        ((PowerSeries.coeff n) (termSeries hp c τ J K R tpm2) +
          ((PowerSeries.coeff n) (termSeries hp c τ J K R tpm3) +
            ((PowerSeries.coeff n) (termSeries hp c τ J K R tpm4) +
              ((PowerSeries.coeff n) (termSeries hp c τ J K R tpm5) + 0)))) :=
  rfl

theorem tp_coeff_zero_USerC_pow (hp : ℤ_[7]) (c : C7) (u : ℕ) :
    (PowerSeries.coeff 0) (USerC hp c ^ u) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply,
    coeff_USerC_zero, one_pow]

/-- The coefficient of `termSeries m` in its own degree `i` is `κₘ cⁱ`. -/
theorem tp_coeff_term_self (hp : ℤ_[7]) (c τ J K R : C7) (m : PMono) :
    (PowerSeries.coeff m.i) (termSeries hp c τ J K R m) = kappa hp τ J K R m * c ^ m.i := by
  rw [coeff_termSeries, if_pos le_rfl, Nat.sub_self, tp_coeff_zero_USerC_pow, mul_one]

/-- The coefficients of `termSeries m` below degree `i` vanish. -/
theorem tp_coeff_term_of_lt (hp : ℤ_[7]) (c τ J K R : C7) (m : PMono) {n : ℕ} (hn : n < m.i) :
    (PowerSeries.coeff n) (termSeries hp c τ J K R m) = 0 := by
  rw [coeff_termSeries, if_neg (Nat.not_le.mpr hn)]

theorem tp_kappa_pm1 (hp : ℤ_[7]) (τ J K R : C7) :
    kappa hp τ J K R tpm1 = 12 * τ ^ 3 * J ^ 2 := by
  show ((12 : ℤ) : C7) * ιC hp ^ 0 * τ ^ 3 * J ^ 2 * K ^ 0 * R ^ 0 = _
  push_cast
  ring

theorem tp_kappa_pm2 (hp : ℤ_[7]) (τ J K R : C7) : kappa hp τ J K R tpm2 = -τ ^ 3 := by
  show ((-1 : ℤ) : C7) * ιC hp ^ 0 * τ ^ 3 * J ^ 0 * K ^ 0 * R ^ 0 = _
  push_cast
  ring

theorem tp_kappa_pm3 (hp : ℤ_[7]) (τ J K R : C7) :
    kappa hp τ J K R tpm3 = -(12 * ιC hp * τ ^ 3 * K ^ 2) := by
  show ((-12 : ℤ) : C7) * ιC hp ^ 1 * τ ^ 3 * J ^ 0 * K ^ 2 * R ^ 0 = _
  push_cast
  ring

theorem tp_kappa_pm5 (hp : ℤ_[7]) (τ J K R : C7) :
    kappa hp τ J K R tpm5 = 24 * ιC hp * τ ^ 3 * R := by
  show ((24 : ℤ) : C7) * ιC hp ^ 1 * τ ^ 3 * J ^ 0 * K ^ 0 * R ^ 1 = _
  push_cast
  ring

/-- The principal part of the cubic coefficient: `(12J² - 1 - 12hK²) τ³ c³`. -/
theorem tp_prin_coeff_three (hp : ℤ_[7]) (c τ J K R : C7) :
    (FprinMonos.map fun m => (PowerSeries.coeff 3) (termSeries hp c τ J K R m)).sum =
      (12 * J ^ 2 - 1 - 12 * ιC hp * K ^ 2) * τ ^ 3 * c ^ 3 := by
  have e1 : (PowerSeries.coeff 3) (termSeries hp c τ J K R tpm1) = 12 * τ ^ 3 * J ^ 2 * c ^ 3 := by
    rw [← tp_kappa_pm1 hp τ J K R]
    exact tp_coeff_term_self hp c τ J K R tpm1
  have e2 : (PowerSeries.coeff 3) (termSeries hp c τ J K R tpm2) = (-τ ^ 3) * c ^ 3 := by
    rw [← tp_kappa_pm2 hp τ J K R]
    exact tp_coeff_term_self hp c τ J K R tpm2
  have e3 : (PowerSeries.coeff 3) (termSeries hp c τ J K R tpm3) =
      (-(12 * ιC hp * τ ^ 3 * K ^ 2)) * c ^ 3 := by
    rw [← tp_kappa_pm3 hp τ J K R]
    exact tp_coeff_term_self hp c τ J K R tpm3
  have e4 : (PowerSeries.coeff 3) (termSeries hp c τ J K R tpm4) = 0 :=
    tp_coeff_term_of_lt hp c τ J K R tpm4 (by decide)
  have e5 : (PowerSeries.coeff 3) (termSeries hp c τ J K R tpm5) = 0 :=
    tp_coeff_term_of_lt hp c τ J K R tpm5 (by decide)
  rw [tp_prin_sum hp c τ J K R 3, e1, e2, e3, e4, e5]
  ring

/-- The Gauss weight `‖κₘ‖·‖c‖ⁱ` is the norm of the monomial at `v = c`, `U = 1`. -/
theorem tp_weight_eq (hp : ℤ_[7]) (c τ J K R : C7) (m : PMono) :
    ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i = ‖m.eval c 1 (ιC hp) τ J K R‖ := by
  have e : kappa hp τ J K R m * c ^ m.i = m.eval c 1 (ιC hp) τ J K R := by
    rw [PMono.eval, kappa, one_pow]
    ring
  rw [← norm_pow, ← norm_mul, e]

/-! ## The Gauss estimates on the disc of radius `7^{-7/24}` -/

/-- The data of the τ-pole Gauss estimates: the radius `‖c‖ = 7^{-7/24}`, `‖h‖ = 7^{-s}`,
`‖τ‖ = 7^{T}` with `s, T ≥ 1`, and valuation lower bounds `e_J, e_K, e_R` for `J, K, R`. -/
structure TPoleHyp (hp : ℤ_[7]) (c τ J K R : C7) (s T eJ eK eR : ℝ) : Prop where
  hc : ‖c‖ = (7 : ℝ) ^ (-(7 / 24 : ℝ))
  hh : ‖ιC hp‖ = (7 : ℝ) ^ (-s)
  hτ : ‖τ‖ = (7 : ℝ) ^ (-(-T))
  hJ : ‖J‖ ≤ (7 : ℝ) ^ (-eJ)
  hK : ‖K‖ ≤ (7 : ℝ) ^ (-eK)
  hR : ‖R‖ ≤ (7 : ℝ) ^ (-eR)
  hs : 1 ≤ s
  hT : 1 ≤ T

section Hyp

variable {hp : ℤ_[7]} {c τ J K R : C7} {s T eJ eK eR : ℝ}
  (H : TPoleHyp hp c τ J K R s T eJ eK eR)

include H

theorem TPoleHyp.hc6 : 7 * ‖c‖ ^ 6 < 1 := seven_mul_rho_lt H.hc

theorem TPoleHyp.c_ne : c ≠ 0 := by
  intro h0
  have h1 := H.hc
  rw [h0, norm_zero] at h1
  exact (rpow7_pos _).ne h1

/-- The weight of a monomial, from its exponents. -/
theorem tp_weight_le (m : PMono) :
    ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i ≤
      (7 : ℝ) ^ (-((m.i : ℝ) * (7 / 24) + m.l * s - m.d * T + m.j * eJ + m.k * eK + m.q * eR)) := by
  rw [tp_weight_eq]
  exact norm_pmono_le m H.hc (le_of_eq norm_one) H.hh H.hτ H.hJ H.hK H.hR

theorem tp_w1 :
    ‖kappa hp τ J K R tpm1‖ * ‖c‖ ^ 3 ≤ (7 : ℝ) ^ (-(3 * (7 / 24) - 3 * T + 2 * eJ)) := by
  have e : ((tpm1.i : ℝ) * (7 / 24) + tpm1.l * s - tpm1.d * T + tpm1.j * eJ + tpm1.k * eK +
      tpm1.q * eR) = 3 * (7 / 24) - 3 * T + 2 * eJ := by
    show (((3 : ℕ) : ℝ) * (7 / 24) + ((0 : ℕ) : ℝ) * s - ((3 : ℕ) : ℝ) * T + ((2 : ℕ) : ℝ) * eJ +
      ((0 : ℕ) : ℝ) * eK + ((0 : ℕ) : ℝ) * eR) = _
    push_cast
    ring
  exact le_rpow7_of_le (tp_weight_le H tpm1) (le_of_eq e.symm)

theorem tp_w2 :
    ‖kappa hp τ J K R tpm2‖ * ‖c‖ ^ 3 ≤ (7 : ℝ) ^ (-(3 * (7 / 24) - 3 * T)) := by
  have e : ((tpm2.i : ℝ) * (7 / 24) + tpm2.l * s - tpm2.d * T + tpm2.j * eJ + tpm2.k * eK +
      tpm2.q * eR) = 3 * (7 / 24) - 3 * T := by
    show (((3 : ℕ) : ℝ) * (7 / 24) + ((0 : ℕ) : ℝ) * s - ((3 : ℕ) : ℝ) * T + ((0 : ℕ) : ℝ) * eJ +
      ((0 : ℕ) : ℝ) * eK + ((0 : ℕ) : ℝ) * eR) = _
    push_cast
    ring
  exact le_rpow7_of_le (tp_weight_le H tpm2) (le_of_eq e.symm)

theorem tp_w3 :
    ‖kappa hp τ J K R tpm3‖ * ‖c‖ ^ 3 ≤ (7 : ℝ) ^ (-(3 * (7 / 24) + s - 3 * T + 2 * eK)) := by
  have e : ((tpm3.i : ℝ) * (7 / 24) + tpm3.l * s - tpm3.d * T + tpm3.j * eJ + tpm3.k * eK +
      tpm3.q * eR) = 3 * (7 / 24) + s - 3 * T + 2 * eK := by
    show (((3 : ℕ) : ℝ) * (7 / 24) + ((1 : ℕ) : ℝ) * s - ((3 : ℕ) : ℝ) * T + ((0 : ℕ) : ℝ) * eJ +
      ((2 : ℕ) : ℝ) * eK + ((0 : ℕ) : ℝ) * eR) = _
    push_cast
    ring
  exact le_rpow7_of_le (tp_weight_le H tpm3) (le_of_eq e.symm)

theorem tp_w4 :
    ‖kappa hp τ J K R tpm4‖ * ‖c‖ ^ 4 ≤ (7 : ℝ) ^ (-(4 * (7 / 24) + s - 3 * T + 2 * eK)) := by
  have e : ((tpm4.i : ℝ) * (7 / 24) + tpm4.l * s - tpm4.d * T + tpm4.j * eJ + tpm4.k * eK +
      tpm4.q * eR) = 4 * (7 / 24) + s - 3 * T + 2 * eK := by
    show (((4 : ℕ) : ℝ) * (7 / 24) + ((1 : ℕ) : ℝ) * s - ((3 : ℕ) : ℝ) * T + ((0 : ℕ) : ℝ) * eJ +
      ((2 : ℕ) : ℝ) * eK + ((0 : ℕ) : ℝ) * eR) = _
    push_cast
    ring
  exact le_rpow7_of_le (tp_weight_le H tpm4) (le_of_eq e.symm)

theorem tp_w5 :
    ‖kappa hp τ J K R tpm5‖ * ‖c‖ ^ 4 ≤ (7 : ℝ) ^ (-(4 * (7 / 24) + s - 3 * T + eR)) := by
  have e : ((tpm5.i : ℝ) * (7 / 24) + tpm5.l * s - tpm5.d * T + tpm5.j * eJ + tpm5.k * eK +
      tpm5.q * eR) = 4 * (7 / 24) + s - 3 * T + eR := by
    show (((4 : ℕ) : ℝ) * (7 / 24) + ((1 : ℕ) : ℝ) * s - ((3 : ℕ) : ℝ) * T + ((0 : ℕ) : ℝ) * eJ +
      ((0 : ℕ) : ℝ) * eK + ((1 : ℕ) : ℝ) * eR) = _
    push_cast
    ring
  exact le_rpow7_of_le (tp_weight_le H tpm5) (le_of_eq e.symm)

/-- **The error monomials.** In every degree the error part of the coefficient is strictly below
`7^{-x}` for any `x` not exceeding the two principal valuations. -/
theorem tp_err_lt {x : ℝ}
    (hx : x ≤ min (min (min 0 (2 * eJ)) (s + 2 * eK) + 3 * (7 / 24) - 3 * T)
      (eR + s + 4 * (7 / 24) - 3 * T)) (n : ℕ) :
    ‖(Ecert.map fun m => (PowerSeries.coeff n) (termSeries hp c τ J K R m)).sum‖ <
      (7 : ℝ) ^ (-x) := by
  refine norm_list_sum_lt' (rpow7_pos _) fun m hm => ?_
  have hok : m.ok = true := List.all_eq_true.mp Ecert_ok m hm
  exact (norm_coeff_termSeries_le hp c τ J K R H.hc6 m n).trans_lt
    (lt_rpow7_of_lt (tp_weight_le H m) (lt_of_le_of_lt hx (exponent_gt m hok H.hs H.hT)))

theorem tp_term_le {M : ℝ} (m : PMono) (hW : ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i ≤ M) (n : ℕ) :
    ‖(PowerSeries.coeff n) (termSeries hp c τ J K R m)‖ ≤ M :=
  (norm_coeff_termSeries_le hp c τ J K R H.hc6 m n).trans hW

theorem tp_term_lt {M : ℝ} (m : PMono) (hW : ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i < M) (n : ℕ) :
    ‖(PowerSeries.coeff n) (termSeries hp c τ J K R m)‖ < M :=
  (norm_coeff_termSeries_le hp c τ J K R H.hc6 m n).trans_lt hW

/-- Beyond its own degree a monomial is strictly below any positive bound of its weight. -/
theorem tp_term_lt_of_gt {M : ℝ} (hM : 0 < M) (m : PMono)
    (hW : ‖kappa hp τ J K R m‖ * ‖c‖ ^ m.i ≤ M) {n : ℕ} (hn : m.i < n) :
    ‖(PowerSeries.coeff n) (termSeries hp c τ J K R m)‖ < M := by
  by_cases hκ : kappa hp τ J K R m = 0
  · rw [coeff_termSeries, if_pos hn.le, hκ, zero_mul, zero_mul, norm_zero]
    exact hM
  · exact (norm_coeff_termSeries_lt hp c τ J K R H.hc6 H.c_ne m hκ n hn).trans_le hW

/-- The principal part of every coefficient is at most a common bound of the five weights. -/
theorem tp_prin_le {M : ℝ} (h1 : ‖kappa hp τ J K R tpm1‖ * ‖c‖ ^ 3 ≤ M)
    (h2 : ‖kappa hp τ J K R tpm2‖ * ‖c‖ ^ 3 ≤ M) (h3 : ‖kappa hp τ J K R tpm3‖ * ‖c‖ ^ 3 ≤ M)
    (h4 : ‖kappa hp τ J K R tpm4‖ * ‖c‖ ^ 4 ≤ M) (h5 : ‖kappa hp τ J K R tpm5‖ * ‖c‖ ^ 4 ≤ M)
    (h0 : 0 ≤ M) (n : ℕ) :
    ‖(FprinMonos.map fun m => (PowerSeries.coeff n) (termSeries hp c τ J K R m)).sum‖ ≤ M := by
  rw [tp_prin_sum hp c τ J K R n]
  exact tp_add_le (tp_term_le H tpm1 h1 n) (tp_add_le (tp_term_le H tpm2 h2 n)
    (tp_add_le (tp_term_le H tpm3 h3 n) (tp_add_le (tp_term_le H tpm4 h4 n)
      (tp_add_le (tp_term_le H tpm5 h5 n) (by rw [norm_zero]; exact h0)))))

/-- Beyond degree `3`, with the two quartic weights strictly below `M`. -/
theorem tp_prin_lt_three {M : ℝ} (hM : 0 < M) (h1 : ‖kappa hp τ J K R tpm1‖ * ‖c‖ ^ 3 ≤ M)
    (h2 : ‖kappa hp τ J K R tpm2‖ * ‖c‖ ^ 3 ≤ M) (h3 : ‖kappa hp τ J K R tpm3‖ * ‖c‖ ^ 3 ≤ M)
    (h4 : ‖kappa hp τ J K R tpm4‖ * ‖c‖ ^ 4 < M) (h5 : ‖kappa hp τ J K R tpm5‖ * ‖c‖ ^ 4 < M)
    {n : ℕ} (hn : 3 < n) :
    ‖(FprinMonos.map fun m => (PowerSeries.coeff n) (termSeries hp c τ J K R m)).sum‖ < M := by
  rw [tp_prin_sum hp c τ J K R n]
  exact ultra_add_lt (tp_term_lt_of_gt H hM tpm1 h1 hn) (ultra_add_lt
    (tp_term_lt_of_gt H hM tpm2 h2 hn) (ultra_add_lt (tp_term_lt_of_gt H hM tpm3 h3 hn)
      (ultra_add_lt (tp_term_lt H tpm4 h4 n) (ultra_add_lt (tp_term_lt H tpm5 h5 n)
        (by rw [norm_zero]; exact hM)))))

/-- Beyond degree `4` every principal monomial is strictly below a bound of the weights. -/
theorem tp_prin_lt_four {M : ℝ} (hM : 0 < M) (h1 : ‖kappa hp τ J K R tpm1‖ * ‖c‖ ^ 3 ≤ M)
    (h2 : ‖kappa hp τ J K R tpm2‖ * ‖c‖ ^ 3 ≤ M) (h3 : ‖kappa hp τ J K R tpm3‖ * ‖c‖ ^ 3 ≤ M)
    (h4 : ‖kappa hp τ J K R tpm4‖ * ‖c‖ ^ 4 ≤ M) (h5 : ‖kappa hp τ J K R tpm5‖ * ‖c‖ ^ 4 ≤ M)
    {n : ℕ} (hn : 4 < n) :
    ‖(FprinMonos.map fun m => (PowerSeries.coeff n) (termSeries hp c τ J K R m)).sum‖ < M := by
  have hn3 : 3 < n := by omega
  rw [tp_prin_sum hp c τ J K R n]
  exact ultra_add_lt (tp_term_lt_of_gt H hM tpm1 h1 hn3) (ultra_add_lt
    (tp_term_lt_of_gt H hM tpm2 h2 hn3) (ultra_add_lt (tp_term_lt_of_gt H hM tpm3 h3 hn3)
      (ultra_add_lt (tp_term_lt_of_gt H hM tpm4 h4 hn) (ultra_add_lt
        (tp_term_lt_of_gt H hM tpm5 h5 hn) (by rw [norm_zero]; exact hM)))))

/-- The principal part of the quartic coefficient has the norm of the `R`-monomial when that
monomial carries the bound and the other quartic monomial is strictly smaller. -/
theorem tp_norm_prin_four {M : ℝ} (hM : 0 < M) (h1 : ‖kappa hp τ J K R tpm1‖ * ‖c‖ ^ 3 ≤ M)
    (h2 : ‖kappa hp τ J K R tpm2‖ * ‖c‖ ^ 3 ≤ M) (h3 : ‖kappa hp τ J K R tpm3‖ * ‖c‖ ^ 3 ≤ M)
    (h4 : ‖kappa hp τ J K R tpm4‖ * ‖c‖ ^ 4 < M) (h5 : ‖kappa hp τ J K R tpm5‖ * ‖c‖ ^ 4 = M) :
    ‖(FprinMonos.map fun m => (PowerSeries.coeff 4) (termSeries hp c τ J K R m)).sum‖ = M := by
  have e5 : (PowerSeries.coeff 4) (termSeries hp c τ J K R tpm5) = kappa hp τ J K R tpm5 * c ^ 4 :=
    tp_coeff_term_self hp c τ J K R tpm5
  have t5 : ‖(PowerSeries.coeff 4) (termSeries hp c τ J K R tpm5) + 0‖ = M := by
    rw [add_zero, e5, norm_mul, norm_pow]
    exact h5
  rw [tp_prin_sum hp c τ J K R 4]
  exact tp_add_eq (tp_term_lt_of_gt H hM tpm1 h1 (by decide)) (tp_add_eq
    (tp_term_lt_of_gt H hM tpm2 h2 (by decide)) (tp_add_eq
      (tp_term_lt_of_gt H hM tpm3 h3 (by decide)) (tp_add_eq (tp_term_lt H tpm4 h4 4) t5)))

/-- **Regime 3: the constant of the braces dominates.** With `μ ≤ 0, 2e_J, s + 2e_K`,
`μ < e_R + s + ρ` and `‖12J² - 1 - 12hK²‖ = 7^{-μ}`, the cubic coefficient of `fSer24` has norm
`7^{-(μ + 3ρ - 3T)}`, no coefficient is larger, and every later one is strictly smaller. -/
theorem tp_coeff_three {μ : ℝ} (hμ0 : μ ≤ 0) (hμJ : μ ≤ 2 * eJ) (hμK : μ ≤ s + 2 * eK)
    (hlin : μ < eR + s + 7 / 24)
    (hprin : ‖12 * J ^ 2 - 1 - 12 * ιC hp * K ^ 2‖ = (7 : ℝ) ^ (-μ)) :
    ‖(PowerSeries.coeff 3) (fSer24 hp c τ J K R)‖ = (7 : ℝ) ^ (-(μ + 3 * (7 / 24) - 3 * T)) ∧
      (∀ n, ‖(PowerSeries.coeff n) (fSer24 hp c τ J K R)‖ ≤
        (7 : ℝ) ^ (-(μ + 3 * (7 / 24) - 3 * T))) ∧
      ∀ n, 3 < n → ‖(PowerSeries.coeff n) (fSer24 hp c τ J K R)‖ <
        (7 : ℝ) ^ (-(μ + 3 * (7 / 24) - 3 * T)) := by
  have hM : (0 : ℝ) < (7 : ℝ) ^ (-(μ + 3 * (7 / 24) - 3 * T)) := rpow7_pos _
  have h1 := le_rpow7_of_le (tp_w1 H)
    (by linarith : μ + 3 * (7 / 24) - 3 * T ≤ 3 * (7 / 24) - 3 * T + 2 * eJ)
  have h2 := le_rpow7_of_le (tp_w2 H)
    (by linarith : μ + 3 * (7 / 24) - 3 * T ≤ 3 * (7 / 24) - 3 * T)
  have h3 := le_rpow7_of_le (tp_w3 H)
    (by linarith : μ + 3 * (7 / 24) - 3 * T ≤ 3 * (7 / 24) + s - 3 * T + 2 * eK)
  have h4 := lt_rpow7_of_lt (tp_w4 H)
    (by linarith : μ + 3 * (7 / 24) - 3 * T < 4 * (7 / 24) + s - 3 * T + 2 * eK)
  have h5 := lt_rpow7_of_lt (tp_w5 H)
    (by linarith : μ + 3 * (7 / 24) - 3 * T < 4 * (7 / 24) + s - 3 * T + eR)
  have hmin : μ ≤ min (min 0 (2 * eJ)) (s + 2 * eK) := le_min (le_min hμ0 hμJ) hμK
  have herr : ∀ n, ‖(Ecert.map fun m => (PowerSeries.coeff n) (termSeries hp c τ J K R m)).sum‖ <
      (7 : ℝ) ^ (-(μ + 3 * (7 / 24) - 3 * T)) := fun n =>
    tp_err_lt H (le_min (by linarith) (by linarith)) n
  have hP3 : ‖(FprinMonos.map fun m => (PowerSeries.coeff 3) (termSeries hp c τ J K R m)).sum‖ =
      (7 : ℝ) ^ (-(μ + 3 * (7 / 24) - 3 * T)) := by
    rw [tp_prin_coeff_three, norm_mul, norm_mul, norm_pow, norm_pow, hprin, H.hτ, H.hc,
      rpow7_npow, rpow7_npow, rpow7_mul, rpow7_mul]
    congr 1
    push_cast
    ring
  refine ⟨?_, fun n => ?_, fun n hn => ?_⟩
  · rw [tp_coeff_fSer24]
    exact tp_eq_add hP3 (herr 3)
  · rw [tp_coeff_fSer24]
    exact tp_add_le (tp_prin_le H h1 h2 h3 h4.le h5.le hM.le n) (herr n).le
  · rw [tp_coeff_fSer24]
    exact ultra_add_lt (tp_prin_lt_three H hM h1 h2 h3 h4 h5 hn) (herr n)

/-- **Regime 4: the linear term dominates or ties.** With `e_R + s + ρ ≤ 0, 2e_J, s + 2e_K` and
`‖R‖ = 7^{-e_R}`, the quartic coefficient of `fSer24` has norm `7^{-(e_R + s + 4ρ - 3T)}`, no
coefficient is larger, and every later one is strictly smaller. -/
theorem tp_coeff_four (h0 : eR + s + 7 / 24 ≤ 0) (hJ' : eR + s + 7 / 24 ≤ 2 * eJ)
    (hK' : eR + s + 7 / 24 ≤ s + 2 * eK) (hR : ‖R‖ = (7 : ℝ) ^ (-eR)) :
    ‖(PowerSeries.coeff 4) (fSer24 hp c τ J K R)‖ =
        (7 : ℝ) ^ (-(eR + s + 4 * (7 / 24) - 3 * T)) ∧
      (∀ n, ‖(PowerSeries.coeff n) (fSer24 hp c τ J K R)‖ ≤
        (7 : ℝ) ^ (-(eR + s + 4 * (7 / 24) - 3 * T))) ∧
      ∀ n, 4 < n → ‖(PowerSeries.coeff n) (fSer24 hp c τ J K R)‖ <
        (7 : ℝ) ^ (-(eR + s + 4 * (7 / 24) - 3 * T)) := by
  have hM : (0 : ℝ) < (7 : ℝ) ^ (-(eR + s + 4 * (7 / 24) - 3 * T)) := rpow7_pos _
  have h1 := le_rpow7_of_le (tp_w1 H)
    (by linarith : eR + s + 4 * (7 / 24) - 3 * T ≤ 3 * (7 / 24) - 3 * T + 2 * eJ)
  have h2 := le_rpow7_of_le (tp_w2 H)
    (by linarith : eR + s + 4 * (7 / 24) - 3 * T ≤ 3 * (7 / 24) - 3 * T)
  have h3 := le_rpow7_of_le (tp_w3 H)
    (by linarith : eR + s + 4 * (7 / 24) - 3 * T ≤ 3 * (7 / 24) + s - 3 * T + 2 * eK)
  have h4 := lt_rpow7_of_lt (tp_w4 H)
    (by linarith : eR + s + 4 * (7 / 24) - 3 * T < 4 * (7 / 24) + s - 3 * T + 2 * eK)
  have h5 : ‖kappa hp τ J K R tpm5‖ * ‖c‖ ^ 4 = (7 : ℝ) ^ (-(eR + s + 4 * (7 / 24) - 3 * T)) := by
    rw [tp_kappa_pm5, norm_mul, norm_mul, norm_mul, norm_pow, C7.norm_24, H.hh, H.hτ, hR, H.hc,
      one_mul, rpow7_npow, rpow7_npow, rpow7_mul, rpow7_mul, rpow7_mul]
    congr 1
    push_cast
    ring
  have hmin : eR + s + 7 / 24 ≤ min (min 0 (2 * eJ)) (s + 2 * eK) := le_min (le_min h0 hJ') hK'
  have herr : ∀ n, ‖(Ecert.map fun m => (PowerSeries.coeff n) (termSeries hp c τ J K R m)).sum‖ <
      (7 : ℝ) ^ (-(eR + s + 4 * (7 / 24) - 3 * T)) := fun n =>
    tp_err_lt H (le_min (by linarith) le_rfl) n
  refine ⟨?_, fun n => ?_, fun n hn => ?_⟩
  · rw [tp_coeff_fSer24]
    exact tp_eq_add (tp_norm_prin_four H hM h1 h2 h3 h4 h5) (herr 4)
  · rw [tp_coeff_fSer24]
    exact tp_add_le (tp_prin_le H h1 h2 h3 h4.le h5.le hM.le n) (herr n).le
  · rw [tp_coeff_fSer24]
    exact ultra_add_lt (tp_prin_lt_four H hM h1 h2 h3 h4.le h5.le hn) (herr n)

end Hyp

/-! ## The counts -/

/-- **Strassmann at a top coefficient.** If the degree-`d` coefficient of `fSer24` is the last
largest one, at most `d` nonunit places lie on the closed disc of radius `‖c‖`. -/
theorem tp_count_of_top (hp : ℤ_[7]) (hhp0 : hp ≠ 0) (c τ J K R : C7) (hc6 : 7 * ‖c‖ ^ 6 < 1)
    (hc0 : c ≠ 0) {N M : ℕ} (hN : Nat.Coprime 7 N) (hNM : (N : ℤ_[7]) * hp = M) (d : ℕ)
    (hle : ∀ n, ‖(PowerSeries.coeff n) (fSer24 hp c τ J K R)‖ ≤
      ‖(PowerSeries.coeff d) (fSer24 hp c τ J K R)‖)
    (hlt : ∀ n, d < n → ‖(PowerSeries.coeff n) (fSer24 hp c τ J K R)‖ <
      ‖(PowerSeries.coeff d) (fSer24 hp c τ J K R)‖)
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
  refine StrassmannC.card_zeros_le d _ hnull hle hlt _ ?_
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  show ‖v / c‖ ≤ 1 ∧
    StrassmannC.ev (fun n => (PowerSeries.coeff n) (fSer24 hp c τ J K R)) (v / c) = 0
  obtain ⟨hv0, hvc, Xv, hX1, hXN, hdet, hlam⟩ := hS v hv
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  refine ⟨?_, tp_zero hp c τ J K R hc6 hc0 hhp0 hN hNM hv0 hvc hX1 hXN hdet hlam⟩
  rw [norm_div, div_le_one hcpos]
  exact hvc

/-- **The nonunit count, regime 3** (Section 11.24, (N)): when the constant of the braces
dominates, at most three nonunit places lie on the disc `v(1 - y) ≥ 7/24`. -/
theorem tpole_card_le_three (hp : ℤ_[7]) (hhp0 : hp ≠ 0) (τ J K R : C7) {s T eJ eK eR μ : ℝ}
    (hs : 1 ≤ s) (hT : 1 ≤ T) (hh : ‖hp‖ = (7 : ℝ) ^ (-s)) (hτ : ‖τ‖ = (7 : ℝ) ^ (-(-T)))
    (hJ : ‖J‖ ≤ (7 : ℝ) ^ (-eJ)) (hK : ‖K‖ ≤ (7 : ℝ) ^ (-eK)) (hR : ‖R‖ ≤ (7 : ℝ) ^ (-eR))
    (hμ0 : μ ≤ 0) (hμJ : μ ≤ 2 * eJ) (hμK : μ ≤ s + 2 * eK) (hlin : μ < eR + s + 7 / 24)
    (hprin : ‖12 * J ^ 2 - 1 - 12 * ιC hp * K ^ 2‖ = (7 : ℝ) ^ (-μ))
    {N M : ℕ} (hN : Nat.Coprime 7 N) (hNM : (N : ℤ_[7]) * hp = M) (S : Finset C7)
    (hS : ∀ v ∈ S, v ≠ 0 ∧ ‖v‖ ≤ (7 : ℝ) ^ (-(7 / 24 : ℝ)) ∧
      ∃ Xv : C7, ‖1 + Xv‖ < 1 ∧ (-Xv) ^ N = (1 - v) ^ M ∧
      hessDet 1 (-ιC hp) τ Xv ((1 - v) / v) ≠ 0 ∧
      lam 1 (-ιC hp) τ (J - ιC hp * K) (-(ιC hp * J) + τ * K) Xv ((1 - v) / v) 1 =
        Rscalar (ιC hp) τ J K R) :
    S.card ≤ 3 := by
  obtain ⟨c, hc⟩ := exists_norm_rho
  have H : TPoleHyp hp c τ J K R s T eJ eK eR :=
    ⟨hc, by rw [norm_ιC]; exact hh, hτ, hJ, hK, hR, hs, hT⟩
  obtain ⟨h3, hle, hlt⟩ := tp_coeff_three H hμ0 hμJ hμK hlin hprin
  refine tp_count_of_top hp hhp0 c τ J K R H.hc6 H.c_ne hN hNM 3
    (fun n => by rw [h3]; exact hle n) (fun n hn => by rw [h3]; exact hlt n hn) S fun v hv => ?_
  obtain ⟨hv0, hvc, hrest⟩ := hS v hv
  exact ⟨hv0, by rw [hc]; exact hvc, hrest⟩

/-- **The nonunit count, regime 4** (Section 11.24, (N)): when the linear term of the braces
dominates or ties, at most four nonunit places lie on the disc `v(1 - y) ≥ 7/24`. -/
theorem tpole_card_le_four (hp : ℤ_[7]) (hhp0 : hp ≠ 0) (τ J K R : C7) {s T eJ eK eR : ℝ}
    (hs : 1 ≤ s) (hT : 1 ≤ T) (hh : ‖hp‖ = (7 : ℝ) ^ (-s)) (hτ : ‖τ‖ = (7 : ℝ) ^ (-(-T)))
    (hJ : ‖J‖ ≤ (7 : ℝ) ^ (-eJ)) (hK : ‖K‖ ≤ (7 : ℝ) ^ (-eK)) (hR : ‖R‖ = (7 : ℝ) ^ (-eR))
    (h0 : eR + s + 7 / 24 ≤ 0) (hJ' : eR + s + 7 / 24 ≤ 2 * eJ)
    (hK' : eR + s + 7 / 24 ≤ s + 2 * eK)
    {N M : ℕ} (hN : Nat.Coprime 7 N) (hNM : (N : ℤ_[7]) * hp = M) (S : Finset C7)
    (hS : ∀ v ∈ S, v ≠ 0 ∧ ‖v‖ ≤ (7 : ℝ) ^ (-(7 / 24 : ℝ)) ∧
      ∃ Xv : C7, ‖1 + Xv‖ < 1 ∧ (-Xv) ^ N = (1 - v) ^ M ∧
      hessDet 1 (-ιC hp) τ Xv ((1 - v) / v) ≠ 0 ∧
      lam 1 (-ιC hp) τ (J - ιC hp * K) (-(ιC hp * J) + τ * K) Xv ((1 - v) / v) 1 =
        Rscalar (ιC hp) τ J K R) :
    S.card ≤ 4 := by
  obtain ⟨c, hc⟩ := exists_norm_rho
  have H : TPoleHyp hp c τ J K R s T eJ eK eR :=
    ⟨hc, by rw [norm_ιC]; exact hh, hτ, hJ, hK, hR.le, hs, hT⟩
  obtain ⟨h4, hle, hlt⟩ := tp_coeff_four H h0 hJ' hK' hR
  refine tp_count_of_top hp hhp0 c τ J K R H.hc6 H.c_ne hN hNM 4
    (fun n => by rw [h4]; exact hle n) (fun n hn => by rw [h4]; exact hlt n hn) S fun v hv => ?_
  obtain ⟨hv0, hvc, hrest⟩ := hS v hv
  exact ⟨hv0, by rw [hc]; exact hvc, hrest⟩

/-- **The nonunit count for integral inverse parameters** (Section 11.24, (N)): if `J, K, R` are
integral and `12J² - 1` is a unit, at most three nonunit places lie on the disc. -/
theorem tpole_card_le_three_int (hp : ℤ_[7]) (hhp0 : hp ≠ 0) (τ J K R : C7) {s T : ℝ}
    (hs : 1 ≤ s) (hT : 1 ≤ T) (hh : ‖hp‖ = (7 : ℝ) ^ (-s)) (hτ : ‖τ‖ = (7 : ℝ) ^ (-(-T)))
    (hJ : ‖J‖ ≤ 1) (hK : ‖K‖ ≤ 1) (hR : ‖R‖ ≤ 1) (hunit : ‖12 * J ^ 2 - 1‖ = 1)
    {N M : ℕ} (hN : Nat.Coprime 7 N) (hNM : (N : ℤ_[7]) * hp = M) (S : Finset C7)
    (hS : ∀ v ∈ S, v ≠ 0 ∧ ‖v‖ ≤ (7 : ℝ) ^ (-(7 / 24 : ℝ)) ∧
      ∃ Xv : C7, ‖1 + Xv‖ < 1 ∧ (-Xv) ^ N = (1 - v) ^ M ∧
      hessDet 1 (-ιC hp) τ Xv ((1 - v) / v) ≠ 0 ∧
      lam 1 (-ιC hp) τ (J - ιC hp * K) (-(ιC hp * J) + τ * K) Xv ((1 - v) / v) 1 =
        Rscalar (ιC hp) τ J K R) :
    S.card ≤ 3 := by
  have h70 : (7 : ℝ) ^ (-(0 : ℝ)) = 1 := by rw [neg_zero, Real.rpow_zero]
  have hsm : ‖12 * ιC hp * K ^ 2‖ < 1 := by
    rw [norm_mul, norm_mul, norm_pow, C7.norm_twelve, one_mul, norm_ιC, hh]
    calc (7 : ℝ) ^ (-s) * ‖K‖ ^ 2 ≤ (7 : ℝ) ^ (-s) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hK) (rpow7_pos _).le
      _ = (7 : ℝ) ^ (-s) := mul_one _
      _ < 1 := rpow7_lt_one (by linarith)
  have hG : ‖12 * J ^ 2 - 1 - 12 * ιC hp * K ^ 2‖ = (7 : ℝ) ^ (-(0 : ℝ)) := by
    rw [h70, sub_eq_add_neg (12 * J ^ 2 - 1)]
    exact tp_eq_add hunit (by rw [norm_neg]; exact hsm)
  exact tpole_card_le_three hp hhp0 τ J K R (eJ := 0) (eK := 0) (eR := 0) (μ := 0) hs hT hh hτ
    (by rw [h70]; exact hJ) (by rw [h70]; exact hK) (by rw [h70]; exact hR) le_rfl
    (by norm_num) (by linarith) (by linarith) hG hN hNM S hS

end NahmDR.Shift11
