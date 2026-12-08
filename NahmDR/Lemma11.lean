import NahmDR.Geom7
import NahmDR.Shift11

/-!
# Lemma 11.11: at most two nonunit embeddings (the analytic core)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.15,
Lemma 11.11 (`v₇(h) > 0`, `τ ∈ ℤ₇`).

**Statement proved here (`nonunit_card_le_two`).** Let `h, τ ∈ ℤ₇` with `0 < ‖h‖ < 1`,
`h = M/N` with `7 ∤ N`, and `B, C, r ∈ ℚ₇`. Let `S ⊂ ℂ₇` be a finite set of points `v ≠ 0` with
`v₇(v) > 1/6`, each carrying `X ∈ ℂ₇` with

  `‖1 + X‖ < 1`,  `(-X)ᴺ = (1 - v)ᴹ`,  `D ≠ 0`,  `λ₁(1, -h, τ; B, C; X, (1 - v)/v) = r`.

Then `|S| ≤ 2`.

**Proof, as in the paper.** Choose `c` with `max(1/7, maxₛ ‖v‖) < ‖c‖ < 7^{-1/6}`
(`exists_norm_btwn`), so every point is `v = c t` with `‖t‖ < 1`. The principal branch gives
`1 + X = h v U(v)` (`eq_br`, `one_sub_br`), and `λ₁ = r` becomes `P - r h v D₀³ = 0`
(`Shift11.first_eq`). On the disc `‖t‖ ≤ 1` the left side is `∑ aₙ tⁿ` with

  `a = p + e`,  `p = F_B + (-r h c) t + (h C² c²/2) t²`,

and every coefficient of `e` has norm below `M = max ‖pₙ‖` (`eSeq_lt`):
* `B² (L D₀² - 1)/2`, `(U²L³ - 1)/24`-type terms and `h · (integral)`: the series
  `L D₀² - 1`, `U D₀² - 1`, `D₀³ - 1`, `e₁₀`, `e₀₀ + 1` have small coefficients because they vanish
  modulo `smallIdeal` (`small1` … `small7`), and `‖F_B‖ ≥ max(1, ‖B‖²)` (`norm_FB_ge`);
* the mixed term `B C h c` by AM-GM (`lt_of_sq_eq`) since `‖h‖ < 1`;
* the `C`-linear term `C h c`: below `1` if `‖C‖ ≤ 1`, and below `‖h C² c²‖` if `‖C‖ ≥ 7`, as
  `‖C‖ ‖c‖ > 7 · 1/7`.
The coefficients tend to zero (`aSeq_null`, via `geomRing`). Strassmann's theorem with principal
terms of degree `≤ 2` (`card_zeros_le_of_principal`) bounds the zeros `t = v/c` by two.

Distinct embeddings give distinct `v` (the principal branch fixes `X`), which turns this into
`n_N ≤ 2`; that bookkeeping, and the entry `v₇(v) > 1/6` (Section 11.20), are separate.
-/

open PowerSeries Filter Topology

namespace NahmDR.Lemma11

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Shift11

/-- The coefficients of a series over `O7`, in `ℂ₇`. -/
noncomputable abbrev cf (g : PowerSeries O7) : ℕ → C7 := fun n => ((coeff n g : O7) : C7)

theorem norm_cf_le (g : PowerSeries O7) (n : ℕ) : ‖cf g n‖ ≤ 1 := mem_O7.mp (coeff n g).2

/-! ## The series on the rescaled disc `v = c t` -/

/-- The scale `c`, as an element of `O7`. -/
noncomputable def cO {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) : O7 :=
  ⟨c, mem_O7.mpr (norm_lt_one_of_seven hc).le⟩

/-- `v = c t`. -/
noncomputable def vS {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) : PowerSeries O7 := C (cO hc) * X

/-- `L = 1 + (τ - 1) v`. -/
noncomputable def LS (τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) : PowerSeries O7 :=
  1 + C (ιZ τ - 1) * vS hc

/-- `D₀ = U L - h`. -/
noncomputable def DS (h τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) : PowerSeries O7 :=
  Useries h hc * LS τ hc - C (ιZ h)

/-- `X = h v U - 1`. -/
noncomputable def XS (h : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) : PowerSeries O7 :=
  C (ιZ h) * vS hc * Useries h hc - 1

noncomputable def E00 (h τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) : PowerSeries O7 :=
  e00 (vS hc) (Useries h hc) (C (ιZ h)) (LS τ hc) (DS h τ hc) (XS h hc)

noncomputable def E10 (h τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) : PowerSeries O7 :=
  e10 (vS hc) (Useries h hc) (C (ιZ h)) (LS τ hc) (DS h τ hc) (XS h hc)

noncomputable def QC (h τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) : PowerSeries O7 :=
  qc (vS hc) (Useries h hc) (LS τ hc) (DS h τ hc) (XS h hc)

/-! ## Principal and error coefficients -/

/-- `F_B = (12 B² - 1)/24`. -/
noncomputable def P0 (sB : ℚ_[7]) : C7 := ιQ sB ^ 2 / 2 - 1 / 24

/-- `-r h c`. -/
noncomputable def P1 (h : ℤ_[7]) (c : C7) (r : ℚ_[7]) : C7 := -(ιQ r * ιC h * c)

/-- `h C² c² / 2`. -/
noncomputable def P2 (h : ℤ_[7]) (c : C7) (sC : ℚ_[7]) : C7 := ιC h * ιQ sC ^ 2 * c ^ 2 / 2

noncomputable def Mmax (h : ℤ_[7]) (c : C7) (sB sC r : ℚ_[7]) : ℝ :=
  max (max ‖P0 sB‖ ‖P1 h c r‖) ‖P2 h c sC‖

/-- The principal coefficients: `F_B`, `-r h c`, `h C² c²/2` in degrees `0, 1, 2`. -/
noncomputable def pSeq (h : ℤ_[7]) (c : C7) (sB sC r : ℚ_[7]) (n : ℕ) : C7 :=
  if n = 0 then P0 sB else if n = 1 then P1 h c r else if n = 2 then P2 h c sC else 0

/-- The remaining coefficients, one term per shift monomial. -/
noncomputable def eSeq (h τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) (sB sC r : ℚ_[7])
    (n : ℕ) : C7 :=
  ιQ sB ^ 2 / 2 * cf (LS τ hc * DS h τ hc ^ 2 - 1) n
    + ιQ sB * ιQ sC * ιC h * c * cf (X * DS h τ hc ^ 2) n
    + P2 h c sC * cf (X * (X * (Useries h hc * DS h τ hc ^ 2 - 1))) n
    + ιQ sB / 2 * cf (E10 h τ hc) n
    + ιQ sC * ιC h * c / 2 * cf (X * QC h τ hc) n
    + 1 / 24 * cf (E00 h τ hc + 1) n
    + P1 h c r * cf (X * (DS h τ hc ^ 3 - 1)) n

/-- The coefficients of `P - r h v D₀³` in `t`. -/
noncomputable def aSeq (h τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) (sB sC r : ℚ_[7])
    (n : ℕ) : C7 :=
  pSeq h c sB sC r n + eSeq h τ hc sB sC r n

/-! ## Reduction modulo `smallIdeal` -/

theorem red_C {a : O7} (ha : ‖(a : C7)‖ < 1) : Ideal.Quotient.mk smallIdeal (C a) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (C_mem_smallIdeal ha)

theorem red_vS {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) : Ideal.Quotient.mk smallIdeal (vS hc) = 0 := by
  rw [vS, map_mul, red_C (a := cO hc) (norm_lt_one_of_seven hc), zero_mul]

theorem red_U (h : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) :
    Ideal.Quotient.mk smallIdeal (Useries h hc) = 1 :=
  (Ideal.Quotient.eq.mpr (Useries_sub_one_mem h hc)).trans (map_one _)

theorem red_h {h : ℤ_[7]} (hh : ‖h‖ < 1) : Ideal.Quotient.mk smallIdeal (C (ιZ h)) = 0 :=
  red_C (a := ιZ h) (by show ‖ιC h‖ < 1; rw [norm_ιC]; exact hh)

theorem red_LS (τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) :
    Ideal.Quotient.mk smallIdeal (LS τ hc) = 1 := by
  rw [LS, map_add, map_one, map_mul, red_vS hc, mul_zero, add_zero]

theorem red_DS {h : ℤ_[7]} (hh : ‖h‖ < 1) (τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) :
    Ideal.Quotient.mk smallIdeal (DS h τ hc) = 1 := by
  rw [DS, map_sub, map_mul, red_U h hc, red_LS τ hc, red_h hh, mul_one, sub_zero]

theorem red_XS {h : ℤ_[7]} (hh : ‖h‖ < 1) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) :
    Ideal.Quotient.mk smallIdeal (XS h hc) = -1 := by
  rw [XS, map_sub, map_mul, map_mul, red_h hh, zero_mul, zero_mul, map_one, zero_sub]

theorem small_of_red {g : PowerSeries O7} (hg : Ideal.Quotient.mk smallIdeal g = 0) (n : ℕ) :
    ‖cf g n‖ < 1 :=
  mem_smallIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hg) n

theorem small1 {h : ℤ_[7]} (hh : ‖h‖ < 1) (τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1)
    (n : ℕ) : ‖cf (LS τ hc * DS h τ hc ^ 2 - 1) n‖ < 1 :=
  small_of_red (by
    rw [map_sub, map_mul, map_pow, red_LS τ hc, red_DS hh τ hc, map_one]
    ring) n

theorem small3 {h : ℤ_[7]} (hh : ‖h‖ < 1) (τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1)
    (n : ℕ) : ‖cf (X * (X * (Useries h hc * DS h τ hc ^ 2 - 1))) n‖ < 1 :=
  small_of_red (by
    rw [map_mul, map_mul, map_sub, map_mul, map_pow, red_U h hc, red_DS hh τ hc, map_one]
    ring) n

theorem small4 {h : ℤ_[7]} (hh : ‖h‖ < 1) (τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1)
    (n : ℕ) : ‖cf (E10 h τ hc) n‖ < 1 :=
  small_of_red (by
    rw [E10, map_e10, red_vS hc, red_U h hc, red_h hh, red_LS τ hc, red_DS hh τ hc,
      red_XS hh hc, e10_base]) n

theorem small6 {h : ℤ_[7]} (hh : ‖h‖ < 1) (τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1)
    (n : ℕ) : ‖cf (E00 h τ hc + 1) n‖ < 1 :=
  small_of_red (by
    rw [map_add, map_one, E00, map_e00, red_vS hc, red_U h hc, red_h hh, red_LS τ hc,
      red_DS hh τ hc, red_XS hh hc, e00_base]
    ring) n

theorem small7 {h : ℤ_[7]} (hh : ‖h‖ < 1) (τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1)
    (n : ℕ) : ‖cf (X * (DS h τ hc ^ 3 - 1)) n‖ < 1 :=
  small_of_red (by
    rw [map_mul, map_sub, map_pow, red_DS hh τ hc, map_one]
    ring) n

/-! ## Geometric decay of the series -/

theorem vS_mem {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) {θ : ℝ} (hθ0 : 0 ≤ θ) (hcθ : ‖c‖ ≤ θ) :
    vS hc ∈ geomRing hθ0 :=
  CX_mem_geomRing hθ0 (cO hc) hcθ

theorem US_mem (h : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθc : 7 * ‖c‖ ^ 6 ≤ θ ^ 6) : Useries h hc ∈ geomRing hθ0 :=
  Useries_mem_geomRing h hc hθ0 hθc

theorem LS_mem (τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hcθ : ‖c‖ ≤ θ) : LS τ hc ∈ geomRing hθ0 :=
  add_mem (one_mem _) (mul_mem (C_mem_geomRing hθ0 _) (vS_mem hc hθ0 hcθ))

theorem DS_mem (h τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hcθ : ‖c‖ ≤ θ) (hθc : 7 * ‖c‖ ^ 6 ≤ θ ^ 6) : DS h τ hc ∈ geomRing hθ0 :=
  sub_mem (mul_mem (US_mem h hc hθ0 hθc) (LS_mem τ hc hθ0 hcθ)) (C_mem_geomRing hθ0 _)

theorem XS_mem (h : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hcθ : ‖c‖ ≤ θ) (hθc : 7 * ‖c‖ ^ 6 ≤ θ ^ 6) : XS h hc ∈ geomRing hθ0 :=
  sub_mem (mul_mem (mul_mem (C_mem_geomRing hθ0 _) (vS_mem hc hθ0 hcθ)) (US_mem h hc hθ0 hθc))
    (one_mem _)

theorem E00_mem (h τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hcθ : ‖c‖ ≤ θ) (hθc : 7 * ‖c‖ ^ 6 ≤ θ ^ 6) : E00 h τ hc ∈ geomRing hθ0 :=
  e00_mem (vS_mem hc hθ0 hcθ) (US_mem h hc hθ0 hθc) (C_mem_geomRing hθ0 _)
    (LS_mem τ hc hθ0 hcθ) (DS_mem h τ hc hθ0 hcθ hθc) (XS_mem h hc hθ0 hcθ hθc)

theorem E10_mem (h τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hcθ : ‖c‖ ≤ θ) (hθc : 7 * ‖c‖ ^ 6 ≤ θ ^ 6) : E10 h τ hc ∈ geomRing hθ0 :=
  e10_mem (vS_mem hc hθ0 hcθ) (US_mem h hc hθ0 hθc) (C_mem_geomRing hθ0 _)
    (LS_mem τ hc hθ0 hcθ) (DS_mem h τ hc hθ0 hcθ hθc) (XS_mem h hc hθ0 hcθ hθc)

theorem QC_mem (h τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hcθ : ‖c‖ ≤ θ) (hθc : 7 * ‖c‖ ^ 6 ≤ θ ^ 6) : QC h τ hc ∈ geomRing hθ0 :=
  qc_mem (vS_mem hc hθ0 hcθ) (US_mem h hc hθ0 hθc) (LS_mem τ hc hθ0 hcθ)
    (DS_mem h τ hc hθ0 hcθ hθc) (XS_mem h hc hθ0 hcθ hθc)

/-- The seven error series have coefficients tending to zero. -/
theorem nulls (h τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hcθ : ‖c‖ ≤ θ) (hθc : 7 * ‖c‖ ^ 6 ≤ θ ^ 6) :
    StrassmannC.Null (cf (LS τ hc * DS h τ hc ^ 2 - 1)) ∧
      StrassmannC.Null (cf (X * DS h τ hc ^ 2)) ∧
      StrassmannC.Null (cf (X * (X * (Useries h hc * DS h τ hc ^ 2 - 1)))) ∧
      StrassmannC.Null (cf (E10 h τ hc)) ∧ StrassmannC.Null (cf (X * QC h τ hc)) ∧
      StrassmannC.Null (cf (E00 h τ hc + 1)) ∧ StrassmannC.Null (cf (X * (DS h τ hc ^ 3 - 1))) := by
  have hD := DS_mem h τ hc hθ0 hcθ hθc
  have hU := US_mem h hc hθ0 hθc
  have hL := LS_mem τ hc hθ0 hcθ
  refine ⟨null_of_mem_geomRing hθ1 (sub_mem (mul_mem hL (pow_mem hD 2)) (one_mem _)),
    null_X_mul (null_of_mem_geomRing hθ1 (pow_mem hD 2)),
    null_X_mul (null_X_mul (null_of_mem_geomRing hθ1
      (sub_mem (mul_mem hU (pow_mem hD 2)) (one_mem _)))),
    null_of_mem_geomRing hθ1 (E10_mem h τ hc hθ0 hcθ hθc),
    null_X_mul (null_of_mem_geomRing hθ1 (QC_mem h τ hc hθ0 hcθ hθc)),
    null_of_mem_geomRing hθ1 (add_mem (E00_mem h τ hc hθ0 hcθ hθc) (one_mem _)),
    null_X_mul (null_of_mem_geomRing hθ1 (sub_mem (pow_mem hD 3) (one_mem _)))⟩

theorem pSeq_eq_zero (h : ℤ_[7]) (c : C7) (sB sC r : ℚ_[7]) (n : ℕ) (hn : 2 < n) :
    pSeq h c sB sC r n = 0 := by
  simp [pSeq, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega]

theorem pSeq_null (h : ℤ_[7]) (c : C7) (sB sC r : ℚ_[7]) :
    StrassmannC.Null (pSeq h c sB sC r) :=
  null_of_eventually_zero 3 fun n hn => pSeq_eq_zero h c sB sC r n (by omega)

theorem aSeq_null (h τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) (sB sC r : ℚ_[7]) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hcθ : ‖c‖ ≤ θ) (hθc : 7 * ‖c‖ ^ 6 ≤ θ ^ 6) :
    StrassmannC.Null (aSeq h τ hc sB sC r) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := nulls h τ hc hθ0 hθ1 hcθ hθc
  exact null_add (pSeq_null h c sB sC r)
    (null_add (null_add (null_add (null_add (null_add (null_add (null_mul_left _ n1)
      (null_mul_left _ n2)) (null_mul_left _ n3)) (null_mul_left _ n4)) (null_mul_left _ n5))
      (null_mul_left _ n6)) (null_mul_left _ n7))

/-! ## The principal coefficients -/

theorem pSeq_le (h : ℤ_[7]) (c : C7) (sB sC r : ℚ_[7]) (n : ℕ) :
    ‖pSeq h c sB sC r n‖ ≤ Mmax h c sB sC r := by
  rcases Nat.lt_or_ge n 3 with hn | hn
  · interval_cases n <;> simp [pSeq, Mmax]
  · rw [pSeq_eq_zero h c sB sC r n (by omega), norm_zero]
    unfold Mmax
    exact (norm_nonneg _).trans (le_max_right _ _)

theorem pSeq_max (h : ℤ_[7]) (c : C7) (sB sC r : ℚ_[7]) :
    ∃ n ≤ 2, ‖pSeq h c sB sC r n‖ = Mmax h c sB sC r := by
  unfold Mmax
  rcases max_choice (max ‖P0 sB‖ ‖P1 h c r‖) ‖P2 h c sC‖ with h1 | h1
  · rcases max_choice ‖P0 sB‖ ‖P1 h c r‖ with h2 | h2
    · exact ⟨0, by norm_num, by rw [h1, h2]; simp [pSeq]⟩
    · exact ⟨1, by norm_num, by rw [h1, h2]; simp [pSeq]⟩
  · exact ⟨2, le_rfl, by rw [h1]; simp [pSeq]⟩

theorem hasSum_pSeq (h : ℤ_[7]) (c : C7) (sB sC r : ℚ_[7]) (x : C7) :
    HasSum (fun n => pSeq h c sB sC r n * x ^ n) (P0 sB + P1 h c r * x + P2 h c sC * x ^ 2) := by
  have hz : ∀ n ∉ Finset.range 3, pSeq h c sB sC r n * x ^ n = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [pSeq_eq_zero h c sB sC r n (by omega), zero_mul]
  have H : HasSum (fun n => pSeq h c sB sC r n * x ^ n)
      (∑ b ∈ Finset.range 3, pSeq h c sB sC r b * x ^ b) :=
    hasSum_sum_of_ne_finset_zero hz
  have e : ∑ b ∈ Finset.range 3, pSeq h c sB sC r b * x ^ b =
      P0 sB + P1 h c r * x + P2 h c sC * x ^ 2 := by
    simp [Finset.sum_range_succ, pSeq]
  rw [e] at H
  exact H

/-! ## The coefficient estimates -/

/-- **Domination.** Every error coefficient is strictly below the largest principal one. -/
theorem eSeq_lt (h τ : ℤ_[7]) (hh : ‖h‖ < 1) (hh0 : h ≠ 0) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1)
    (hc7 : 1 / 7 < ‖c‖) (sB sC r : ℚ_[7]) (n : ℕ) :
    ‖eSeq h τ hc sB sC r n‖ < Mmax h c sB sC r := by
  have hFB : 1 ≤ ‖P0 sB‖ ∧ ‖ιQ sB‖ ^ 2 ≤ ‖P0 sB‖ := norm_FB_ge sB
  have hP0M : ‖P0 sB‖ ≤ Mmax h c sB sC r := by
    unfold Mmax
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hP1M : ‖P1 h c r‖ ≤ Mmax h c sB sC r := by
    unfold Mmax
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hP2M : ‖P2 h c sC‖ ≤ Mmax h c sB sC r := by
    unfold Mmax
    exact le_max_right _ _
  set M := Mmax h c sB sC r with hM
  have hM0 : 0 < M := zero_lt_one.trans_le (hFB.1.trans hP0M)
  have hhn : ‖ιC h‖ < 1 := by rw [norm_ιC]; exact hh
  have hcn : ‖c‖ < 1 := norm_lt_one_of_seven hc
  have hB : ‖ιQ sB‖ ≤ ‖P0 sB‖ := by
    rcases le_or_gt ‖ιQ sB‖ 1 with h1 | h1
    · exact h1.trans hFB.1
    · exact (le_self_pow₀ h1.le (by norm_num : (2 : ℕ) ≠ 0)).trans hFB.2
  -- the mixed term, by AM-GM
  have hk2 : ‖ιQ sB * ιQ sC * ιC h * c‖ < M := by
    refine lt_of_sq_eq (norm_nonneg _) (norm_nonneg _) hM0 (hFB.2.trans hP0M)
      hP2M (norm_nonneg _) hhn ?_
    simp only [P2, norm_mul, norm_div, norm_pow, C7.norm_two, div_one]
    ring
  -- the `C`-linear term
  have hk5 : ‖ιQ sC * ιC h * c / 2‖ < M := by
    rw [norm_div, C7.norm_two, div_one, norm_mul, norm_mul]
    rcases le_or_gt ‖ιQ sC‖ 1 with hC1 | hC1
    · have hhn' := hhn.le
      calc ‖ιQ sC‖ * ‖ιC h‖ * ‖c‖ ≤ 1 * 1 * ‖c‖ := by gcongr
        _ < 1 := by rw [one_mul, one_mul]; exact hcn
        _ ≤ M := hFB.1.trans hP0M
    · have h7 : 7 ≤ ‖ιQ sC‖ := by
        rw [norm_ιQ] at hC1 ⊢
        exact norm_ge_seven_of_one_lt hC1
      have hc0 : 0 < ‖c‖ := lt_trans (by norm_num) hc7
      have hCc : 1 < ‖ιQ sC‖ * ‖c‖ := by
        have := mul_le_mul_of_nonneg_right h7 hc0.le
        linarith
      have hhp : 0 < ‖ιC h‖ := by rw [norm_ιC]; exact norm_pos_iff.mpr hh0
      have hpos : 0 < ‖ιQ sC‖ * ‖ιC h‖ * ‖c‖ :=
        mul_pos (mul_pos (by linarith) hhp) hc0
      calc ‖ιQ sC‖ * ‖ιC h‖ * ‖c‖ < ‖ιQ sC‖ * ‖ιC h‖ * ‖c‖ * (‖ιQ sC‖ * ‖c‖) :=
            lt_mul_of_one_lt_right hpos hCc
        _ = ‖P2 h c sC‖ := by
            simp only [P2, norm_mul, norm_div, norm_pow, C7.norm_two, div_one]
            ring
        _ ≤ M := hP2M
  have t1 : ‖ιQ sB ^ 2 / 2 * cf (LS τ hc * DS h τ hc ^ 2 - 1) n‖ < M :=
    ultra_mul_lt_of_small (by rw [norm_div, norm_pow, C7.norm_two, div_one]; exact hFB.2.trans hP0M)
      hM0 (small1 hh τ hc n)
  have t2 : ‖ιQ sB * ιQ sC * ιC h * c * cf (X * DS h τ hc ^ 2) n‖ < M :=
    ultra_mul_lt_of_le_one hk2 (norm_cf_le _ n)
  have t3 : ‖P2 h c sC * cf (X * (X * (Useries h hc * DS h τ hc ^ 2 - 1))) n‖ < M :=
    ultra_mul_lt_of_small hP2M hM0 (small3 hh τ hc n)
  have t4 : ‖ιQ sB / 2 * cf (E10 h τ hc) n‖ < M :=
    ultra_mul_lt_of_small (by rw [norm_div, C7.norm_two, div_one]; exact hB.trans hP0M) hM0
      (small4 hh τ hc n)
  have t5 : ‖ιQ sC * ιC h * c / 2 * cf (X * QC h τ hc) n‖ < M :=
    ultra_mul_lt_of_le_one hk5 (norm_cf_le _ n)
  have t6 : ‖1 / 24 * cf (E00 h τ hc + 1) n‖ < M :=
    ultra_mul_lt_of_small (by rw [norm_div, norm_one, C7.norm_24, div_one]; exact hFB.1.trans hP0M)
      hM0 (small6 hh τ hc n)
  have t7 : ‖P1 h c r * cf (X * (DS h τ hc ^ 3 - 1)) n‖ < M :=
    ultra_mul_lt_of_small hP1M hM0 (small7 hh τ hc n)
  rw [eSeq]
  exact ultra_add_lt (ultra_add_lt (ultra_add_lt (ultra_add_lt (ultra_add_lt (ultra_add_lt t1 t2) t3)
    t4) t5) t6) t7

/-! ## The value at a point of the disc -/

/-- At `t` with `‖t‖ < 1`, `∑ aₙ tⁿ = P - r h v D₀³` with `v = c t`, `U = U(c t)`. -/
theorem ev_aSeq (h τ : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) (sB sC r : ℚ_[7]) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hcθ : ‖c‖ ≤ θ) (hθc : 7 * ‖c‖ ^ 6 ≤ θ ^ 6) {tO : O7}
    (ht : ‖(tO : C7)‖ < 1) :
    StrassmannC.ev (aSeq h τ hc sB sC r) (tO : C7) =
      Pfree (c * tO) (evO tO ht (Useries h hc) : C7) (ιC h) (1 + (ιC τ - 1) * (c * tO))
          ((evO tO ht (Useries h hc) : C7) * (1 + (ιC τ - 1) * (c * tO)) - ιC h) (ιQ sB)
          (ιQ sC) -
        ιQ r * ιC h * (c * tO) *
          ((evO tO ht (Useries h hc) : C7) * (1 + (ιC τ - 1) * (c * tO)) - ιC h) ^ 3 := by
  set φ : PowerSeries O7 →+* C7 := O7.subtype.comp (evO tO ht) with hφ
  have hev : ∀ g : PowerSeries O7, StrassmannC.ev (cf g) (tO : C7) = φ g :=
    fun g => (coe_evO_eq_ev g ht).symm
  have hφC : ∀ a : O7, φ (C a) = (a : C7) := fun a => by
    show ((evO tO ht (C a) : O7) : C7) = a
    rw [evO_C]
  have hφX : φ X = tO := by
    show ((evO tO ht X : O7) : C7) = tO
    rw [evO_X]
  have hφv : φ (vS hc) = c * tO := by
    rw [vS, map_mul, hφC, hφX]
    rfl
  have hφh : φ (C (ιZ h)) = ιC h := hφC _
  have hφτ : φ (C (ιZ τ - 1)) = ιC τ - 1 := by
    rw [hφC]
    rfl
  set Ut : C7 := (evO tO ht (Useries h hc) : C7) with hUt
  have hφU : φ (Useries h hc) = Ut := rfl
  have hφL : φ (LS τ hc) = 1 + (ιC τ - 1) * (c * tO) := by
    rw [LS, map_add, map_one, map_mul, hφτ, hφv]
  have hφD : φ (DS h τ hc) = Ut * (1 + (ιC τ - 1) * (c * tO)) - ιC h := by
    rw [DS, map_sub, map_mul, hφU, hφL, hφh]
  have hφXS : φ (XS h hc) = ιC h * (c * tO) * Ut - 1 := by
    rw [XS, map_sub, map_mul, map_mul, hφh, hφv, hφU, map_one]
  have hφE00 : φ (E00 h τ hc) = e00 (c * tO) Ut (ιC h) (1 + (ιC τ - 1) * (c * tO))
      (Ut * (1 + (ιC τ - 1) * (c * tO)) - ιC h) (ιC h * (c * tO) * Ut - 1) := by
    rw [E00, map_e00, hφv, hφU, hφh, hφL, hφD, hφXS]
  have hφE10 : φ (E10 h τ hc) = e10 (c * tO) Ut (ιC h) (1 + (ιC τ - 1) * (c * tO))
      (Ut * (1 + (ιC τ - 1) * (c * tO)) - ιC h) (ιC h * (c * tO) * Ut - 1) := by
    rw [E10, map_e10, hφv, hφU, hφh, hφL, hφD, hφXS]
  have hφQC : φ (QC h τ hc) = qc (c * tO) Ut (1 + (ιC τ - 1) * (c * tO))
      (Ut * (1 + (ιC τ - 1) * (c * tO)) - ιC h) (ιC h * (c * tO) * Ut - 1) := by
    rw [QC, map_qc, hφv, hφU, hφL, hφD, hφXS]
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := nulls h τ hc hθ0 hθ1 hcθ hθc
  have htl : ‖(tO : C7)‖ ≤ 1 := ht.le
  have H1 := (hasSum_ev n1 htl).mul_left (ιQ sB ^ 2 / 2)
  have H2 := (hasSum_ev n2 htl).mul_left (ιQ sB * ιQ sC * ιC h * c)
  have H3 := (hasSum_ev n3 htl).mul_left (P2 h c sC)
  have H4 := (hasSum_ev n4 htl).mul_left (ιQ sB / 2)
  have H5 := (hasSum_ev n5 htl).mul_left (ιQ sC * ιC h * c / 2)
  have H6 := (hasSum_ev n6 htl).mul_left (1 / 24)
  have H7 := (hasSum_ev n7 htl).mul_left (P1 h c r)
  have H := (hasSum_pSeq h c sB sC r (tO : C7)).add
    ((((((H1.add H2).add H3).add H4).add H5).add H6).add H7)
  rw [StrassmannC.ev]
  refine (tsum_congr fun n => ?_).trans (H.tsum_eq.trans ?_)
  · simp only [aSeq, eSeq]
    ring
  · rw [hev, hev, hev, hev, hev, hev, hev]
    simp only [map_sub, map_mul, map_pow, map_one, map_add, hφX, hφL, hφD, hφU, hφE00, hφE10,
      hφQC]
    simp only [Pfree, P0, P1, P2]
    ring

/-! ## Lemma 11.11 -/

/-- **Lemma 11.11, analytic core.** At most two points of the nonunit disc carry a solution of the
first coefficient equation on the principal branch. -/
theorem nonunit_card_le_two (h τ : ℤ_[7]) (hh : ‖h‖ < 1) (hh0 : h ≠ 0) {N M : ℕ}
    (hN : Nat.Coprime 7 N) (hNM : (N : ℤ_[7]) * h = M) (sB sC r : ℚ_[7]) (S : Finset C7)
    (hS : ∀ v ∈ S, v ≠ 0 ∧ 7 * ‖v‖ ^ 6 < 1 ∧ ∃ Xv : C7, ‖1 + Xv‖ < 1 ∧ (-Xv) ^ N = (1 - v) ^ M ∧
      hessDet 1 (-ιC h) (ιC τ) Xv ((1 - v) / v) ≠ 0 ∧
      lam 1 (-ιC h) (ιC τ) (ιQ sB) (ιQ sC) Xv ((1 - v) / v) 1 = ιQ r) :
    S.card ≤ 2 := by
  classical
  rcases S.eq_empty_or_nonempty with hS0 | hne
  · rw [hS0, Finset.card_empty]
    norm_num
  -- the radius `‖c‖`, strictly between the points and `7^{-1/6}`
  obtain ⟨v0, hv0, hmax⟩ := S.exists_max_image (fun v => ‖v‖) hne
  obtain ⟨b, hb0, hb6⟩ := exists_sixth_root (1 / 7 : ℝ) (by norm_num)
  have hv0b : ‖v0‖ < b := by
    have h1 := (hS v0 hv0).2.1
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hb0 (by norm_num : (6 : ℕ) ≠ 0)).mp ?_
    rw [hb6]
    linarith
  have h17b : (1 / 7 : ℝ) < b := by
    refine (pow_lt_pow_iff_left₀ (by norm_num) hb0 (by norm_num : (6 : ℕ) ≠ 0)).mp ?_
    rw [hb6]
    norm_num
  obtain ⟨c, hc1, hc2⟩ := exists_norm_btwn (a := max (1 / 7) ‖v0‖)
    (lt_max_of_lt_left (by norm_num)) (max_lt h17b hv0b)
  have hc6 : 7 * ‖c‖ ^ 6 < 1 := by
    have : ‖c‖ ^ 6 < b ^ 6 := by gcongr
    rw [hb6] at this
    linarith
  have hc7 : 1 / 7 < ‖c‖ := (le_max_left _ _).trans_lt hc1
  have hvc : ∀ v ∈ S, ‖v‖ < ‖c‖ := fun v hv =>
    (hmax v hv).trans_lt ((le_max_right _ _).trans_lt hc1)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hc7
    norm_num at hc7
  -- the decay rate `θ = 7^{1/6} ‖c‖ < 1`
  obtain ⟨θ, hθ0, hθ6⟩ := exists_sixth_root (7 * ‖c‖ ^ 6) (by positivity)
  have hθ1 : θ < 1 := by
    refine (pow_lt_pow_iff_left₀ hθ0 zero_le_one (by norm_num : (6 : ℕ) ≠ 0)).mp ?_
    rw [hθ6, one_pow]
    exact hc6
  have hcθ : ‖c‖ ≤ θ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hθ0 (by norm_num : (6 : ℕ) ≠ 0)).mp ?_
    rw [hθ6]
    nlinarith [pow_nonneg (norm_nonneg c) 6]
  have hθc : 7 * ‖c‖ ^ 6 ≤ θ ^ 6 := hθ6.ge
  -- Strassmann on the rescaled points `t = v / c`
  have hinj : Function.Injective fun v : C7 => v / c := fun v w hvw => (div_left_inj' hc0).mp hvw
  rw [← Finset.card_image_of_injective S hinj]
  refine card_zeros_le_of_principal (a := aSeq h τ hc6 sB sC r) (p := pSeq h c sB sC r)
    (e := eSeq h τ hc6 sB sC r) (fun n => rfl) 2 (pSeq_eq_zero h c sB sC r)
    (pSeq_max h c sB sC r) (pSeq_le h c sB sC r) (eSeq_lt h τ hh hh0 hc6 hc7 sB sC r)
    (aSeq_null h τ hc6 sB sC r hθ0 hθ1 hcθ hθc) _ ?_
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  show ‖v / c‖ ≤ 1 ∧ StrassmannC.ev (aSeq h τ hc6 sB sC r) (v / c) = 0
  obtain ⟨hv0', -, Xv, hX1, hXN, hdet, hlam⟩ := hS v hv
  have hvc' := hvc v hv
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have htn : ‖v / c‖ < 1 := by
    rw [norm_div, div_lt_one hcpos]
    exact hvc'
  refine ⟨htn.le, ?_⟩
  obtain ⟨tO, htO⟩ : ∃ tO : O7, (tO : C7) = v / c := ⟨⟨v / c, mem_O7.mpr htn.le⟩, rfl⟩
  have ht : ‖(tO : C7)‖ < 1 := by rw [htO]; exact htn
  have hct : c * (tO : C7) = v := by
    rw [htO]
    field_simp
  -- the principal branch: `1 + X = h v U(v)`
  have hvn : ‖-v‖ < 1 := by
    rw [norm_neg]
    exact hvc'.trans (norm_lt_one_of_seven hc6)
  obtain ⟨ξ, hξv⟩ : ∃ ξ : O7, (ξ : C7) = -v := ⟨⟨-v, mem_O7.mpr hvn.le⟩, rfl⟩
  have hξ : ‖(ξ : C7)‖ < 1 := by rw [hξv]; exact hvn
  have hbr := eq_br h hξ hN hNM (u := -Xv)
    (by rw [show -Xv - 1 = -(1 + Xv) by ring, norm_neg]; exact hX1)
    (by rw [hXN, hξv, sub_eq_add_neg])
  have e1 := one_sub_br h hξ
  rw [← hbr, hξv, neg_neg] at e1
  have hXv : Xv = ιC h * v * StrassmannC.ev (fun n => ιQ (uCoeff h n)) v - 1 := by
    have e2 : ιC h = ιQ (h : ℚ_[7]) := rfl
    rw [e2]
    linear_combination e1
  -- the series at `t = v / c` is the first coefficient equation
  have hev := ev_aSeq h τ hc6 sB sC r hθ0 hθ1 hcθ hθc ht
  have hUt : ((evO tO ht (Useries h hc6) : O7) : C7) =
      StrassmannC.ev (fun n => ιQ (uCoeff h n)) v := by
    rw [coe_evO_Useries, hct]
  rw [← htO, hev, hUt, hct]
  have hhC : ιC h ≠ 0 := by
    intro h0
    apply hh0
    rw [← norm_eq_zero, ← norm_ιC, h0, norm_zero]
  rw [hXv] at hdet hlam
  exact first_eq v _ (ιC h) (ιC τ) _ _ (ιQ sB) (ιQ sC) (ιQ r) hv0' hhC rfl rfl hdet hlam

end NahmDR.Lemma11
