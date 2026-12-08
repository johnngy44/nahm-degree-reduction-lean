import NahmDR.Units7

/-!
# No nonunit place when `B` carries the largest pole

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), the nonunit half of
the lemmas "If a `T` place exists, neither an `N` place nor a `U` place exists" and "An `N` place
and a `U` place cannot coexist" (`v₇(h) > 0`, `τ ∈ ℤ₇`).

Both lemmas end the same way. The rational data satisfy `v₇(B) < 0`, `C/B` integral and `r/B²`
integral (at a `T` place by the boundary estimate, at a `U` place by the top coefficients of
`λ₂`), and then no nonunit place exists. This file proves that common step.

**The split (`pfree_split`).** On the nonunit chart, with `D₀ = UL - h` and `X = hvU - 1`,

  `24 P = U²L³(12B² - 1) + h Q`,

where `Q` (`Qbr`) is a sum of `B²`, `BC`, `C²`, `B`, `C` and `1` times integer polynomials in
`v, U, h, L`. This uses `e₁₀ = h D₀(-XL + (1 - v)(D₀ - U))` and `e₀₀ = -U²L³ + h E₀₀ʰ`
(`e10_chart`, `e00_chart`).

**At a point (`nonunit_point_absurd`).** If `‖h‖, ‖v‖ < 1`, `‖U‖ = 1`, `‖τ‖ ≤ 1`, `‖B‖ > 1`,
`‖C‖ ≤ ‖B‖` and `‖r‖ ≤ ‖B‖²`, then `P - r h v D₀³ = 0` is impossible: `12B²U²L³` has norm `‖B‖²`
and every other term is smaller (`norm_Qbr_le`). After dividing by `B²` this is the paper's
reduction to `1/2 = 0`.

**The unit `U` (`norm_one_add_X_eq`).** At a nonunit place with `v₇(v) = w > 1/6`, each
seventh-power step of the branch adds one to the valuation (`iter_add`), so `v(1 + X) = s + w`
and `U = (1 + X)/(h v)` is a unit.

**Globally (`no_nonunit_of_shift_bounds`).** Under the signed equations and the hypotheses of
`Units7.nonunit_embeddings_le_two'`, if `‖B‖₇ > 1`, `‖C‖₇ ≤ ‖B‖₇` and `‖r‖₇ ≤ ‖B‖₇²`, no
embedding `K → ℚ̄₇` is nonunit, so `n_N = 0`.
-/

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Depth11 NahmDR.Shift11
  NahmDR.Chart1 NahmDR.Thm1114 NahmDR.Ncap NahmDR.Units7

namespace NahmDR.Excl7

/-! ## The split of `P` -/

section Poly

variable {R : Type*} [CommRing R]

/-- `(e₀₀ + U²L³)/h` on the nonunit chart, an integer polynomial in `v, U, h, L`. -/
def E00h (v U h L : R) : R :=
    3 * L^3 * U^3 * v - 2 * L^3 * U^3 + 3 * L^2 * U^3 * v^2 - 12 * L^2 * U^3 * v + 9 * L^2 * U^3
    - 9 * L^2 * U^2 * h * v + 6 * L^2 * U^2 * h + 3 * L^2 * U - 9 * L * U^3 * v^2
    + 21 * L * U^3 * v - 12 * L * U^3 + 3 * L * U^2 * h^3 * v^2 + 6 * L * U^2 * h^2 * v^2
    - 6 * L * U^2 * h^2 * v - 6 * L * U^2 * h * v^2 + 24 * L * U^2 * h * v - 18 * L * U^2 * h
    - 6 * L * U * h^2 - 6 * L * U * h * v + 6 * L * U * h + 3 * L * h + 5 * U^3 * v^2
    - 10 * U^3 * v + 5 * U^3 - 10 * U^2 * h^2 * v^2 + 10 * U^2 * h^2 * v + 9 * U^2 * h * v^2
    - 21 * U^2 * h * v + 12 * U^2 * h + 2 * U * h^4 * v^2 - 6 * U * h^3 * v^2 + 6 * U * h^3 * v
    + 3 * U * h^2 * v^2 - 12 * U * h^2 * v + 9 * U * h^2 + 10 * U * h * v - 10 * U * h
    - 4 * h^3 * v + 2 * h^3 + 6 * h^2 * v - 6 * h^2

theorem e00_chart (v U h L : R) :
    e00 v U h L (U * L - h) (h * v * U - 1) = -(U ^ 2 * L ^ 3) + h * E00h v U h L := by
  simp only [e00, E00h]
  ring

theorem e10_chart (v U h L : R) :
    e10 v U h L (U * L - h) (h * v * U - 1) =
      h * ((U * L - h) * (-(h * v * U - 1) * L + (1 - v) * ((U * L - h) - U))) := by
  simp only [e10]
  ring

variable {S : Type*} [CommRing S] (f : R →+* S)

theorem map_E00h (v U h L : R) : f (E00h v U h L) = E00h (f v) (f U) (f h) (f L) := by
  simp only [E00h, map_add, map_sub, map_mul, map_pow, map_ofNat]

theorem E00h_mem {T : Subring R} {v U h L : R} (hv : v ∈ T) (hU : U ∈ T) (hh : h ∈ T)
    (hL : L ∈ T) : E00h v U h L ∈ T := by
  have e : E00h v U h L = T.subtype (E00h (⟨v, hv⟩ : T) ⟨U, hU⟩ ⟨h, hh⟩ ⟨L, hL⟩) :=
    (map_E00h T.subtype ⟨v, hv⟩ ⟨U, hU⟩ ⟨h, hh⟩ ⟨L, hL⟩).symm
  rw [e]
  exact Subtype.prop _

end Poly

section Field

variable {F : Type*} [Field F] [CharZero F]

/-- The bracket `Q` of `24 P = U²L³(12B² - 1) + h Q`. -/
def Qbr (v U h L B C : F) : F :=
  12 * B ^ 2 * (-(L * (2 * U * L - h))) + 24 * (B * C) * (v * (U * L - h) ^ 2) +
    12 * C ^ 2 * (v ^ 2 * U * (U * L - h) ^ 2) +
    12 * B * ((U * L - h) * (-(h * v * U - 1) * L + (1 - v) * ((U * L - h) - U))) +
    12 * C * (v * qc v U L (U * L - h) (h * v * U - 1)) + E00h v U h L

/-- **The split.** `24 P = U²L³(12B² - 1) + h Q` on the nonunit chart. -/
theorem pfree_split (v U h L B C : F) :
    24 * Pfree v U h L (U * L - h) B C =
      U ^ 2 * L ^ 3 * (12 * B ^ 2 - 1) + h * Qbr v U h L B C := by
  simp only [Pfree, Qbr]
  rw [e00_chart, e10_chart]
  ring

end Field

/-! ## The estimate at a point -/

theorem ultra_add_le {x y : C7} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) : ‖x + y‖ ≤ M :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem norm_coef_le {k c a : C7} {M : ℝ} (hk : ‖k‖ = 1) (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ M) :
    ‖k * c * a‖ ≤ M := by
  rw [norm_mul (k * c) a, norm_mul k c, hk, one_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans hc

/-- Every term of `Q` is at most `‖B‖²`. -/
theorem norm_Qbr_le {v U h L B C : C7} (hv : ‖v‖ ≤ 1) (hU : ‖U‖ ≤ 1) (hh : ‖h‖ ≤ 1)
    (hL : ‖L‖ ≤ 1) (hB : 1 ≤ ‖B‖) (hC : ‖C‖ ≤ ‖B‖) : ‖Qbr v U h L B C‖ ≤ ‖B‖ ^ 2 := by
  have mv : v ∈ O7 := mem_O7.mpr hv
  have mU : U ∈ O7 := mem_O7.mpr hU
  have mh : h ∈ O7 := mem_O7.mpr hh
  have mL : L ∈ O7 := mem_O7.mpr hL
  have m2 : (2 : C7) ∈ O7 := mem_O7.mpr C7.norm_two.le
  have mD : U * L - h ∈ O7 := sub_mem (mul_mem mU mL) mh
  have mX : h * v * U - 1 ∈ O7 := sub_mem (mul_mem (mul_mem mh mv) mU) (one_mem O7)
  have a1 : ‖-(L * (2 * U * L - h))‖ ≤ 1 :=
    mem_O7.mp (neg_mem (mul_mem mL (sub_mem (mul_mem (mul_mem m2 mU) mL) mh)))
  have a2 : ‖v * (U * L - h) ^ 2‖ ≤ 1 := mem_O7.mp (mul_mem mv (pow_mem mD 2))
  have a3 : ‖v ^ 2 * U * (U * L - h) ^ 2‖ ≤ 1 :=
    mem_O7.mp (mul_mem (mul_mem (pow_mem mv 2) mU) (pow_mem mD 2))
  have a4 : ‖(U * L - h) * (-(h * v * U - 1) * L + (1 - v) * ((U * L - h) - U))‖ ≤ 1 :=
    mem_O7.mp (mul_mem mD (add_mem (mul_mem (neg_mem mX) mL)
      (mul_mem (sub_mem (one_mem O7) mv) (sub_mem mD mU))))
  have a5 : ‖v * qc v U L (U * L - h) (h * v * U - 1)‖ ≤ 1 :=
    mem_O7.mp (mul_mem mv (qc_mem mv mU mL mD mX))
  have a6 : ‖E00h v U h L‖ ≤ 1 := mem_O7.mp (E00h_mem mv mU mh mL)
  have hB0 : (0 : ℝ) ≤ ‖B‖ := norm_nonneg _
  have hB1 : ‖B‖ ≤ ‖B‖ ^ 2 := by nlinarith [mul_nonneg hB0 (sub_nonneg.mpr hB)]
  have hC1 : ‖C‖ ≤ ‖B‖ ^ 2 := hC.trans hB1
  have hBB : ‖B‖ * ‖C‖ ≤ ‖B‖ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hC hB0]
  have hCC : ‖C‖ ^ 2 ≤ ‖B‖ ^ 2 := by nlinarith [mul_le_mul hC hC (norm_nonneg C) hB0]
  have hone : (1 : ℝ) ≤ ‖B‖ ^ 2 := one_le_pow₀ hB
  have t1 : ‖12 * B ^ 2 * (-(L * (2 * U * L - h)))‖ ≤ ‖B‖ ^ 2 :=
    norm_coef_le C7.norm_twelve a1 (norm_pow B 2).le
  have t2 : ‖24 * (B * C) * (v * (U * L - h) ^ 2)‖ ≤ ‖B‖ ^ 2 :=
    norm_coef_le C7.norm_24 a2 ((norm_mul B C).le.trans hBB)
  have t3 : ‖12 * C ^ 2 * (v ^ 2 * U * (U * L - h) ^ 2)‖ ≤ ‖B‖ ^ 2 :=
    norm_coef_le C7.norm_twelve a3 ((norm_pow C 2).le.trans hCC)
  have t4 : ‖12 * B * ((U * L - h) * (-(h * v * U - 1) * L + (1 - v) * ((U * L - h) - U)))‖ ≤
      ‖B‖ ^ 2 :=
    norm_coef_le C7.norm_twelve a4 hB1
  have t5 : ‖12 * C * (v * qc v U L (U * L - h) (h * v * U - 1))‖ ≤ ‖B‖ ^ 2 :=
    norm_coef_le C7.norm_twelve a5 hC1
  have t6 : ‖E00h v U h L‖ ≤ ‖B‖ ^ 2 := a6.trans hone
  unfold Qbr
  exact ultra_add_le (ultra_add_le (ultra_add_le (ultra_add_le (ultra_add_le t1 t2) t3) t4) t5)
    t6

/-- **The first equation fails at a nonunit point** when `B` has a pole, `C/B` and `r/B²` are
integral and `U` is a unit. -/
theorem nonunit_point_absurd {h v U τ B C r : C7} (hh : ‖h‖ < 1) (hv : ‖v‖ < 1) (hU : ‖U‖ = 1)
    (hτ : ‖τ‖ ≤ 1) (hB : 1 < ‖B‖) (hC : ‖C‖ ≤ ‖B‖) (hr : ‖r‖ ≤ ‖B‖ ^ 2)
    (heq : Pfree v U h (1 + (τ - 1) * v) (U * (1 + (τ - 1) * v) - h) B C -
      r * h * v * (U * (1 + (τ - 1) * v) - h) ^ 3 = 0) : False := by
  obtain ⟨L, hLdef⟩ : ∃ L : C7, L = 1 + (τ - 1) * v := ⟨_, rfl⟩
  rw [← hLdef] at heq
  have hτ1 : ‖τ - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact ultra_add_le hτ (le_of_eq (by rw [norm_neg, norm_one]))
  have hy : ‖(τ - 1) * v‖ < 1 := by
    rw [norm_mul]
    calc ‖τ - 1‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hτ1 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hv
  have hne : ‖(1 : C7)‖ ≠ ‖(τ - 1) * v‖ := by
    rw [norm_one]
    exact hy.ne'
  have hL : ‖L‖ = 1 := by
    rw [hLdef, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one,
      max_eq_left hy.le]
  have hD : ‖U * L - h‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine ultra_add_le (le_of_eq ?_) (by rw [norm_neg]; exact hh.le)
    rw [norm_mul, hU, hL, one_mul]
  have key := pfree_split v U h L B C
  have e : 12 * B ^ 2 * (U ^ 2 * L ^ 3) =
      U ^ 2 * L ^ 3 + -(h * Qbr v U h L B C) + 24 * r * h * v * (U * L - h) ^ 3 := by
    linear_combination (-1 : C7) * key + 24 * heq
  have hB2 : 0 < ‖B‖ ^ 2 := pow_pos (by linarith) 2
  have hlhs : ‖12 * B ^ 2 * (U ^ 2 * L ^ 3)‖ = ‖B‖ ^ 2 := by
    simp only [norm_mul, norm_pow]
    rw [C7.norm_twelve, hU, hL]
    ring
  have r1 : ‖U ^ 2 * L ^ 3‖ < ‖B‖ ^ 2 := by
    simp only [norm_mul, norm_pow, hU, hL, one_pow, one_mul]
    exact one_lt_pow₀ hB two_ne_zero
  have r2 : ‖-(h * Qbr v U h L B C)‖ < ‖B‖ ^ 2 := by
    rw [norm_neg, norm_mul]
    have hQ := norm_Qbr_le hv.le hU.le hh.le hL.le hB.le hC
    calc ‖h‖ * ‖Qbr v U h L B C‖ ≤ ‖h‖ * ‖B‖ ^ 2 := mul_le_mul_of_nonneg_left hQ (norm_nonneg _)
      _ < 1 * ‖B‖ ^ 2 := mul_lt_mul_of_pos_right hh hB2
      _ = ‖B‖ ^ 2 := one_mul _
  have r3 : ‖24 * r * h * v * (U * L - h) ^ 3‖ < ‖B‖ ^ 2 := by
    simp only [norm_mul, norm_pow]
    rw [C7.norm_24, one_mul]
    have hD3 : ‖U * L - h‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) hD
    have h1 : ‖v‖ * ‖U * L - h‖ ^ 3 ≤ 1 := mul_le_one₀ hv.le (by positivity) hD3
    calc ‖r‖ * ‖h‖ * ‖v‖ * ‖U * L - h‖ ^ 3 = (‖r‖ * ‖h‖) * (‖v‖ * ‖U * L - h‖ ^ 3) := by ring
      _ ≤ (‖r‖ * ‖h‖) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ‖r‖ * ‖h‖ := mul_one _
      _ ≤ ‖B‖ ^ 2 * ‖h‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      _ < ‖B‖ ^ 2 * 1 := mul_lt_mul_of_pos_left hh hB2
      _ = ‖B‖ ^ 2 := mul_one _
  have hrhs : ‖U ^ 2 * L ^ 3 + -(h * Qbr v U h L B C) + 24 * r * h * v * (U * L - h) ^ 3‖ <
      ‖B‖ ^ 2 :=
    ultra_add_lt (ultra_add_lt r1 r2) r3
  rw [← e, hlhs] at hrhs
  exact lt_irrefl _ hrhs

/-! ## `U` is a unit at a nonunit place -/

/-- At a nonunit place with `v₇(v) = w > 1/6`, `v(1 + X) = s + w`. -/
theorem norm_one_add_X_eq {s M0 N : ℕ} (hM0 : Nat.Coprime 7 M0) (hN : Nat.Coprime 7 N)
    {v X : C7} {w : ℝ} (hvw : ‖v‖ = (7 : ℝ) ^ (-w)) (hw6 : 1 / 6 < w) (hX1 : ‖1 + X‖ < 1)
    (hbr : (-X) ^ N = (1 - v) ^ (7 ^ s * M0)) : ‖1 + X‖ = (7 : ℝ) ^ (-((s : ℝ) + w)) := by
  -- the unit `h₀ = M₀/N`
  have hNn : ‖(N : ℤ_[7])‖ = 1 := by
    rw [← norm_ιC, map_natCast]
    exact C7.norm_natCast_eq_one hN
  have hMn : ‖(M0 : ℤ_[7])‖ = 1 := by
    rw [← norm_ιC, map_natCast]
    exact C7.norm_natCast_eq_one hM0
  obtain ⟨uN, huN⟩ : IsUnit (N : ℤ_[7]) := PadicInt.isUnit_iff.mpr hNn
  obtain ⟨h0, hNh0⟩ : ∃ h0 : ℤ_[7], (N : ℤ_[7]) * h0 = M0 :=
    ⟨↑uN⁻¹ * (M0 : ℤ_[7]), by rw [← huN, Units.mul_inv_cancel_left]⟩
  have hh0 : ‖h0‖ = 1 := by
    have := congrArg norm hNh0
    rwa [norm_mul, hNn, hMn, one_mul] at this
  -- the branch `ξ = (1 - v)^{h₀}`
  have hv1 : ‖v‖ < 1 := by
    rw [hvw]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨ξin, hξin⟩ : ∃ ξin : O7, (ξin : C7) = -v :=
    ⟨⟨-v, mem_O7.mpr (by rw [norm_neg]; exact hv1.le)⟩, rfl⟩
  have hξ : ‖(ξin : C7)‖ < 1 := by rw [hξin, norm_neg]; exact hv1
  set ξ : C7 := ((br h0 hξ : O7) : C7) with hξdef
  have hξ1 : ‖ξ - 1‖ = ‖v‖ := by rw [hξdef, norm_br_sub_one_eq h0 hh0 hξ, hξin, norm_neg]
  have hξN : ξ ^ N = (1 - v) ^ M0 := by
    have := congrArg (fun z : O7 => (z : C7)) (br_pow h0 hξ hNh0)
    simp only [SubmonoidClass.coe_pow, AddMemClass.coe_add, OneMemClass.coe_one] at this
    rw [hξin, ← sub_eq_add_neg] at this
    exact this
  have hξ1' : ‖ξ - 1‖ < 1 := by rw [hξ1]; exact hv1
  -- `-X = ξ^{7ˢ}`
  have hXξ : -X = ξ ^ 7 ^ s := by
    refine eq_of_pow_eq_pow (C7.norm_natCast_eq_one hN) ?_
      ((norm_pow_sub_one_le hξ1' _).trans_lt hξ1') ?_
    · rw [show -X - 1 = -(1 + X) by ring, norm_neg]
      exact hX1
    · calc (-X) ^ N = (1 - v) ^ (7 ^ s * M0) := hbr
        _ = ((1 - v) ^ M0) ^ 7 ^ s := by rw [← pow_mul, mul_comm]
        _ = (ξ ^ N) ^ 7 ^ s := by rw [hξN]
        _ = (ξ ^ 7 ^ s) ^ N := by rw [← pow_mul, ← pow_mul, mul_comm]
  -- each seventh power adds one to the valuation
  have hj : ‖ξ ^ 7 ^ 0 - 1‖ = (7 : ℝ) ^ (-w) := by rw [pow_zero, pow_one, hξ1, hvw]
  have hit := iter_add hw6 hj s
  rw [zero_add] at hit
  rw [show 1 + X = -(-X - 1) by ring, norm_neg, hXξ, hit, add_comm w (s : ℝ)]

/-! ## No nonunit place -/

variable {K : Type*} [Field K] [CharZero K]

/-- **No nonunit embedding** when `‖B‖₇ > 1`, `‖C‖₇ ≤ ‖B‖₇` and `‖r‖₇ ≤ ‖B‖₇²`. -/
theorem no_nonunit_of_shift_bounds {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s)
    (hM0 : Nat.Coprime 7 M0) (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hd : 0 < d)
    (hτ1 : n ≠ d) (hτh : n * N ^ 2 ≠ M ^ 2 * d) (hq τq Bq Cq rq : ℚ)
    (h τ : ℤ_[7]) (hh : (h : ℚ_[7]) = (hq : ℚ_[7])) (hτ : (τ : ℚ_[7]) = (τq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * h = M) {x y X : K}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hB : 1 < ‖(Bq : ℚ_[7])‖) (hC : ‖(Cq : ℚ_[7])‖ ≤ ‖(Bq : ℚ_[7])‖)
    (hr : ‖(rq : ℚ_[7])‖ ≤ ‖(Bq : ℚ_[7])‖ ^ 2) (σ : K →ₐ[ℚ] PadicAlgCl 7) :
    ¬ ‖1 + ιA (σ X)‖ < 1 := by
  intro hP
  have hP' : ‖1 + emb σ X‖ < 1 := hP
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hN (by decide))
  have hM0' : 0 < M0 := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hM0 (by decide))
  have hMpos : 0 < M := by
    rw [hM]
    exact mul_pos (pow_pos (by norm_num) s) hM0'
  have hrel := rel_of_eqs hN0 hMpos hd hτ1 hτh hx0 hy0 hx1 hy1 hX E1 E2
  have hbr := branch_of_eqs hMpos hx1 hX E1 σ hP' (hrel σ)
  -- facts in `K`
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : X * (1 - x) = x := by
    rw [hX]
    exact div_mul_cancel₀ x h1x
  have h1X : (1 : K) + X ≠ 0 := by
    intro h0
    have e : (1 + X) * (1 - x) = 1 := by linear_combination hXx
    rw [h0, zero_mul] at e
    exact zero_ne_one e
  -- the parameters in `ℂ₇`
  have hιh : ιC h = (hq : C7) := by
    show ιQ (h : ℚ_[7]) = _
    rw [hh, map_ratCast]
  have hιτ : ιC τ = (τq : C7) := by
    show ιQ (τ : ℚ_[7]) = _
    rw [hτ, map_ratCast]
  have hnh := norm_h_eq hM0 hN hM hNM
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hhne : ιC h ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnh
    linarith [rpow7_pos (-(s : ℝ))]
  have hτn : ‖ιC τ‖ ≤ 1 := by
    rw [norm_ιC]
    exact PadicInt.norm_le_one τ
  -- the point `v = σ(1 - y)`
  have hv1 : 1 - emb σ (1 - y) = emb σ y := by
    rw [map_sub (emb σ), map_one (emb σ)]
    ring
  have hv0 : emb σ (1 - y) ≠ 0 := (map_ne_zero (emb σ)).mpr h1y
  have h1Xσ : 1 + emb σ X ≠ 0 := by
    rw [← map_one (emb σ), ← map_add (emb σ)]
    exact (map_ne_zero (emb σ)).mpr h1X
  have hY : (1 - emb σ (1 - y)) / emb σ (1 - y) = emb σ (y / (1 - y)) := by
    rw [hv1, map_div₀ (emb σ)]
  have hdetσ : hessDet 1 (-ιC h) (ιC τ) (emb σ X)
      ((1 - emb σ (1 - y)) / emb σ (1 - y)) ≠ 0 := by
    rw [hY, hιh, hιτ]
    have e := (map_ne_zero (emb σ)).mpr hdet
    rwa [map_hessDet (emb σ), map_one (emb σ), map_neg (emb σ), map_ratCast (emb σ),
      map_ratCast (emb σ)] at e
  have hlamσ : lam 1 (-ιC h) (ιC τ) (ιQ (Bq : ℚ_[7])) (ιQ (Cq : ℚ_[7])) (emb σ X)
      ((1 - emb σ (1 - y)) / emb σ (1 - y)) 1 = ιQ (rq : ℚ_[7]) := by
    rw [hY, hιh, hιτ, map_ratCast ιQ, map_ratCast ιQ, map_ratCast ιQ]
    have e := congrArg (emb σ) hlam
    rwa [map_lam (emb σ), map_one (emb σ), map_neg (emb σ), map_ratCast (emb σ),
      map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ)] at e
  have hbrv : (-emb σ X) ^ N = (1 - emb σ (1 - y)) ^ M := by
    rw [hv1, ← map_neg (emb σ), ← map_pow (emb σ), ← map_pow (emb σ), hbr]
  -- the valuations and Theorem 11.14
  obtain ⟨w, hw⟩ := exists_rpow7 (norm_pos_iff.mpr hv0)
  obtain ⟨u, hu⟩ := exists_rpow7 (norm_pos_iff.mpr h1Xσ)
  have hrelσ : ‖emb σ (1 - y)‖ ^ N = ‖1 + emb σ X‖ ^ M := by
    rw [map_sub (emb σ), map_one (emb σ)]
    exact hrel σ
  have hNw : (N : ℝ) * w = M * u := by
    have e := hrelσ
    rw [hw, hu, rpow7_npow, rpow7_npow] at e
    have := rpow7_inj e
    linarith
  have hvlt : ‖emb σ (1 - y)‖ < 1 := by
    by_contra hge
    push_neg at hge
    have e1 : 1 ≤ ‖emb σ (1 - y)‖ ^ N := one_le_pow₀ hge
    have e2 : ‖1 + emb σ X‖ ^ M < 1 := pow_lt_one₀ (norm_nonneg _) hP' hMpos.ne'
    linarith
  have hw0 : 0 < w := by
    by_contra hw'
    push_neg at hw'
    have e1 : (1 : ℝ) ≤ 7 ^ (-w) := Real.one_le_rpow (by norm_num) (by linarith)
    rw [hw] at hvlt
    linarith
  have hw6 := w_gt_sixth hs hM0 hN hM h τ hNM (Bq : ℚ_[7]) (Cq : ℚ_[7]) (rq : ℚ_[7]) hv0 hw hu
    hw0 hP' hbrv hNw hdetσ hlamσ
  -- `v(1 + X) = s + w`, so `U = (1 + X)/(h v)` is a unit
  have hbrv' : (-emb σ X) ^ N = (1 - emb σ (1 - y)) ^ (7 ^ s * M0) := by
    rw [← hM]
    exact hbrv
  have hXn := norm_one_add_X_eq hM0 hN hw hw6 hP' hbrv'
  obtain ⟨U, hUdef⟩ : ∃ U : C7, U = (1 + emb σ X) / (ιC h * emb σ (1 - y)) := ⟨_, rfl⟩
  have hXU : emb σ X = ιC h * emb σ (1 - y) * U - 1 := by
    have := (eq_div_iff (mul_ne_zero hhne hv0)).mp hUdef
    linear_combination (-1 : C7) * this
  have hUn : ‖U‖ = 1 := by
    have e1 : ‖ιC h * emb σ (1 - y) * U‖ = ‖1 + emb σ X‖ := by
      rw [hXU]
      congr 1
      ring
    rw [norm_mul, norm_mul, hnh, hw, hXn, rpow7_mul] at e1
    exact mul_left_cancel₀ (rpow7_pos _).ne' (e1.trans (mul_one _).symm)
  -- the first equation at the point, and the contradiction
  rw [hXU] at hdetσ hlamσ
  have heq := first_eq (emb σ (1 - y)) U (ιC h) (ιC τ) (1 + (ιC τ - 1) * emb σ (1 - y))
    (U * (1 + (ιC τ - 1) * emb σ (1 - y)) - ιC h) (ιQ (Bq : ℚ_[7])) (ιQ (Cq : ℚ_[7]))
    (ιQ (rq : ℚ_[7])) hv0 hhne rfl rfl hdetσ hlamσ
  have hhlt : ‖ιC h‖ < 1 := by
    rw [hnh]
    exact rpow7_lt_one hs'
  exact nonunit_point_absurd hhlt hvlt hUn hτn (by rw [norm_ιQ]; exact hB)
    (by rw [norm_ιQ, norm_ιQ]; exact hC) (by rw [norm_ιQ, norm_ιQ]; exact hr) heq

end NahmDR.Excl7
