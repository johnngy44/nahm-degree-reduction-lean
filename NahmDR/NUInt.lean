import NahmDR.UPlace

/-!
# No nonunit place beside a unit place when the shifts are integral

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma
`canx:tau:lem:NU` (`v₇(h) > 0`, `τ ∈ ℤ₇`), in the case where both shifts `B, C` are
`7`-integral. (`UPlace.no_nonunit_of_unit_place` treats the case of a shift pole.)

**At a unit place** the coefficients of `λ₁` are `7`-integral, so `‖r‖ ≤ 1` (`UPlace.upoint_psi1_le`
with `M = 1`).

**At a nonunit place** `24 P = U²L³(12B² - 1) + hQ` (`Excl7.pfree_split`) and the first
equation `P = r h v D₀³`. With `B, C, r` integral, `hQ` and `r h v D₀³` are small, while
`12B² - 1` is a unit (`Chart1.norm_twelve_sq_sub_one`: `‖12B² - 1‖ = max(1, ‖B‖²)` for
`B ∈ ℚ₇`, since `3` is not a square modulo `7`). So the first equation fails (`nonunit_point_absurd_int`), and
`no_nonunit_of_int_bounds` is `Excl7.no_nonunit_of_shift_bounds` with this ending.
-/

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Depth11 NahmDR.Shift11
  NahmDR.Chart1 NahmDR.Thm1114 NahmDR.Ncap NahmDR.Units7 NahmDR.Excl7

namespace NahmDR.NUInt

/-! ## The point -/

/-- With integral shifts `Q` is integral. -/
theorem norm_Qbr_le_one {v U h L B C : C7} (hv : ‖v‖ ≤ 1) (hU : ‖U‖ ≤ 1) (hh : ‖h‖ ≤ 1)
    (hL : ‖L‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hC : ‖C‖ ≤ 1) : ‖Qbr v U h L B C‖ ≤ 1 := by
  have mv : v ∈ O7 := mem_O7.mpr hv
  have mU : U ∈ O7 := mem_O7.mpr hU
  have mh : h ∈ O7 := mem_O7.mpr hh
  have mL : L ∈ O7 := mem_O7.mpr hL
  have mB : B ∈ O7 := mem_O7.mpr hB
  have mC : C ∈ O7 := mem_O7.mpr hC
  have m2 : (2 : C7) ∈ O7 := mem_O7.mpr C7.norm_two.le
  have m12 : (12 : C7) ∈ O7 := mem_O7.mpr C7.norm_twelve.le
  have m24 : (24 : C7) ∈ O7 := mem_O7.mpr C7.norm_24.le
  have mD : U * L - h ∈ O7 := sub_mem (mul_mem mU mL) mh
  have mX : h * v * U - 1 ∈ O7 := sub_mem (mul_mem (mul_mem mh mv) mU) (one_mem O7)
  unfold Qbr
  exact mem_O7.mp (add_mem (add_mem (add_mem (add_mem (add_mem
    (mul_mem (mul_mem m12 (pow_mem mB 2))
      (neg_mem (mul_mem mL (sub_mem (mul_mem (mul_mem m2 mU) mL) mh))))
    (mul_mem (mul_mem m24 (mul_mem mB mC)) (mul_mem mv (pow_mem mD 2))))
    (mul_mem (mul_mem m12 (pow_mem mC 2)) (mul_mem (mul_mem (pow_mem mv 2) mU) (pow_mem mD 2))))
    (mul_mem (mul_mem m12 mB) (mul_mem mD (add_mem (mul_mem (neg_mem mX) mL)
      (mul_mem (sub_mem (one_mem O7) mv) (sub_mem mD mU))))))
    (mul_mem (mul_mem m12 mC) (mul_mem mv (qc_mem mv mU mL mD mX))))
    (E00h_mem mv mU mh mL))

/-- **The first equation fails at a nonunit point** when `B, C, r` are integral and
`12B² - 1` is a unit. -/
theorem nonunit_point_absurd_int {h v U τ B C r : C7} (hh : ‖h‖ < 1) (hv : ‖v‖ < 1)
    (hU : ‖U‖ = 1) (hτ : ‖τ‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hC : ‖C‖ ≤ 1) (hr : ‖r‖ ≤ 1)
    (hB12 : ‖12 * B ^ 2 - 1‖ = 1)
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
  have e : (12 * B ^ 2 - 1) * (U ^ 2 * L ^ 3) =
      -(h * Qbr v U h L B C) + 24 * r * h * v * (U * L - h) ^ 3 := by
    linear_combination (-1 : C7) * key + 24 * heq
  have hlhs : ‖(12 * B ^ 2 - 1) * (U ^ 2 * L ^ 3)‖ = 1 := by
    rw [norm_mul, hB12, one_mul]
    simp only [norm_mul, norm_pow, hU, hL, one_pow, one_mul]
  have r2 : ‖-(h * Qbr v U h L B C)‖ < 1 := by
    rw [norm_neg, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (norm_Qbr_le_one hv.le hU.le hh.le hL.le hB hC)).trans_lt hh
  have r3 : ‖24 * r * h * v * (U * L - h) ^ 3‖ < 1 := by
    simp only [norm_mul, norm_pow]
    rw [C7.norm_24, one_mul]
    have hD3 : ‖U * L - h‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) hD
    have h1 : ‖v‖ * ‖U * L - h‖ ^ 3 ≤ 1 := mul_le_one₀ hv.le (by positivity) hD3
    calc ‖r‖ * ‖h‖ * ‖v‖ * ‖U * L - h‖ ^ 3 = (‖r‖ * ‖h‖) * (‖v‖ * ‖U * L - h‖ ^ 3) := by ring
      _ ≤ (‖r‖ * ‖h‖) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ‖r‖ * ‖h‖ := mul_one _
      _ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hh
  have hrhs := ultra_add_lt r2 r3
  rw [← e, hlhs] at hrhs
  exact lt_irrefl _ hrhs

/-! ## Globally -/

variable {K : Type*} [Field K] [CharZero K]

/-- **No nonunit embedding when `B, C, r` are integral.** The proof is that of
`Excl7.no_nonunit_of_shift_bounds` up to its last step. -/
theorem no_nonunit_of_int_bounds {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s)
    (hM0 : Nat.Coprime 7 M0) (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hd : 0 < d)
    (hτ1 : n ≠ d) (hτh : n * N ^ 2 ≠ M ^ 2 * d) (hq τq Bq Cq rq : ℚ)
    (h τ : ℤ_[7]) (hh : (h : ℚ_[7]) = (hq : ℚ_[7])) (hτ : (τ : ℚ_[7]) = (τq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * h = M) {x y X : K}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hB : ‖(Bq : ℚ_[7])‖ ≤ 1) (hC : ‖(Cq : ℚ_[7])‖ ≤ 1) (hr : ‖(rq : ℚ_[7])‖ ≤ 1)
    (σ : K →ₐ[ℚ] PadicAlgCl 7) :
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
  have hB12 : ‖12 * ιQ (Bq : ℚ_[7]) ^ 2 - 1‖ = 1 := by
    rw [Chart1.norm_twelve_sq_sub_one, norm_ιQ]
    exact max_eq_left (pow_le_one₀ (norm_nonneg _) hB)
  exact nonunit_point_absurd_int hhlt hvlt hUn hτn (by rw [norm_ιQ]; exact hB)
    (by rw [norm_ιQ]; exact hC) (by rw [norm_ιQ]; exact hr) hB12 heq


/-- **No nonunit place beside a unit place, integral shifts.** -/
theorem no_nonunit_of_unit_place_int {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s)
    (hM0 : Nat.Coprime 7 M0) (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hd : 0 < d)
    (hτ1 : n ≠ d) (hτh : n * N ^ 2 ≠ M ^ 2 * d) (hq τq Bq Cq rq : ℚ)
    (h τ : ℤ_[7]) (hh : (h : ℚ_[7]) = (hq : ℚ_[7])) (hτ : (τ : ℚ_[7]) = (τq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * h = M) {x y X : K}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hB : ‖(Bq : ℚ_[7])‖ ≤ 1) (hC : ‖(Cq : ℚ_[7])‖ ≤ 1)
    (σU : K →ₐ[ℚ] PadicAlgCl 7) (hUx : ‖emb σU x‖ = 1) (hUy : ‖emb σU y‖ = 1)
    (hU1x : ‖emb σU (1 - x)‖ = 1) (hU1y : ‖emb σU (1 - y)‖ = 1)
    (hUD : ‖emb σU (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1)
    (σ : K →ₐ[ℚ] PadicAlgCl 7) : ¬ ‖1 + ιA (σ X)‖ < 1 := by
  -- facts in `K`
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hXx : X * (1 - x) = x := by
    rw [hX]
    exact div_mul_cancel₀ x h1x
  -- the letters at the `U` place
  have nX : ‖emb σU X‖ = 1 := by
    have e := congrArg (fun z => ‖emb σU z‖) hXx
    simp only [map_mul, norm_mul, hU1x, hUx, mul_one] at e
    exact e
  have nY : ‖emb σU (y / (1 - y))‖ = 1 := by
    rw [map_div₀, norm_div, hUy, hU1y, div_one]
  -- the parameters
  have hιh : ιC h = (hq : C7) := by
    show ιQ (h : ℚ_[7]) = _
    rw [hh, map_ratCast]
  have hιτ : ιC τ = (τq : C7) := by
    show ιQ (τ : ℚ_[7]) = _
    rw [hτ, map_ratCast]
  have hnh := norm_h_eq hM0 hN hM hNM
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hh' : ‖(hq : C7)‖ < 1 := by
    rw [← hιh, hnh]
    exact rpow7_lt_one hs'
  have hτ' : ‖(τq : C7)‖ ≤ 1 := by
    rw [← hιτ, norm_ιC]
    exact PadicInt.norm_le_one τ
  have nR : ∀ q : ℚ, ‖(q : C7)‖ = ‖(q : ℚ_[7])‖ := fun q => by rw [← map_ratCast ιQ, norm_ιQ]
  -- `D` at the `U` place
  have hDσ : emb σU (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y))) =
      hessDet 1 (-(hq : C7)) (τq : C7) (emb σU X) (emb σU (y / (1 - y))) := by
    rw [map_hessDet (emb σU), map_one (emb σU), map_neg (emb σU), map_ratCast (emb σU),
      map_ratCast (emb σU)]
  have nD : ‖hessDet 1 (-(hq : C7)) (τq : C7) (emb σU X) (emb σU (y / (1 - y)))‖ = 1 := by
    rw [← hDσ]
    exact hUD
  have hD0 : hessDet 1 (-(hq : C7)) (τq : C7) (emb σU X) (emb σU (y / (1 - y))) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at nD
    exact zero_ne_one nD
  -- `‖r‖ ≤ 1`
  have l1 := congrArg (emb σU) hlam
  rw [map_lam (emb σU), map_one (emb σU), map_neg (emb σU), map_ratCast (emb σU),
    map_ratCast (emb σU), map_ratCast (emb σU), map_ratCast (emb σU),
    map_ratCast (emb σU)] at l1
  have hr : ‖(rq : ℚ_[7])‖ ≤ 1 := by
    have hψ := UPlace.upoint_psi1_le (B := (Bq : C7)) (C := (Cq : C7)) nX.le nY.le hh'.le hτ' hD0
      (M := 1) le_rfl (by rw [nR]; exact hB) (by rw [nR]; exact hC)
    rw [Psi, l1, norm_mul, norm_pow, nD, one_pow, one_mul, nR] at hψ
    exact hψ.trans (by norm_num)
  exact no_nonunit_of_int_bounds hs hM0 hN hM hd hτ1 hτh hq τq Bq Cq rq h τ hh hτ hNM hx0 hy0
    hx1 hy1 hX E1 E2 hdet hlam hB hC hr σ

end NahmDR.NUInt
