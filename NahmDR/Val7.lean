import NahmDR.Cubic22
import NahmDR.Chart1

/-!
# Valuations in `ℂ₇` and seventh powers of principal units

Tools for the zero-cubic shift-pole residues ("A complete classification of modular Nahm sums of
rank two", arXiv:2611.12868, Section 24), where the places can be ramified to any order and the
valuations are arbitrary real numbers.

* `val x = -log₇ ‖x‖` is the valuation with `v(7) = 1` (and `val 0 = 0`). `VGe c x` and
  `VGt c x` say `c ≤ v(x)` and `c < v(x)`, and allow `x = 0`. A term of larger valuation does
  not change the valuation of a sum (`val_add_of_gt`). A nonzero rational number has an integral
  valuation (`val_rat`).
* Seventh powers (Section 24.4). For a principal unit `u ≠ 1` with `θ = v(u - 1)`:
  `v(u⁷ - 1) = 7θ` if `θ < 1/6` (`pow7_low`), `v(u⁷ - 1) = θ + 1` if `θ > 1/6` (`pow7_high`),
  and `v(u⁷ - 1) ≥ 7/6` at the tie `θ = 1/6` (`pow7_tie`). Iterated (`pow7_iter`): if
  `7^i θ < 1/6` for `i < j` and `7^j θ > 1/6`, then `v(u^{7^{j+n}} - 1) = 7^j θ + n`. If no
  `7^i θ` is `1/6`, such a `j` exists (`exists_cross`).
* Expansions of integer powers: `zpow_unit` (`‖(1 + δ)^N - 1‖ = ‖δ‖` for `N` prime to `7`),
  `pow_lin` (`(1 + u)^{7^j N} = 1 + 7^j N u + O(7^j u²)` for `‖u‖ ≤ 1/7`), `binom_zpow2` (second
  order), and `pu_of_pow7` (a seventh root of a principal unit in the unit disc is a principal
  unit).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.FlatExtra NahmDR.ProdExtra NahmDR.Gauss7

open NahmDR.Cubic22 (i_add i_neg i_sub i_mul i_pow i_one n2 n3)

namespace NahmDR.Val7

/-! ## The valuation -/

/-- The valuation of `ℂ₇` with `v(7) = 1`: `v(x) = -log₇ ‖x‖` (and `v(0) = 0`). -/
def val (x : C7) : ℝ := -Real.logb 7 ‖x‖

theorem val_mul {x y : C7} (hx : x ≠ 0) (hy : y ≠ 0) : val (x * y) = val x + val y := by
  unfold val
  rw [norm_mul, Real.logb_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]
  ring

theorem val_inv (x : C7) : val x⁻¹ = -val x := by
  unfold val
  rw [norm_inv, Real.logb_inv]

theorem val_div {x y : C7} (hx : x ≠ 0) (hy : y ≠ 0) : val (x / y) = val x - val y := by
  rw [div_eq_mul_inv, val_mul hx (inv_ne_zero hy), val_inv]
  ring

theorem val_pow (x : C7) (n : ℕ) : val (x ^ n) = (n : ℝ) * val x := by
  unfold val
  rw [norm_pow, Real.logb_pow]
  ring

theorem val_pow7 (x : C7) : val (x ^ 7) = 7 * val x := by
  have h := val_pow x 7
  have e : ((7 : ℕ) : ℝ) = 7 := by norm_num
  rw [e] at h
  exact h

theorem val_sq (x : C7) : val (x ^ 2) = 2 * val x := by
  have h := val_pow x 2
  have e : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [e] at h
  exact h

theorem val_zpow (x : C7) (n : ℤ) : val (x ^ n) = (n : ℝ) * val x := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have e : (((m : ℤ) : ℝ)) = (m : ℝ) := Int.cast_natCast m
    rw [zpow_natCast, val_pow, e]
  · have e : (((-(m : ℤ) : ℤ)) : ℝ) = -(m : ℝ) := by
      rw [Int.cast_neg, Int.cast_natCast]
    rw [zpow_neg, zpow_natCast, val_inv, val_pow, e]
    ring

theorem val_neg (x : C7) : val (-x) = val x := by
  unfold val
  rw [norm_neg]

theorem val_one : val 1 = 0 := by
  unfold val
  rw [norm_one, Real.logb_one, neg_zero]

theorem val_seven : val 7 = 1 := by
  unfold val
  rw [C7.norm_seven, Real.logb_inv, neg_neg]
  exact Real.logb_self_eq_one (by norm_num)

theorem seven_ne_zero : (7 : C7) ≠ 0 := by
  intro h
  have h7 := C7.norm_seven
  rw [h, norm_zero] at h7
  have : (0 : ℝ) < 7⁻¹ := by norm_num
  rw [← h7] at this
  exact lt_irrefl _ this

theorem val_unit {x : C7} (h : ‖x‖ = 1) : val x = 0 := by
  unfold val
  rw [h, Real.logb_one, neg_zero]

theorem ne_zero_of_unit {x : C7} (h : ‖x‖ = 1) : x ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at h
  exact zero_ne_one h

theorem val_lt_val {x y : C7} (hx : x ≠ 0) (hy : y ≠ 0) : val x < val y ↔ ‖y‖ < ‖x‖ := by
  unfold val
  rw [neg_lt_neg_iff]
  exact Real.logb_lt_logb_iff (by norm_num) (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)

theorem val_le_val {x y : C7} (hx : x ≠ 0) (hy : y ≠ 0) : val x ≤ val y ↔ ‖y‖ ≤ ‖x‖ := by
  unfold val
  rw [neg_le_neg_iff]
  exact Real.logb_le_logb (by norm_num) (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)

theorem val_eq_of_norm_eq {x y : C7} (h : ‖x‖ = ‖y‖) : val x = val y := by
  unfold val
  rw [h]

theorem norm_eq_of_val_eq {x y : C7} (hx : x ≠ 0) (hy : y ≠ 0) (h : val x = val y) :
    ‖x‖ = ‖y‖ :=
  le_antisymm ((val_le_val hy hx).mp h.ge) ((val_le_val hx hy).mp h.le)

theorem val_pos {x : C7} (hx : x ≠ 0) : 0 < val x ↔ ‖x‖ < 1 := by
  have h := val_lt_val (x := 1) (y := x) one_ne_zero hx
  rw [val_one, norm_one] at h
  exact h

theorem val_nonneg {x : C7} (hx : x ≠ 0) : 0 ≤ val x ↔ ‖x‖ ≤ 1 := by
  have h := val_le_val (x := 1) (y := x) one_ne_zero hx
  rw [val_one, norm_one] at h
  exact h

theorem one_le_val {x : C7} (hx : x ≠ 0) : 1 ≤ val x ↔ ‖x‖ ≤ 7⁻¹ := by
  have h := val_le_val (x := 7) (y := x) seven_ne_zero hx
  rw [val_seven, C7.norm_seven] at h
  exact h

/-- The valuation of a sum is at least the smaller valuation. -/
theorem val_add_ge {x y : C7} (hx : x ≠ 0) (hy : y ≠ 0) (hs : x + y ≠ 0) :
    min (val x) (val y) ≤ val (x + y) := by
  rcases le_total ‖x‖ ‖y‖ with h | h
  · have h2 : ‖x + y‖ ≤ ‖y‖ := nle_add h le_rfl
    exact (min_le_right _ _).trans ((val_le_val hy hs).mpr h2)
  · have h2 : ‖x + y‖ ≤ ‖x‖ := nle_add le_rfl h
    exact (min_le_left _ _).trans ((val_le_val hx hs).mpr h2)

/-! ## Lower bounds that allow zero -/

/-- `c ≤ v(x)`, where `x = 0` is allowed. -/
def VGe (c : ℝ) (x : C7) : Prop := x = 0 ∨ c ≤ val x

/-- `c < v(x)`, where `x = 0` is allowed. -/
def VGt (c : ℝ) (x : C7) : Prop := x = 0 ∨ c < val x

theorem vge_zero (c : ℝ) : VGe c 0 := Or.inl rfl

theorem vgt_zero (c : ℝ) : VGt c 0 := Or.inl rfl

theorem vge_of_val {c : ℝ} {x : C7} (h : c ≤ val x) : VGe c x := Or.inr h

theorem vgt_of_val {c : ℝ} {x : C7} (h : c < val x) : VGt c x := Or.inr h

theorem VGe.val_ge {c : ℝ} {x : C7} (h : VGe c x) (hx : x ≠ 0) : c ≤ val x := h.resolve_left hx

theorem VGt.val_gt {c : ℝ} {x : C7} (h : VGt c x) (hx : x ≠ 0) : c < val x := h.resolve_left hx

theorem VGt.ge {c : ℝ} {x : C7} (h : VGt c x) : VGe c x := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr h.le

theorem VGe.mono {c c' : ℝ} {x : C7} (h : VGe c x) (hc : c' ≤ c) : VGe c' x := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (hc.trans h)

theorem VGt.mono {c c' : ℝ} {x : C7} (h : VGt c x) (hc : c' ≤ c) : VGt c' x := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (lt_of_le_of_lt hc h)

theorem VGe.gt_of_lt {c c' : ℝ} {x : C7} (h : VGe c x) (hc : c' < c) : VGt c' x := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (lt_of_lt_of_le hc h)

theorem VGe.neg {c : ℝ} {x : C7} (h : VGe c x) : VGe c (-x) := by
  rcases h with h | h
  · exact Or.inl (by rw [h, neg_zero])
  · exact Or.inr (by rw [val_neg]; exact h)

theorem VGt.neg {c : ℝ} {x : C7} (h : VGt c x) : VGt c (-x) := by
  rcases h with h | h
  · exact Or.inl (by rw [h, neg_zero])
  · exact Or.inr (by rw [val_neg]; exact h)

theorem VGe.add {c : ℝ} {x y : C7} (hx : VGe c x) (hy : VGe c y) : VGe c (x + y) := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_add]
    exact hy
  by_cases hy0 : y = 0
  · rw [hy0, add_zero]
    exact hx
  by_cases hs : x + y = 0
  · exact Or.inl hs
  · exact Or.inr ((le_min (hx.val_ge hx0) (hy.val_ge hy0)).trans (val_add_ge hx0 hy0 hs))

theorem VGt.add {c : ℝ} {x y : C7} (hx : VGt c x) (hy : VGt c y) : VGt c (x + y) := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_add]
    exact hy
  by_cases hy0 : y = 0
  · rw [hy0, add_zero]
    exact hx
  by_cases hs : x + y = 0
  · exact Or.inl hs
  · exact Or.inr (lt_of_lt_of_le (lt_min (hx.val_gt hx0) (hy.val_gt hy0))
      (val_add_ge hx0 hy0 hs))

theorem VGe.sub {c : ℝ} {x y : C7} (hx : VGe c x) (hy : VGe c y) : VGe c (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem VGt.sub {c : ℝ} {x y : C7} (hx : VGt c x) (hy : VGt c y) : VGt c (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem VGe.mul {c c' : ℝ} {x y : C7} (hx : VGe c x) (hy : VGe c' y) :
    VGe (c + c') (x * y) := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]
    exact vge_zero _
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero]
    exact vge_zero _
  · refine Or.inr ?_
    rw [val_mul hx0 hy0]
    exact add_le_add (hx.val_ge hx0) (hy.val_ge hy0)

theorem VGt.mul {c c' : ℝ} {x y : C7} (hx : VGt c x) (hy : VGe c' y) :
    VGt (c + c') (x * y) := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]
    exact vgt_zero _
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero]
    exact vgt_zero _
  · refine Or.inr ?_
    rw [val_mul hx0 hy0]
    exact add_lt_add_of_lt_of_le (hx.val_gt hx0) (hy.val_ge hy0)

theorem VGe.pow {c : ℝ} {x : C7} (hx : VGe c x) (n : ℕ) : VGe ((n : ℝ) * c) (x ^ n) := by
  by_cases hx0 : x = 0
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · have e1 : (n : ℝ) * c = 0 := by rw [hn, Nat.cast_zero, zero_mul]
      have e2 : val (x ^ n) = 0 := by rw [hn, pow_zero, val_one]
      exact Or.inr (le_of_eq (e1.trans e2.symm))
    · rw [hx0, zero_pow (Nat.pos_iff_ne_zero.mp hn)]
      exact vge_zero _
  · refine Or.inr ?_
    rw [val_pow]
    exact mul_le_mul_of_nonneg_left (hx.val_ge hx0) (Nat.cast_nonneg n)

/-- An element of the unit disc has valuation at least `0`. -/
theorem vge_of_int {x : C7} (h : ‖x‖ ≤ 1) : VGe 0 x := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr ((val_nonneg hx).mpr h)

theorem vgt_of_small {x : C7} (h : ‖x‖ < 1) : VGt 0 x := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr ((val_pos hx).mpr h)

theorem vge_one_of_norm {x : C7} (h : ‖x‖ ≤ 7⁻¹) : VGe 1 x := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr ((one_le_val hx).mpr h)

theorem VGe.norm_le_one {c : ℝ} {x : C7} (h : VGe c x) (hc : 0 ≤ c) : ‖x‖ ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx, norm_zero]
    exact zero_le_one
  · exact (val_nonneg hx).mp (hc.trans (h.val_ge hx))

theorem VGt.norm_lt_one {c : ℝ} {x : C7} (h : VGt c x) (hc : 0 ≤ c) : ‖x‖ < 1 := by
  by_cases hx : x = 0
  · rw [hx, norm_zero]
    exact zero_lt_one
  · exact (val_pos hx).mp (lt_of_le_of_lt hc (h.val_gt hx))

/-- A term of larger valuation does not change the valuation of a sum. -/
theorem val_add_of_gt {x y : C7} (hx : x ≠ 0) (hy : VGt (val x) y) :
    x + y ≠ 0 ∧ val (x + y) = val x := by
  have hn : ‖y‖ < ‖x‖ := by
    by_cases hy0 : y = 0
    · rw [hy0, norm_zero]
      exact norm_pos_iff.mpr hx
    · exact (val_lt_val hx hy0).mp (hy.val_gt hy0)
  have e : ‖x + y‖ = ‖x‖ := nadd_of_lt hn
  have hs : x + y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at e
    exact hx (norm_eq_zero.mp e.symm)
  exact ⟨hs, val_eq_of_norm_eq e⟩

/-- The same, with the small term first. -/
theorem val_add_of_gt' {x y : C7} (hx : x ≠ 0) (hy : VGt (val x) y) :
    y + x ≠ 0 ∧ val (y + x) = val x := by
  rw [add_comm y x]
  exact val_add_of_gt hx hy

/-! ## Rational numbers and integers -/

/-- A nonzero rational number has an integral valuation. -/
theorem val_rat {q : ℚ} (hq : q ≠ 0) : ∃ n : ℤ, val (q : C7) = (n : ℝ) := by
  obtain ⟨b, -, hb, -⟩ := Chart1.exists_val7 (q : ℚ_[7])
  have hq7 : (q : ℚ_[7]) ≠ 0 := Rat.cast_ne_zero.mpr hq
  have e : ‖(q : C7)‖ = (7 : ℝ) ^ (-(b : ℝ)) := by
    rw [← map_ratCast ιQ q]
    exact hb hq7
  have h7 : (0 : ℝ) < 7 := by norm_num
  have h71 : (7 : ℝ) ≠ 1 := by norm_num
  refine ⟨b, ?_⟩
  unfold val
  rw [e, Real.logb_rpow h7 h71, neg_neg]

theorem vge_int (n : ℤ) : VGe 0 (n : C7) := vge_of_int (norm_int_le n)

theorem vge_nat (n : ℕ) : VGe 0 (n : C7) := vge_of_int (norm_nat_le n)

theorem norm_two : ‖(2 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 2) (by decide)

theorem norm_six : ‖(6 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 6) (by decide)

theorem n5 : ‖(5 : C7)‖ ≤ 1 := by simpa using norm_nat_le 5

/-! ## The seventh power of a principal unit -/

theorem pow7_split (δ : C7) :
    (1 + δ) ^ 7 - 1 =
      δ ^ 7 + 7 * δ * (1 + δ * (3 + 5 * δ + 5 * δ ^ 2 + 3 * δ ^ 3 + δ ^ 4)) := by
  ring

/-- The cofactor of `7δ` in `(1 + δ)⁷ - 1` is a unit. -/
theorem pow7_cof {δ : C7} (h1 : ‖δ‖ < 1) :
    ‖1 + δ * (3 + 5 * δ + 5 * δ ^ 2 + 3 * δ ^ 3 + δ ^ 4)‖ = 1 := by
  have hδ : ‖δ‖ ≤ 1 := h1.le
  have hc : ‖3 + 5 * δ + 5 * δ ^ 2 + 3 * δ ^ 3 + δ ^ 4‖ ≤ 1 :=
    i_add (i_add (i_add (i_add n3 (i_mul n5 hδ)) (i_mul n5 (i_pow hδ 2)))
      (i_mul n3 (i_pow hδ 3))) (i_pow hδ 4)
  have hlt : ‖δ * (3 + 5 * δ + 5 * δ ^ 2 + 3 * δ ^ 3 + δ ^ 4)‖ < ‖(1 : C7)‖ := by
    rw [norm_mul, norm_one]
    have h2 : ‖δ‖ * ‖3 + 5 * δ + 5 * δ ^ 2 + 3 * δ ^ 3 + δ ^ 4‖ ≤ ‖δ‖ * 1 :=
      mul_le_mul_of_nonneg_left hc (norm_nonneg _)
    rw [mul_one] at h2
    exact lt_of_le_of_lt h2 h1
  rw [nadd_of_lt hlt, norm_one]

/-- The two terms of `(1 + δ)⁷ - 1`: `δ⁷` of valuation `7θ` and `7δ·(unit)` of valuation
`θ + 1`. -/
theorem pow7_terms {δ : C7} (h0 : δ ≠ 0) (h1 : ‖δ‖ < 1) :
    ∃ T : C7, T ≠ 0 ∧ val T = val δ + 1 ∧ (1 + δ) ^ 7 - 1 = δ ^ 7 + T := by
  obtain ⟨G, hG⟩ : ∃ G : C7, G = 1 + δ * (3 + 5 * δ + 5 * δ ^ 2 + 3 * δ ^ 3 + δ ^ 4) :=
    ⟨_, rfl⟩
  have nG : ‖G‖ = 1 := by
    rw [hG]
    exact pow7_cof h1
  have hG0 : G ≠ 0 := ne_zero_of_unit nG
  have h7δ : (7 : C7) * δ ≠ 0 := mul_ne_zero seven_ne_zero h0
  refine ⟨7 * δ * G, mul_ne_zero h7δ hG0, ?_, ?_⟩
  · rw [val_mul h7δ hG0, val_mul seven_ne_zero h0, val_seven, val_unit nG]
    ring
  · rw [hG]
    exact pow7_split δ

theorem pow7_low {δ : C7} (h0 : δ ≠ 0) (h1 : ‖δ‖ < 1) (h : val δ < 1 / 6) :
    (1 + δ) ^ 7 - 1 ≠ 0 ∧ val ((1 + δ) ^ 7 - 1) = 7 * val δ := by
  obtain ⟨T, hT0, hTv, e⟩ := pow7_terms h0 h1
  have hp0 : δ ^ 7 ≠ 0 := pow_ne_zero 7 h0
  have hdom : VGt (val (δ ^ 7)) T := by
    refine Or.inr ?_
    rw [val_pow7, hTv]
    linarith
  obtain ⟨hs, hv⟩ := val_add_of_gt hp0 hdom
  rw [e]
  exact ⟨hs, hv.trans (val_pow7 δ)⟩

theorem pow7_high {δ : C7} (h0 : δ ≠ 0) (h1 : ‖δ‖ < 1) (h : 1 / 6 < val δ) :
    (1 + δ) ^ 7 - 1 ≠ 0 ∧ val ((1 + δ) ^ 7 - 1) = val δ + 1 := by
  obtain ⟨T, hT0, hTv, e⟩ := pow7_terms h0 h1
  have hdom : VGt (val T) (δ ^ 7) := by
    refine Or.inr ?_
    rw [val_pow7, hTv]
    linarith
  obtain ⟨hs, hv⟩ := val_add_of_gt' hT0 hdom
  rw [e]
  exact ⟨hs, hv.trans hTv⟩

theorem pow7_tie {δ : C7} (h0 : δ ≠ 0) (h1 : ‖δ‖ < 1) (h : val δ = 1 / 6) :
    VGe (7 / 6) ((1 + δ) ^ 7 - 1) := by
  obtain ⟨T, hT0, hTv, e⟩ := pow7_terms h0 h1
  rw [e]
  refine VGe.add (Or.inr ?_) (Or.inr ?_)
  · rw [val_pow7, h]
    norm_num
  · rw [hTv, h]
    norm_num

/-! ## Iteration -/

/-- The statements for a principal unit `u ≠ 1`. -/
theorem pow7_low' {u : C7} (h0 : u - 1 ≠ 0) (h1 : ‖u - 1‖ < 1) (h : val (u - 1) < 1 / 6) :
    u ^ 7 - 1 ≠ 0 ∧ val (u ^ 7 - 1) = 7 * val (u - 1) := by
  have e : u = 1 + (u - 1) := by ring
  have h2 := pow7_low h0 h1 h
  rw [← e] at h2
  exact h2

theorem pow7_high' {u : C7} (h0 : u - 1 ≠ 0) (h1 : ‖u - 1‖ < 1) (h : 1 / 6 < val (u - 1)) :
    u ^ 7 - 1 ≠ 0 ∧ val (u ^ 7 - 1) = val (u - 1) + 1 := by
  have e : u = 1 + (u - 1) := by ring
  have h2 := pow7_high h0 h1 h
  rw [← e] at h2
  exact h2

theorem pow7_tie' {u : C7} (h0 : u - 1 ≠ 0) (h1 : ‖u - 1‖ < 1) (h : val (u - 1) = 1 / 6) :
    VGe (7 / 6) (u ^ 7 - 1) := by
  have e : u = 1 + (u - 1) := by ring
  have h2 := pow7_tie h0 h1 h
  rw [← e] at h2
  exact h2

theorem pow_seven_succ (u : C7) (K : ℕ) : u ^ 7 ^ (K + 1) = (u ^ 7 ^ K) ^ 7 := by
  rw [pow_succ (7 : ℕ) K, pow_mul]

/-- Low steps: while `7^i θ < 1/6`, the valuation is multiplied by seven. -/
theorem pow7_iter_low {u : C7} (h0 : u - 1 ≠ 0) (h1 : ‖u - 1‖ < 1) (j : ℕ)
    (hlow : ∀ i : ℕ, i < j → (7 : ℝ) ^ i * val (u - 1) < 1 / 6) :
    ∀ K : ℕ, K ≤ j → u ^ 7 ^ K - 1 ≠ 0 ∧ ‖u ^ 7 ^ K - 1‖ < 1 ∧
      val (u ^ 7 ^ K - 1) = (7 : ℝ) ^ K * val (u - 1) := by
  intro K
  induction K with
  | zero =>
    intro _
    have e : u ^ 7 ^ 0 = u := by rw [pow_zero, pow_one]
    rw [e]
    refine ⟨h0, h1, ?_⟩
    rw [pow_zero, one_mul]
  | succ K ih =>
    intro hK
    have hK1 : K ≤ j := by omega
    have hK2 : K < j := by omega
    obtain ⟨d0, d1, dv⟩ := ih hK1
    obtain ⟨P, hP⟩ : ∃ P : C7, P = u ^ 7 ^ K := ⟨_, rfl⟩
    rw [← hP] at d0 d1 dv
    have hl : val (P - 1) < 1 / 6 := by
      rw [dv]
      exact hlow K hK2
    obtain ⟨s0, sv⟩ := pow7_low' d0 d1 hl
    have e : u ^ 7 ^ (K + 1) = P ^ 7 := by rw [pow_seven_succ, hP]
    have hv : val (P ^ 7 - 1) = (7 : ℝ) ^ (K + 1) * val (u - 1) := by
      rw [sv, dv]
      ring
    rw [e]
    refine ⟨s0, ?_, hv⟩
    have hpos : 0 < val (P ^ 7 - 1) := by
      rw [sv]
      have hp := (val_pos d0).mpr d1
      linarith
    exact (val_pos s0).mp hpos

/-- High steps: above `1/6` each seventh power adds one to the valuation. -/
theorem pow7_iter_high {u : C7} (h0 : u - 1 ≠ 0) (h1 : ‖u - 1‖ < 1)
    (h : 1 / 6 < val (u - 1)) :
    ∀ n : ℕ, u ^ 7 ^ n - 1 ≠ 0 ∧ ‖u ^ 7 ^ n - 1‖ < 1 ∧
      val (u ^ 7 ^ n - 1) = val (u - 1) + (n : ℝ) := by
  intro n
  induction n with
  | zero =>
    have e : u ^ 7 ^ 0 = u := by rw [pow_zero, pow_one]
    rw [e]
    refine ⟨h0, h1, ?_⟩
    rw [Nat.cast_zero, add_zero]
  | succ n ih =>
    obtain ⟨d0, d1, dv⟩ := ih
    obtain ⟨P, hP⟩ : ∃ P : C7, P = u ^ 7 ^ n := ⟨_, rfl⟩
    rw [← hP] at d0 d1 dv
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hl : 1 / 6 < val (P - 1) := by
      rw [dv]
      linarith
    obtain ⟨s0, sv⟩ := pow7_high' d0 d1 hl
    have e : u ^ 7 ^ (n + 1) = P ^ 7 := by rw [pow_seven_succ, hP]
    have hv : val (P ^ 7 - 1) = val (u - 1) + ((n + 1 : ℕ) : ℝ) := by
      rw [sv, dv, Nat.cast_add, Nat.cast_one]
      ring
    rw [e]
    refine ⟨s0, ?_, hv⟩
    have hpos : 0 < val (P ^ 7 - 1) := by
      rw [sv]
      linarith
    exact (val_pos s0).mp hpos

/-- **Iterated seventh powers.** If `7^i θ < 1/6` for `i < j` and `7^j θ > 1/6`, then
`v(u^{7^{j+n}} - 1) = 7^j θ + n`. -/
theorem pow7_iter {u : C7} (h0 : u - 1 ≠ 0) (h1 : ‖u - 1‖ < 1) (j : ℕ)
    (hlow : ∀ i : ℕ, i < j → (7 : ℝ) ^ i * val (u - 1) < 1 / 6)
    (hhigh : 1 / 6 < (7 : ℝ) ^ j * val (u - 1)) (n : ℕ) :
    u ^ 7 ^ (j + n) - 1 ≠ 0 ∧
      val (u ^ 7 ^ (j + n) - 1) = (7 : ℝ) ^ j * val (u - 1) + (n : ℝ) := by
  obtain ⟨d0, d1, dv⟩ := pow7_iter_low h0 h1 j hlow j le_rfl
  obtain ⟨P, hP⟩ : ∃ P : C7, P = u ^ 7 ^ j := ⟨_, rfl⟩
  rw [← hP] at d0 d1 dv
  have hl : 1 / 6 < val (P - 1) := by
    rw [dv]
    exact hhigh
  obtain ⟨s0, -, sv⟩ := pow7_iter_high d0 d1 hl n
  have e : u ^ 7 ^ (j + n) = P ^ 7 ^ n := by
    rw [hP, ← pow_mul, ← pow_add]
  rw [e]
  refine ⟨s0, ?_⟩
  rw [sv, dv]

/-- Below the crossing the valuation is `7^K θ`. -/
theorem pow7_below {u : C7} (h0 : u - 1 ≠ 0) (h1 : ‖u - 1‖ < 1) (j : ℕ)
    (hlow : ∀ i : ℕ, i < j → (7 : ℝ) ^ i * val (u - 1) < 1 / 6) {K : ℕ} (hK : K ≤ j) :
    u ^ 7 ^ K - 1 ≠ 0 ∧ val (u ^ 7 ^ K - 1) = (7 : ℝ) ^ K * val (u - 1) := by
  obtain ⟨d0, -, dv⟩ := pow7_iter_low h0 h1 j hlow K hK
  exact ⟨d0, dv⟩

/-- If no `7^i θ` is `1/6`, the sequence `7^i θ` crosses `1/6` at a first index. -/
theorem exists_cross {θ : ℝ} (hθ : 0 < θ) (hnt : ∀ i : ℕ, (7 : ℝ) ^ i * θ ≠ 1 / 6) :
    ∃ j : ℕ, (∀ i : ℕ, i < j → (7 : ℝ) ^ i * θ < 1 / 6) ∧ 1 / 6 < (7 : ℝ) ^ j * θ := by
  classical
  have hex : ∃ j : ℕ, 1 / 6 < (7 : ℝ) ^ j * θ := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (6 * θ)) (by norm_num : (1 : ℝ) < 7)
    refine ⟨n, ?_⟩
    have h6 : (0 : ℝ) < 6 * θ := mul_pos (by norm_num) hθ
    have h2 : 1 / (6 * θ) * (6 * θ) < (7 : ℝ) ^ n * (6 * θ) := mul_lt_mul_of_pos_right hn h6
    rw [one_div, inv_mul_cancel₀ h6.ne'] at h2
    have h3 : (7 : ℝ) ^ n * (6 * θ) = 6 * ((7 : ℝ) ^ n * θ) := by ring
    rw [h3] at h2
    linarith
  refine ⟨Nat.find hex, fun i hi => ?_, Nat.find_spec hex⟩
  have hnot : ¬(1 / 6 < (7 : ℝ) ^ i * θ) := Nat.find_min hex hi
  exact lt_of_le_of_ne (not_lt.mp hnot) (hnt i)

/-! ## Integer powers -/

/-- A power prime to `7` of a principal unit: `‖(1 + δ)^N - 1‖ = ‖δ‖`. -/
theorem zpow_unit {δ : C7} (h1 : ‖δ‖ < 1) {N : ℤ} (hN : ‖(N : C7)‖ = 1) :
    ‖(1 + δ) ^ N - 1‖ = ‖δ‖ := by
  obtain ⟨S, hS, e⟩ := binom_zpow h1 N
  have e2 : (1 + δ) ^ N - 1 = (N : C7) * δ + δ ^ 2 * S := by
    rw [e]
    ring
  rw [e2]
  by_cases h0 : δ = 0
  · rw [h0]
    simp
  have hpos : 0 < ‖δ‖ := norm_pos_iff.mpr h0
  have hlt : ‖δ ^ 2 * S‖ < ‖(N : C7) * δ‖ := by
    rw [norm_mul, norm_mul, hN, one_mul, norm_pow]
    have h2 : ‖δ‖ ^ 2 * ‖S‖ ≤ ‖δ‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hS (by positivity)
    rw [mul_one] at h2
    have h3 : ‖δ‖ ^ 2 < ‖δ‖ := by
      have h4 : ‖δ‖ * ‖δ‖ < ‖δ‖ * 1 := mul_lt_mul_of_pos_left h1 hpos
      rw [mul_one] at h4
      rw [sq]
      exact h4
    exact lt_of_le_of_lt h2 h3
  rw [nadd_of_lt hlt, norm_mul, hN, one_mul]

/-- The linear part of a seventh power for `‖u‖ ≤ 1/7`. -/
theorem pow7_lin {u : C7} (hu : ‖u‖ ≤ 7⁻¹) : ‖(1 + u) ^ 7 - 1 - 7 * u‖ ≤ 7⁻¹ * ‖u‖ ^ 2 := by
  have hu1 : ‖u‖ ≤ 1 := hu.trans (by norm_num)
  have e : (1 + u) ^ 7 - 1 - 7 * u =
      7 * (u ^ 2 * (3 + 5 * u + 5 * u ^ 2 + 3 * u ^ 3 + u ^ 4)) + u ^ 7 := by
    ring
  rw [e]
  have hc : ‖3 + 5 * u + 5 * u ^ 2 + 3 * u ^ 3 + u ^ 4‖ ≤ 1 :=
    i_add (i_add (i_add (i_add n3 (i_mul n5 hu1)) (i_mul n5 (i_pow hu1 2)))
      (i_mul n3 (i_pow hu1 3))) (i_pow hu1 4)
  have hn0 : (0 : ℝ) ≤ ‖u‖ := norm_nonneg u
  have hsq : (0 : ℝ) ≤ ‖u‖ ^ 2 := by positivity
  refine nle_add ?_ ?_
  · rw [norm_mul, norm_mul, C7.norm_seven, norm_pow]
    have h2 : ‖u‖ ^ 2 * ‖3 + 5 * u + 5 * u ^ 2 + 3 * u ^ 3 + u ^ 4‖ ≤ ‖u‖ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hc hsq
    rw [mul_one] at h2
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  · rw [norm_pow]
    have h5 : ‖u‖ ^ 5 ≤ 7⁻¹ := by
      have h4 : ‖u‖ ^ 4 ≤ 1 := pow_le_one₀ hn0 hu1
      have h6 : ‖u‖ ^ 4 * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right h4 hn0
      rw [one_mul] at h6
      have e5 : ‖u‖ ^ 5 = ‖u‖ ^ 4 * ‖u‖ := by ring
      rw [e5]
      exact h6.trans hu
    have e7 : ‖u‖ ^ 7 = ‖u‖ ^ 5 * ‖u‖ ^ 2 := by ring
    rw [e7]
    exact mul_le_mul_of_nonneg_right h5 hsq

/-- **The linear part of an integer power**: for `‖u‖ ≤ 1/7`,
`(1 + u)^{7^j N} = 1 + 7^j N u + O(7^j u²)`. -/
theorem pow_lin {u : C7} (hu : ‖u‖ ≤ 7⁻¹) (j : ℕ) (N : ℤ) :
    ‖((1 + u) ^ 7 ^ j) ^ N - 1 - (7 : C7) ^ j * (N : C7) * u‖ ≤ (7⁻¹ : ℝ) ^ j * ‖u‖ ^ 2 := by
  have hn0 : (0 : ℝ) ≤ ‖u‖ := norm_nonneg u
  have hsq : (0 : ℝ) ≤ ‖u‖ ^ 2 := by positivity
  have h71 : (7⁻¹ : ℝ) ≤ 1 := by norm_num
  have h70 : (0 : ℝ) ≤ 7⁻¹ := by norm_num
  have husq : ‖u‖ ^ 2 ≤ ‖u‖ := by
    have h := mul_le_mul_of_nonneg_left (hu.trans h71) hn0
    rw [mul_one] at h
    rw [sq]
    exact h
  -- the `7^j`-th power
  have key : ∀ i : ℕ, ‖(1 + u) ^ 7 ^ i - 1 - (7 : C7) ^ i * u‖ ≤ (7⁻¹ : ℝ) ^ i * ‖u‖ ^ 2 := by
    intro i
    induction i with
    | zero =>
      have e0 : (7 : ℕ) ^ 0 = 1 := pow_zero 7
      have e : (1 + u) ^ 7 ^ 0 - 1 - (7 : C7) ^ 0 * u = 0 := by
        rw [e0, pow_one, pow_zero]
        ring
      rw [e, norm_zero]
      positivity
    | succ i ih =>
      obtain ⟨R, hR⟩ : ∃ R : C7, R = (1 + u) ^ 7 ^ i - 1 - (7 : C7) ^ i * u := ⟨_, rfl⟩
      rw [← hR] at ih
      obtain ⟨v, hv⟩ : ∃ v : C7, v = (7 : C7) ^ i * u + R := ⟨_, rfl⟩
      have ev : (1 + u) ^ 7 ^ i = 1 + v := by
        rw [hv, hR]
        ring
      have hpi : (0 : ℝ) ≤ (7⁻¹ : ℝ) ^ i := by positivity
      have hpi1 : (7⁻¹ : ℝ) ^ i ≤ 1 := pow_le_one₀ h70 h71
      have n1 : ‖(7 : C7) ^ i * u‖ = (7⁻¹ : ℝ) ^ i * ‖u‖ := by
        rw [norm_mul, norm_pow, C7.norm_seven]
      have nR : ‖R‖ ≤ (7⁻¹ : ℝ) ^ i * ‖u‖ := ih.trans (mul_le_mul_of_nonneg_left husq hpi)
      have nv : ‖v‖ ≤ (7⁻¹ : ℝ) ^ i * ‖u‖ := by
        rw [hv]
        exact nle_add (le_of_eq n1) nR
      have nv7 : ‖v‖ ≤ 7⁻¹ := by
        have h := mul_le_mul hpi1 hu hn0 zero_le_one
        rw [one_mul] at h
        exact nv.trans h
      have hstep := pow7_lin nv7
      have e : (1 + u) ^ 7 ^ (i + 1) - 1 - (7 : C7) ^ (i + 1) * u =
          ((1 + v) ^ 7 - 1 - 7 * v) + 7 * R := by
        rw [pow_seven_succ, ev, hv]
        ring
      rw [e]
      have hb : (7⁻¹ : ℝ) ^ (i + 1) * ‖u‖ ^ 2 = 7⁻¹ * ((7⁻¹ : ℝ) ^ i * ‖u‖ ^ 2) := by
        ring
      refine nle_add ?_ ?_
      · refine hstep.trans ?_
        rw [hb]
        refine mul_le_mul_of_nonneg_left ?_ h70
        have h2 : ‖v‖ ^ 2 ≤ ((7⁻¹ : ℝ) ^ i * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) nv 2
        have h3 : ((7⁻¹ : ℝ) ^ i * ‖u‖) ^ 2 = (7⁻¹ : ℝ) ^ i * ((7⁻¹ : ℝ) ^ i * ‖u‖ ^ 2) := by
          ring
        rw [h3] at h2
        have h4 : (7⁻¹ : ℝ) ^ i * ((7⁻¹ : ℝ) ^ i * ‖u‖ ^ 2) ≤ 1 * ((7⁻¹ : ℝ) ^ i * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hpi1 (mul_nonneg hpi hsq)
        rw [one_mul] at h4
        exact h2.trans h4
      · rw [norm_mul, C7.norm_seven, hb]
        exact mul_le_mul_of_nonneg_left ih h70
  -- the integer power
  obtain ⟨R, hR⟩ : ∃ R : C7, R = (1 + u) ^ 7 ^ j - 1 - (7 : C7) ^ j * u := ⟨_, rfl⟩
  have hRn : ‖R‖ ≤ (7⁻¹ : ℝ) ^ j * ‖u‖ ^ 2 := by
    rw [hR]
    exact key j
  obtain ⟨v, hv⟩ : ∃ v : C7, v = (7 : C7) ^ j * u + R := ⟨_, rfl⟩
  have ev : (1 + u) ^ 7 ^ j = 1 + v := by
    rw [hv, hR]
    ring
  have hpj : (0 : ℝ) ≤ (7⁻¹ : ℝ) ^ j := by positivity
  have hpj1 : (7⁻¹ : ℝ) ^ j ≤ 1 := pow_le_one₀ h70 h71
  have n1 : ‖(7 : C7) ^ j * u‖ = (7⁻¹ : ℝ) ^ j * ‖u‖ := by
    rw [norm_mul, norm_pow, C7.norm_seven]
  have nv : ‖v‖ ≤ (7⁻¹ : ℝ) ^ j * ‖u‖ := by
    rw [hv]
    exact nle_add (le_of_eq n1) (hRn.trans (mul_le_mul_of_nonneg_left husq hpj))
  have nv1 : ‖v‖ < 1 := by
    have h := mul_le_mul hpj1 hu hn0 zero_le_one
    rw [one_mul] at h
    exact lt_of_le_of_lt (nv.trans h) (by norm_num)
  obtain ⟨S, hS, eS⟩ := binom_zpow nv1 N
  have e : ((1 + u) ^ 7 ^ j) ^ N - 1 - (7 : C7) ^ j * (N : C7) * u =
      (N : C7) * R + v ^ 2 * S := by
    rw [ev, eS, hv]
    ring
  rw [e]
  refine nle_add ?_ ?_
  · rw [norm_mul]
    have h := mul_le_mul (norm_int_le N) hRn (norm_nonneg R) zero_le_one
    rw [one_mul] at h
    exact h
  · rw [norm_mul, norm_pow]
    have h2 : ‖v‖ ^ 2 ≤ ((7⁻¹ : ℝ) ^ j * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) nv 2
    have h3 : ((7⁻¹ : ℝ) ^ j * ‖u‖) ^ 2 = (7⁻¹ : ℝ) ^ j * ((7⁻¹ : ℝ) ^ j * ‖u‖ ^ 2) := by ring
    rw [h3] at h2
    have h4 : (7⁻¹ : ℝ) ^ j * ((7⁻¹ : ℝ) ^ j * ‖u‖ ^ 2) ≤ 1 * ((7⁻¹ : ℝ) ^ j * ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hpj1 (mul_nonneg hpj hsq)
    rw [one_mul] at h4
    have h5 : ‖v‖ ^ 2 * ‖S‖ ≤ ‖v‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hS (by positivity)
    rw [mul_one] at h5
    exact h5.trans (h2.trans h4)

/-- The binomial expansion to second order, for integer exponents:
`2 (1 + a)^k = 2 + 2ka + k(k - 1)a² + a³ S` with `S` integral. -/
theorem binom_zpow2 {a : C7} (ha : ‖a‖ < 1) (k : ℤ) :
    ∃ S : C7, ‖S‖ ≤ 1 ∧
      2 * (1 + a) ^ k = 2 + 2 * (k : C7) * a + (k : C7) * ((k : C7) - 1) * a ^ 2 + a ^ 3 * S := by
  have ha1 : ‖a‖ ≤ 1 := ha.le
  have hnat : ∀ m : ℕ, ∃ S : C7, ‖S‖ ≤ 1 ∧
      2 * (1 + a) ^ m = 2 + 2 * (m : C7) * a + (m : C7) * ((m : C7) - 1) * a ^ 2 + a ^ 3 * S := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, by rw [norm_zero]; exact zero_le_one, ?_⟩
      rw [pow_zero, Nat.cast_zero]
      ring
    | succ m ih =>
      obtain ⟨S, hS, e⟩ := ih
      have im : ‖(m : C7)‖ ≤ 1 := norm_nat_le m
      refine ⟨(m : C7) * ((m : C7) - 1) + S * (1 + a), ?_, ?_⟩
      · exact i_add (i_mul im (i_sub im i_one)) (i_mul hS (i_add i_one ha1))
      · rw [pow_succ, ← mul_assoc, e, Nat.cast_add, Nat.cast_one]
        ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · obtain ⟨S, hS, e⟩ := hnat m
    refine ⟨S, hS, ?_⟩
    rw [zpow_natCast, e, Int.cast_natCast]
  · obtain ⟨S, hS, e⟩ := hnat m
    obtain ⟨P, hPdef⟩ : ∃ P : C7, P = (1 + a) ^ m := ⟨_, rfl⟩
    rw [← hPdef] at e
    have hu : ‖1 + a‖ = 1 := by
      have h := nadd_of_lt (x := 1) (y := a) (by rwa [norm_one])
      rwa [norm_one] at h
    have hP : ‖P‖ = 1 := by rw [hPdef, norm_pow, hu, one_pow]
    have hP0 : P ≠ 0 := ne_zero_of_unit hP
    have hI : P * P⁻¹ = 1 := mul_inv_cancel₀ hP0
    have nPi : ‖P⁻¹‖ ≤ 1 := by rw [norm_inv, hP, inv_one]
    have im : ‖(m : C7)‖ ≤ 1 := norm_nat_le m
    have h2 : (2 : C7) ≠ 0 := ne_zero_of_unit norm_two
    have n2i : ‖(2 : C7)⁻¹‖ ≤ 1 := by rw [norm_inv, norm_two, inv_one]
    obtain ⟨Q, hQ⟩ : ∃ Q : C7, Q = 2 * S - 2 * (m : C7) ^ 2 * ((m : C7) - 1) -
        2 * (m : C7) * a * S + 2 * (m : C7) ^ 2 * ((m : C7) + 1) +
        (m : C7) ^ 2 * ((m : C7) + 1) * ((m : C7) - 1) * a +
        (m : C7) * ((m : C7) + 1) * a ^ 2 * S := ⟨_, rfl⟩
    have nQ : ‖Q‖ ≤ 1 := by
      rw [hQ]
      exact i_add (i_add (i_add (i_sub (i_sub (i_mul n2 hS)
        (i_mul (i_mul n2 (i_pow im 2)) (i_sub im i_one))) (i_mul (i_mul (i_mul n2 im) ha1) hS))
        (i_mul (i_mul n2 (i_pow im 2)) (i_add im i_one)))
        (i_mul (i_mul (i_mul (i_pow im 2) (i_add im i_one)) (i_sub im i_one)) ha1))
        (i_mul (i_mul (i_mul im (i_add im i_one)) (i_pow ha1 2)) hS)
    have key : (2 - 2 * (m : C7) * a + (m : C7) * ((m : C7) + 1) * a ^ 2) * (2 * P) =
        4 + a ^ 3 * Q := by
      rw [e, hQ]
      ring
    refine ⟨-(Q * P⁻¹ * 2⁻¹), ?_, ?_⟩
    · rw [norm_neg]
      exact i_mul (i_mul nQ nPi) n2i
    · rw [zpow_neg, zpow_natCast, ← hPdef, Int.cast_neg, Int.cast_natCast]
      have h2I : (2 : C7) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
      linear_combination (-(P⁻¹ * 2⁻¹)) * key +
        (2 * (2 - 2 * (m : C7) * a + (m : C7) * ((m : C7) + 1) * a ^ 2) * 2⁻¹) * hI +
        ((2 - 2 * (m : C7) * a + (m : C7) * ((m : C7) + 1) * a ^ 2) - 2 * P⁻¹) * h2I

/-- A seventh root in the unit disc of a principal unit is a principal unit. -/
theorem pu_of_pow7 {u : C7} (hu : ‖u‖ ≤ 1) (h : ‖u ^ 7 - 1‖ < 1) : ‖u - 1‖ < 1 := by
  have e : (u - 1) ^ 7 = (u ^ 7 - 1) + 7 * (-(u ^ 6) + 3 * u ^ 5 - 5 * u ^ 4 + 5 * u ^ 3 -
      3 * u ^ 2 + u) := by
    ring
  have hc : ‖-(u ^ 6) + 3 * u ^ 5 - 5 * u ^ 4 + 5 * u ^ 3 - 3 * u ^ 2 + u‖ ≤ 1 :=
    i_add (i_sub (i_add (i_sub (i_add (i_neg (i_pow hu 6)) (i_mul n3 (i_pow hu 5)))
      (i_mul n5 (i_pow hu 4))) (i_mul n5 (i_pow hu 3))) (i_mul n3 (i_pow hu 2))) hu
  have h7 : ‖7 * (-(u ^ 6) + 3 * u ^ 5 - 5 * u ^ 4 + 5 * u ^ 3 - 3 * u ^ 2 + u)‖ < 1 := by
    rw [norm_mul, C7.norm_seven]
    have h2 : (7⁻¹ : ℝ) * ‖-(u ^ 6) + 3 * u ^ 5 - 5 * u ^ 4 + 5 * u ^ 3 - 3 * u ^ 2 + u‖ ≤
        7⁻¹ * 1 := mul_le_mul_of_nonneg_left hc (by norm_num)
    exact lt_of_le_of_lt h2 (by norm_num)
  have hp : ‖(u - 1) ^ 7‖ < 1 := by
    rw [e]
    exact nlt_add h h7
  rw [norm_pow] at hp
  by_contra hcon
  have hge : 1 ≤ ‖u - 1‖ := not_lt.mp hcon
  have h1 : (1 : ℝ) ≤ ‖u - 1‖ ^ 7 := one_le_pow₀ hge
  exact absurd hp (not_lt.mpr h1)

/-- A `7^k`-th root in the unit disc of a principal unit is a principal unit. -/
theorem pu_of_pow {u : C7} (hu : ‖u‖ ≤ 1) (k : ℕ) (h : ‖u ^ 7 ^ k - 1‖ < 1) : ‖u - 1‖ < 1 := by
  induction k with
  | zero =>
    rw [pow_zero, pow_one] at h
    exact h
  | succ k ih =>
    rw [pow_seven_succ] at h
    exact ih (pu_of_pow7 (i_pow hu (7 ^ k)) h)

/-! ## Integers and rational numbers -/

/-- A nonzero integer is `N' · 7^e` with `N'` prime to `7`. -/
theorem int_factor {N : ℤ} (hN : N ≠ 0) :
    ∃ (e : ℕ) (N' : ℤ), N = N' * ((7 ^ e : ℕ) : ℤ) ∧ ‖(N' : C7)‖ = 1 := by
  have hn : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  obtain ⟨e, n', hnd, hn'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 7 (by norm_num)
  have hp : Nat.Prime 7 := by norm_num
  have hcop : Nat.Coprime 7 n' := (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd
  have hu : ‖((n' : ℕ) : C7)‖ = 1 := C7.norm_natCast_eq_one hcop
  have habs : ((N.natAbs : ℕ) : ℤ) = (n' : ℤ) * ((7 ^ e : ℕ) : ℤ) := by
    rw [hn']
    first | (push_cast; ring) | push_cast
  rcases Int.natAbs_eq N with h | h
  · refine ⟨e, (n' : ℤ), h.trans habs, ?_⟩
    rw [Int.cast_natCast]
    exact hu
  · refine ⟨e, -(n' : ℤ), ?_, ?_⟩
    · rw [h, habs]
      ring
    · rw [Int.cast_neg, norm_neg, Int.cast_natCast]
      exact hu

/-- The image in `ℂ₇` of `N' · 7^e`. -/
theorem cast_factor (N' : ℤ) (e : ℕ) :
    (((N' * ((7 ^ e : ℕ) : ℤ) : ℤ)) : C7) = (N' : C7) * (7 : C7) ^ e := by
  first | (push_cast; ring) | push_cast

theorem norm_seven_pow (e : ℕ) : ‖(7 : C7) ^ e‖ = (7⁻¹ : ℝ) ^ e := by
  rw [norm_pow, C7.norm_seven]

theorem seven_pow_ne_zero (e : ℕ) : (7 : C7) ^ e ≠ 0 := pow_ne_zero e seven_ne_zero

theorem val_seven_pow (e : ℕ) : val ((7 : C7) ^ e) = (e : ℝ) := by
  rw [val_pow, val_seven, mul_one]

/-- The powers of `1/7` are different. -/
theorem inv7_pow_inj {e e' : ℕ} (h : (7⁻¹ : ℝ) ^ e = (7⁻¹ : ℝ) ^ e') : e = e' :=
  pow_right_injective₀ (by norm_num : (0 : ℝ) < 7⁻¹) (by norm_num : (7⁻¹ : ℝ) ≠ 1) h

/-- A nonzero rational number is nonzero in `ℂ₇`. -/
theorem rat_ne_zero {q : ℚ} (hq : q ≠ 0) : (q : C7) ≠ 0 := by
  rw [← map_ratCast ιQ q]
  exact (map_ne_zero ιQ).mpr (Rat.cast_ne_zero.mpr hq)

/-- A rational number of norm less than one has norm at most `1/7`. -/
theorem rat_small {q : ℚ} (h : ‖(q : C7)‖ < 1) : ‖(q : C7)‖ ≤ 7⁻¹ := by
  by_cases hq : q = 0
  · rw [hq, Rat.cast_zero, norm_zero]
    norm_num
  · have hq0 : (q : C7) ≠ 0 := rat_ne_zero hq
    obtain ⟨n, hn⟩ := val_rat hq
    have hpos : 0 < val (q : C7) := (val_pos hq0).mpr h
    rw [hn] at hpos
    have hn0 : 0 < n := Int.cast_pos.mp hpos
    have hn0' : (1 : ℤ) ≤ n := by omega
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0'
    rw [← hn] at hn1
    exact (one_le_val hq0).mp hn1

/-- A nonzero integer is nonzero in `ℂ₇`. -/
theorem int_ne_zero {N : ℤ} (hN : N ≠ 0) : (N : C7) ≠ 0 := by
  obtain ⟨e, N', hfac, hu⟩ := int_factor hN
  rw [hfac, cast_factor]
  exact mul_ne_zero (ne_zero_of_unit hu) (seven_pow_ne_zero e)

end NahmDR.Val7
