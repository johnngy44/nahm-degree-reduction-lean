import NahmDR.Iface22
import NahmDR.Bdry22Data

/-!
# Lemma 22.2 for `k = 1`: the fourth error term on the ramified boundary

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.3. At a
deep nonsoft place on the ramified boundary `‖T‖² = ‖W‖`, where `W/T² ≡ 1`, the abstract
statement `Deep22.deep_abs` needs `7 ‖E₄‖ < ‖T‖⁷ ‖L‖`. For `β ≥ 49` the weights of the terms of
`E₄` give this (`Deep22.deep_chart49`). Here it is proved for every `β ≥ 7`:

  `‖E₄‖ < ‖T‖⁹`.

`E₄` is split into the terms with `U, V` (at most `‖T‖⁸ ‖L‖`), the shift-free terms of weight
at least ten (at most `‖T‖¹⁰`), and the shift-free terms of weight nine,
`∑ₗ Q^{9-2l} Dˡ Aₗ = T⁹ H⁻⁴ ∑ₗ 6^{9-2l} ζˡ H^{4-l} Aₗ` with `ζ = W/T² ≡ 1`; the polynomial
`R = ∑ₗ 6^{9-2l} H^{4-l} Aₗ` is small where `Q` is small (the check of `Bdry22Defs.lean`).

`deep_chart7`: there is no nonsoft point with `v(D) > k`, for every `k ≥ 1`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.Wt22 NahmDR.Deep22

namespace NahmDR.Bdry22

/-! ## Lowering exponents -/

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem eval_lowN (w : ℕ → R) (i : ℕ) :
    ∀ (n : ℕ) (p : QPoly), hasN i n p = true → eval w p = w i ^ n * eval w (lowN i n p)
  | 0, p, _ => by rw [lowN, pow_zero, one_mul]
  | n + 1, p, h => by
    rw [hasN, Bool.and_eq_true] at h
    rw [lowN, eval_lowerV w i p h.1, eval_lowN w i n (lowerV i p) h.2]
    ring

/-- `B = Dˡ Q^{9-2l} Aₗ`. -/
theorem eval_B (w : ℕ → R) {l : ℕ} {B : QPoly} (h : okB l B = true) :
    eval w B = w 33 ^ l * (w 2 ^ (9 - 2 * l) * eval w (Al l B)) := by
  unfold okB at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  unfold Al
  rw [eval_lowN w 33 l B h.1.1, eval_lowN w 2 (9 - 2 * l) (lowN 33 l B) h.1.2]

theorem int_A {l : ℕ} {B : QPoly} (h : okB l B = true) : intOK (Al l B) = true := by
  unfold okB at h
  rw [Bool.and_eq_true] at h
  exact h.2

end Alg

/-! ## The polynomial `R` -/

theorem eval_wH (w : ℕ → C7) : eval w wH = HW (w 30) (w 0) (w 31) (w 32) := by
  simp only [wH, wdq, wdh, wb, wh, wX, wY0, xC, eval_mul, eval_add, eval_sub, eval_smul,
    eval_pow, eval_var, eval_cCF, algebraMap_F, HW, dqW] <;> push_cast <;> ring

theorem eval_Rof (w : ℕ → C7) (e : QPoly) :
    eval w (Rof e) =
      6 ^ 7 * HW (w 30) (w 0) (w 31) (w 32) ^ 3 * eval w (Al 1 (B1 e)) +
          6 ^ 5 * HW (w 30) (w 0) (w 31) (w 32) ^ 2 * eval w (Al 2 (B2 e)) +
        6 ^ 3 * HW (w 30) (w 0) (w 31) (w 32) * eval w (Al 3 (B3 e)) +
      6 * eval w (Al 4 (B4 e)) := by
  simp only [Rof, eval_add, eval_mul, eval_pow, eval_cCF, eval_wH] <;> push_cast <;> ring

/-! ## Real numbers -/

/-- A term with `U` or `V`: `x^{n₁} R^{n₂} (x²)^{n₃} ≤ x⁸ R` for `R ≤ x ≤ 1`, `n₂ ≥ 1` and weight
at least nine. -/
theorem prof_uv {x R : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hR0 : 0 ≤ R) (hRx : R ≤ x)
    {n1 n2 n3 : ℕ} (h2 : 1 ≤ n2) (hw : 9 ≤ n1 + n2 + 2 * n3) :
    x ^ n1 * R ^ n2 * (x ^ 2) ^ n3 ≤ x ^ 8 * R := by
  obtain ⟨k, rfl⟩ : ∃ k, n2 = k + 1 := ⟨n2 - 1, by omega⟩
  have a1 : R ^ k ≤ x ^ k := pow_le_pow_left₀ hR0 hRx k
  have e : x ^ n1 * R ^ (k + 1) * (x ^ 2) ^ n3 = x ^ (n1 + 2 * n3) * R ^ k * R := by ring
  rw [e]
  have a2 : x ^ (n1 + 2 * n3) * R ^ k ≤ x ^ (n1 + 2 * n3) * x ^ k :=
    mul_le_mul_of_nonneg_left a1 (pow_nonneg hx0 _)
  have a3 : x ^ (n1 + 2 * n3) * x ^ k ≤ x ^ 8 := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hx0 hx1 (by omega)
  exact mul_le_mul_of_nonneg_right (le_trans a2 a3) hR0

/-- A shift-free term of weight at least ten. -/
theorem prof_sf {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {n1 n3 : ℕ} (hw : 10 ≤ n1 + 2 * n3) :
    x ^ n1 * (x ^ 2) ^ n3 ≤ x ^ 10 := by
  have e : x ^ n1 * (x ^ 2) ^ n3 = x ^ (n1 + 2 * n3) := by ring
  rw [e]
  exact pow_le_pow_of_le_one hx0 hx1 hw

/-! ## A part of a polynomial of the chart -/

/-- **The bound for a part of `Eⱼ`**: the terms of `p` are terms of `e`, which is `7`-integral,
of weight at least `n`, with `D` in every term and degree at most `k` in `U, V`. -/
theorem part_le {e p : QPoly} {n k : ℕ} (hint : intOK e = true) (hwt : wtGE n e = true)
    (hd : hasD e = true) (huv : uvLE k e = true) {h hi q b X Y0 D U V : C7} (ih : ‖h‖ ≤ 1)
    (ihi : ‖hi‖ ≤ 1) (iq : ‖q‖ ≤ 1) (ib : ‖b‖ ≤ 1) (iX : ‖X‖ ≤ 1) (iY : ‖Y0‖ ≤ 1)
    (iD : ‖D‖ ≤ 1) {R M : ℝ} (hU : ‖U‖ ≤ R) (hV : ‖V‖ ≤ R) (hM0 : 0 ≤ M) (P : Mon → Prop)
    (hp : ∀ t ∈ p, t ∈ e ∧ P t.1)
    (hM : ∀ m : Mon, P m → m.getD 34 0 + m.getD 35 0 ≤ k → m.getD 33 0 ≠ 0 → n ≤ wtOf m →
      ‖q‖ ^ m.getD 2 0 * R ^ (m.getD 34 0 + m.getD 35 0) * ‖D‖ ^ m.getD 33 0 ≤ M) :
    ‖eval (ptW h hi q b X Y0 D U V) p‖ ≤ M := by
  refine Top5.norm_eval_le_of_terms hM0 _ fun t ht => ?_
  obtain ⟨hte, hPt⟩ := hp t ht
  have hc1 : ‖algebraMap ℚ C7 t.2‖ ≤ 1 :=
    UTop.norm_coeff_le (of_decide_eq_true (List.all_eq_true.mp hint t hte))
  have hd1 : t.1.getD 33 0 ≠ 0 := of_decide_eq_true (List.all_eq_true.mp hd t hte)
  have hw1 : n ≤ wtOf t.1 := of_decide_eq_true (List.all_eq_true.mp hwt t hte)
  have hu1 : t.1.getD 34 0 + t.1.getD 35 0 ≤ k :=
    of_decide_eq_true (List.all_eq_true.mp huv t hte)
  have hm := norm_evalMon_pt (w := ptW h hi q b X Y0 D U V)
    (fun i n34 n35 => ptW_le ih ihi iq ib iX iY iD i n34 n35) (R := R)
    (by rw [pt34]; exact hU) (by rw [pt35]; exact hV) t.1
  rw [Wt22.pt2, pt33] at hm
  have hx := mul_le_mul hc1 hm (norm_nonneg _) zero_le_one
  rw [one_mul] at hx
  exact le_trans hx (hM t.1 hPt hu1 hd1 hw1)

/-! ## The terms of weight nine, abstractly -/

/-- With `q = 6T`, `HD = ζT²`, `ζ ≡ 1` and `R = 6⁷H³A₁ + 6⁵H²A₂ + 6³HA₃ + 6A₄` small, the sum
`D q⁷ A₁ + D² q⁵ A₂ + D³ q³ A₃ + D⁴ q A₄` is smaller than `‖T‖⁹`. -/
theorem sf9_abs {Hh D q T ζ A1 A2 A3 A4 Rv S9 : C7} (uH : ‖Hh‖ = 1) (hq : q = 6 * T)
    (hW : Hh * D = ζ * T ^ 2)
    (hS : S9 = D ^ 1 * (q ^ 7 * A1) +
      (D ^ 2 * (q ^ 5 * A2) + (D ^ 3 * (q ^ 3 * A3) + D ^ 4 * (q ^ 1 * A4))))
    (hR : Rv = 6 ^ 7 * Hh ^ 3 * A1 + 6 ^ 5 * Hh ^ 2 * A2 + 6 ^ 3 * Hh * A3 + 6 * A4)
    (iA1 : ‖A1‖ ≤ 1) (iA2 : ‖A2‖ ≤ 1) (iA3 : ‖A3‖ ≤ 1) (iA4 : ‖A4‖ ≤ 1) (sR : ‖Rv‖ < 1)
    (sZ : ‖ζ - 1‖ < 1) (hT : 0 < ‖T‖) : ‖S9‖ < ‖T‖ ^ 9 := by
  have iH : ‖Hh‖ ≤ 1 := le_of_eq uH
  have i6 : ‖(6 : C7)‖ ≤ 1 := le_of_eq u6
  have iζ : ‖ζ‖ ≤ 1 := by
    have e : ζ = 1 + (ζ - 1) := by ring
    rw [e]
    exact i_add i1 sZ.le
  obtain ⟨K, hK⟩ : ∃ K : C7, K = 6 ^ 7 * Hh ^ 3 * A1 + 6 ^ 5 * (ζ + 1) * Hh ^ 2 * A2 +
      6 ^ 3 * (ζ ^ 2 + ζ + 1) * Hh * A3 + 6 * (ζ ^ 3 + ζ ^ 2 + ζ + 1) * A4 := ⟨_, rfl⟩
  have iK : ‖K‖ ≤ 1 := by
    rw [hK]
    exact i_add
      (i_add
        (i_add (i_mul (i_mul (i_pow i6 7) (i_pow iH 3)) iA1)
          (i_mul (i_mul (i_mul (i_pow i6 5) (i_add iζ i1)) (i_pow iH 2)) iA2))
        (i_mul (i_mul (i_mul (i_pow i6 3) (i_add (i_add (i_pow iζ 2) iζ) i1)) iH) iA3))
      (i_mul (i_mul i6 (i_add (i_add (i_add (i_pow iζ 3) (i_pow iζ 2)) iζ) i1)) iA4)
  have key : Hh ^ 4 * S9 = T ^ 9 * (Rv + (ζ - 1) * K) := by
    rw [hS, hR, hK, hq]
    linear_combination
      (6 ^ 7 * T ^ 7 * Hh ^ 3 * A1 + 6 ^ 5 * T ^ 5 * Hh ^ 2 * A2 * (Hh * D + ζ * T ^ 2) +
        6 ^ 3 * T ^ 3 * Hh * A3 *
          ((Hh * D) ^ 2 + Hh * D * (ζ * T ^ 2) + (ζ * T ^ 2) ^ 2) +
        6 * T * A4 *
          ((Hh * D) ^ 3 + (Hh * D) ^ 2 * (ζ * T ^ 2) + Hh * D * (ζ * T ^ 2) ^ 2 +
            (ζ * T ^ 2) ^ 3)) * hW
  have n1 : ‖Rv + (ζ - 1) * K‖ < 1 :=
    nlt_add sR (lt_of_le_of_lt (Iface22.nm_le' le_rfl iK) sZ)
  have n2 : ‖Hh ^ 4 * S9‖ = ‖S9‖ := by rw [norm_mul, norm_pow, uH, one_pow, one_mul]
  rw [← n2, key, norm_mul, norm_pow]
  exact mul_lt_of_lt_one_right (pow_pos hT 9) n1

/-! ## The point of the chart -/

variable {a b d B C X Y : C7}

theorem ptOf_0 (a b d B C X Y : C7) : ptOf a b d B C X Y 0 = a + X := by
  unfold ptOf
  rw [pt0]

theorem ptOf_2 (a b d B C X Y : C7) : ptOf a b d B C X Y 2 = qof a b d X Y := by
  unfold ptOf
  rw [Wt22.pt2]

theorem ptOf_26 (a b d B C X Y : C7) : ptOf a b d B C X Y 26 = (a + X)⁻¹ := by
  unfold ptOf
  rw [pt26]

theorem ptOf_30 (a b d B C X Y : C7) : ptOf a b d B C X Y 30 = b := by
  unfold ptOf
  rw [pt30]

theorem ptOf_31 (a b d B C X Y : C7) : ptOf a b d B C X Y 31 = X := by
  unfold ptOf
  rw [pt31]

theorem ptOf_32 (a b d B C X Y : C7) : ptOf a b d B C X Y 32 = Y0of a b d X Y := by
  unfold ptOf
  rw [pt32]

theorem ptOf_33 (a b d B C X Y : C7) : ptOf a b d B C X Y 33 = hessDet a b d X Y := by
  unfold ptOf
  rw [pt33]

/-- The normal form has the same value at the point of the chart. -/
theorem nf_at (hh : a + X ≠ 0) (p : QPoly) :
    eval (ptOf a b d B C X Y) (nfOf p) = eval (ptOf a b d B C X Y) p := by
  have hinv : (a + X) * (a + X)⁻¹ = 1 := mul_inv_cancel₀ hh
  have h3 : (a + X) ^ 3 * (a + X)⁻¹ ^ 3 = 1 := by rw [← mul_pow, hinv, one_pow]
  refine eval_nfOf _ ?_ ?_ p
  · rw [ptOf_0, ptOf_26]
    exact hinv
  · rw [eval_cY, ptOf_2, ptOf_30, ptOf_31, ptOf_26, ptOf_32]
    unfold qof qW
    linear_combination (-(Y0of a b d X Y * (1 + Y0of a b d X Y))) * h3

/-- **The fourth error term on the ramified boundary**: `‖E₄‖ < ‖T‖⁹`. -/
theorem bdry_err (ub : ‖b‖ = 1) (uh : ‖a + X‖ = 1) (uX : ‖X‖ = 1) (uX1 : ‖1 + X‖ = 1)
    (iY0 : ‖Y0of a b d X Y‖ ≤ 1)
    (udq : ‖dqW b (a + X) X (Y0of a b d X Y)‖ = 1) (hT0 : 0 < ‖Tof a b d X Y‖)
    (hT1 : ‖Tof a b d X Y‖ < 1) (hDT : ‖hessDet a b d X Y‖ = ‖Tof a b d X Y‖ ^ 2)
    (hLT : ‖Lof a b d B C X Y‖ < ‖Tof a b d X Y‖)
    (iU : ‖hessDet a b d X Y * B‖ ≤ ‖Lof a b d B C X Y‖)
    (iV : ‖hessDet a b d X Y * C‖ ≤ ‖Lof a b d B C X Y‖)
    (hZ : ‖Wof a b d X Y / Tof a b d X Y ^ 2 - 1‖ < 1) :
    ‖eval (ptOf a b d B C X Y) (errN 4)‖ < ‖Tof a b d X Y‖ ^ 9 := by
  have hh : a + X ≠ 0 := Iface22.ne_of_unit uh
  have ib : ‖b‖ ≤ 1 := le_of_eq ub
  have ih : ‖a + X‖ ≤ 1 := le_of_eq uh
  have ihi : ‖(a + X)⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, uh, inv_one])
  have iX : ‖X‖ ≤ 1 := le_of_eq uX
  have iq : ‖qof a b d X Y‖ ≤ 1 := int_q ib ih iX iY0
  have nT : ‖Tof a b d X Y‖ = ‖qof a b d X Y‖ := norm_Tof a b d X Y
  have iD : ‖hessDet a b d X Y‖ ≤ 1 := by
    rw [hDT]
    exact pow_le_one₀ (norm_nonneg _) hT1.le
  have hL1 : ‖Lof a b d B C X Y‖ ≤ 1 := le_trans hLT.le hT1.le
  have iU1 : ‖hessDet a b d X Y * B‖ ≤ 1 := le_trans iU hL1
  have iV1 : ‖hessDet a b d X Y * C‖ ≤ 1 := le_trans iV hL1
  have hTne : Tof a b d X Y ≠ 0 := norm_pos_iff.mp hT0
  -- the facts from the checks, for an opaque `e = E₄`
  obtain ⟨-, -, hint, hwt, hd, huv⟩ := wt_facts (wtChk_ok (j := 4) (by decide))
  have hk := bdryChk_ok
  unfold bdryChk at hk
  obtain ⟨e, he⟩ : ∃ e : QPoly, e = errN 4 := ⟨_, rfl⟩
  rw [← he] at hk hint hwt hd huv ⊢
  unfold chkB at hk
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, kint⟩, kcls⟩ := hk
  -- the point
  obtain ⟨w, hw⟩ : ∃ w : ℕ → C7, w = ptOf a b d B C X Y := ⟨_, rfl⟩
  rw [← hw]
  have w0 : w 0 = a + X := by rw [hw, ptOf_0]
  have w2 : w 2 = qof a b d X Y := by rw [hw, ptOf_2]
  have w30 : w 30 = b := by rw [hw, ptOf_30]
  have w31 : w 31 = X := by rw [hw, ptOf_31]
  have w32 : w 32 = Y0of a b d X Y := by rw [hw, ptOf_32]
  have w33 : w 33 = hessDet a b d X Y := by rw [hw, ptOf_33]
  have hw1 : ∀ i, ‖w i‖ ≤ 1 := by
    rw [hw]
    unfold ptOf
    exact fun i => Iface22.ptW_le_all ih ihi iq ib iX iY0 iD iU1 iV1 i
  -- the three parts
  have d1 : eval w e = eval w (e.filter noUV) + eval w (e.filter fun t => !noUV t) :=
    eval_filter_add w noUV e
  have d2 : eval w (e.filter noUV) =
      eval w (sf9 e) + eval w ((e.filter noUV).filter fun t => !is9 t) :=
    eval_filter_add w is9 (e.filter noUV)
  -- the terms with `U` or `V`
  have buv : ‖eval w (e.filter fun t => !noUV t)‖ ≤
      ‖Tof a b d X Y‖ ^ 8 * ‖Lof a b d B C X Y‖ := by
    rw [hw]
    unfold ptOf
    refine part_le hint hwt hd huv ih ihi iq ib iX iY0 iD iU iV (by positivity)
      (fun m => m.getD 34 0 + m.getD 35 0 ≠ 0) ?_ ?_
    · intro t ht
      obtain ⟨h1, h2⟩ := List.mem_filter.mp ht
      have h3 : noUV t = false := by simpa using h2
      exact ⟨h1, of_decide_eq_false h3⟩
    · intro m hP hu hD hw9
      have hP' : m.getD 34 0 + m.getD 35 0 ≠ 0 := hP
      unfold wtOf at hw9
      rw [← nT, hDT]
      exact prof_uv (norm_nonneg _) hT1.le (norm_nonneg _) hLT.le (by omega) (by omega)
  -- the shift-free terms of weight at least ten
  have b10 : ‖eval w ((e.filter noUV).filter fun t => !is9 t)‖ ≤ ‖Tof a b d X Y‖ ^ 10 := by
    rw [hw]
    unfold ptOf
    refine part_le hint hwt hd huv ih ihi iq ib iX iY0 iD iU iV (by positivity)
      (fun m => m.getD 34 0 + m.getD 35 0 = 0 ∧ wtOf m ≠ 9) ?_ ?_
    · intro t ht
      obtain ⟨h1, h2⟩ := List.mem_filter.mp ht
      obtain ⟨h3, h4⟩ := List.mem_filter.mp h1
      have h5 : is9 t = false := by simpa using h2
      exact ⟨h3, of_decide_eq_true h4, of_decide_eq_false h5⟩
    · intro m hP hu hD hw9
      have hP1 : m.getD 34 0 + m.getD 35 0 = 0 := hP.1
      have hP2 : wtOf m ≠ 9 := hP.2
      unfold wtOf at hw9 hP2
      rw [← nT, hDT, hP1, pow_zero, mul_one]
      exact prof_sf (norm_nonneg _) hT1.le (by omega)
  -- the shift-free terms of weight nine
  have s1 : eval w (sf9 e) = eval w (B1 e) + eval w (r1 e) := eval_filter_add w (dIs 1) (sf9 e)
  have s2 : eval w (r1 e) = eval w (B2 e) + eval w (r2 e) := eval_filter_add w (dIs 2) (r1 e)
  have s3 : eval w (r2 e) = eval w (B3 e) + eval w (B4 e) := eval_filter_add w (dIs 3) (r2 e)
  have a1 : eval w (B1 e) = w 33 ^ 1 * (w 2 ^ 7 * eval w (Al 1 (B1 e))) := eval_B w k1
  have a2 : eval w (B2 e) = w 33 ^ 2 * (w 2 ^ 5 * eval w (Al 2 (B2 e))) := eval_B w k2
  have a3 : eval w (B3 e) = w 33 ^ 3 * (w 2 ^ 3 * eval w (Al 3 (B3 e))) := eval_B w k3
  have a4 : eval w (B4 e) = w 33 ^ 4 * (w 2 ^ 1 * eval w (Al 4 (B4 e))) := eval_B w k4
  have hS : eval w (sf9 e) =
      hessDet a b d X Y ^ 1 * (qof a b d X Y ^ 7 * eval w (Al 1 (B1 e))) +
        (hessDet a b d X Y ^ 2 * (qof a b d X Y ^ 5 * eval w (Al 2 (B2 e))) +
          (hessDet a b d X Y ^ 3 * (qof a b d X Y ^ 3 * eval w (Al 3 (B3 e))) +
            hessDet a b d X Y ^ 4 * (qof a b d X Y ^ 1 * eval w (Al 4 (B4 e))))) := by
    rw [s1, s2, s3, a1, a2, a3, a4, w33, w2]
  have eR := eval_Rof w e
  rw [w30, w0, w31, w32] at eR
  have sR : ‖eval w (Rof e)‖ < 1 := by
    have e1 : eval w (nR e) = eval w (Rof e) := by
      unfold nR
      rw [eval_normalize, hw, nf_at hh]
    rw [← e1]
    have hb : ‖eval w (nR e)‖ ≤ max 7⁻¹ ‖qof a b d X Y‖ := by
      refine norm_eval_cls (μ := ‖qof a b d X Y‖) hw1 (norm_nonneg _) iq (by decide) ?_ kint
        kcls (le_trans (by norm_num) (le_max_left _ _)) fun vd hvd => ?_
      · intro i hi
        have hi2 : i = 2 := by simpa using hi
        exact le_of_eq (by rw [hi2, w2])
      · have hc : vd = (1, 0) ∨ vd = (0, 1) := by simpa using hvd
        rcases hc with h | h
        · rw [h]
          show (7⁻¹ : ℝ) ^ 1 * ‖qof a b d X Y‖ ^ 0 ≤ max 7⁻¹ ‖qof a b d X Y‖
          rw [pow_one, pow_zero, mul_one]
          exact le_max_left _ _
        · rw [h]
          show (7⁻¹ : ℝ) ^ 0 * ‖qof a b d X Y‖ ^ 1 ≤ max 7⁻¹ ‖qof a b d X Y‖
          rw [pow_zero, pow_one, one_mul]
          exact le_max_right _ _
    have hq1 : ‖qof a b d X Y‖ < 1 := by
      rw [← nT]
      exact hT1
    exact lt_of_le_of_lt hb (max_lt (by norm_num) hq1)
  have uH : ‖HW b (a + X) X (Y0of a b d X Y)‖ = 1 := by rw [norm_HW ub uX uX1 uh, udq]
  have hq6 : qof a b d X Y = 6 * Tof a b d X Y := by
    unfold Tof
    ring
  have hWζ : HW b (a + X) X (Y0of a b d X Y) * hessDet a b d X Y =
      Wof a b d X Y / Tof a b d X Y ^ 2 * Tof a b d X Y ^ 2 :=
    (div_mul_cancel₀ (Wof a b d X Y) (pow_ne_zero 2 hTne)).symm
  have b9 : ‖eval w (sf9 e)‖ < ‖Tof a b d X Y‖ ^ 9 :=
    sf9_abs uH hq6 hWζ hS eR (norm_eval_int hw1 _ (int_A k1)) (norm_eval_int hw1 _ (int_A k2))
      (norm_eval_int hw1 _ (int_A k3)) (norm_eval_int hw1 _ (int_A k4)) sR hZ hT0
  -- the sum
  have p10 : ‖Tof a b d X Y‖ ^ 10 < ‖Tof a b d X Y‖ ^ 9 := by
    have h := mul_lt_of_lt_one_right (pow_pos hT0 9) hT1
    have e10 : ‖Tof a b d X Y‖ ^ 10 = ‖Tof a b d X Y‖ ^ 9 * ‖Tof a b d X Y‖ := by ring
    rw [e10]
    exact h
  have puv : ‖Tof a b d X Y‖ ^ 8 * ‖Lof a b d B C X Y‖ < ‖Tof a b d X Y‖ ^ 9 := by
    have h := mul_lt_mul_of_pos_left hLT (pow_pos hT0 8)
    have e9 : ‖Tof a b d X Y‖ ^ 9 = ‖Tof a b d X Y‖ ^ 8 * ‖Tof a b d X Y‖ := by ring
    rw [e9]
    exact h
  rw [d1, d2]
  exact nlt_add (nlt_add b9 (lt_of_le_of_lt b10 p10)) (lt_of_le_of_lt buv puv)

/-! ## Lemma 22.2 at a point -/

/-- **Lemma 22.2 at a point**, for every `k ≥ 1` (`β ≥ 7`): there is no nonsoft point with
`v(D) > k`. -/
theorem deep_chart7 {θ : C7} {β : ℝ} (ub : ‖b‖ = 1) (uh : ‖a + X‖ = 1) (uX : ‖X‖ = 1)
    (uX1 : ‖1 + X‖ = 1) (iY : ‖Y‖ ≤ 1) (hD0 : hessDet a b d X Y ≠ 0) (hβ : 7 ≤ β)
    (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β)
    (hS : ‖b * (θ * B) - (a + X) * (θ * C)‖ = 1) (hdeep : ‖hessDet a b d X Y‖ * β < 1)
    (hreg : ‖qof a b d X Y‖ < 1 → ‖dqW b (a + X) X (Y0of a b d X Y)‖ = 1)
    (hP : ∀ j ∈ [2, 3, 4], Psi a b d B C X Y j = 0) : False := by
  have hβ0 : (0 : ℝ) < β := by linarith
  refine deep_chart ub uh uX uX1 iY hD0 hβ hθ hB hC hS hdeep hreg hP fun heq hLT hZ => ?_
  have iD1 : ‖hessDet a b d X Y‖ < 1 := by
    have h1 := mul_le_mul_of_nonneg_left hβ (norm_nonneg (hessDet a b d X Y))
    linarith [norm_nonneg (hessDet a b d X Y)]
  have ib : ‖b‖ ≤ 1 := le_of_eq ub
  have ih : ‖a + X‖ ≤ 1 := le_of_eq uh
  have iX : ‖X‖ ≤ 1 := le_of_eq uX
  have iY0 : ‖Y0of a b d X Y‖ ≤ 1 := int_Y0 uh iY iD1.le
  have nT : ‖Tof a b d X Y‖ = ‖qof a b d X Y‖ := norm_Tof a b d X Y
  have nL : ‖Lof a b d B C X Y‖ = ‖hessDet a b d X Y‖ * β := norm_Lof uh hθ hS
  have iU : ‖hessDet a b d X Y * B‖ ≤ ‖Lof a b d B C X Y‖ := by
    rw [nL]
    exact norm_DB hB
  have iV : ‖hessDet a b d X Y * C‖ ≤ ‖Lof a b d B C X Y‖ := by
    rw [nL]
    exact norm_DB hC
  have idq : ‖dqW b (a + X) X (Y0of a b d X Y)‖ ≤ 1 := int_dq ib ih iX iY0
  have nW : ‖Wof a b d X Y‖ =
      ‖dqW b (a + X) X (Y0of a b d X Y)‖ * ‖hessDet a b d X Y‖ := by
    unfold Wof
    rw [norm_mul, norm_HW ub uX uX1 uh]
  have hTpos : 0 < ‖Tof a b d X Y‖ := lt_of_le_of_lt (norm_nonneg _) hLT
  -- on the boundary `T` is small, so the point is cubic and `‖W‖ = ‖D‖`
  have hW1 : ‖Wof a b d X Y‖ < 1 := by
    rw [nW]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) idq) iD1
  have hTlt : ‖Tof a b d X Y‖ < 1 :=
    lt_of_sq_lt zero_le_one (by rw [heq, one_pow]; exact hW1)
  have udq := hreg (by rw [← nT]; exact hTlt)
  have nW' : ‖Wof a b d X Y‖ = ‖hessDet a b d X Y‖ := by rw [nW, udq, one_mul]
  have hDT : ‖hessDet a b d X Y‖ = ‖Tof a b d X Y‖ ^ 2 := (heq.trans nW').symm
  have hE := bdry_err (B := B) (C := C) ub uh uX uX1 iY0 udq hTpos hTlt hDT hLT iU iV hZ
  -- `7 ‖E₄‖ < 7 ‖T‖⁹ ≤ ‖T‖⁷ ‖D‖ β`
  rw [nL]
  have h1 : ‖eval (ptOf a b d B C X Y) (errN 4)‖ * 7 < ‖Tof a b d X Y‖ ^ 9 * 7 :=
    mul_lt_mul_of_pos_right hE (by norm_num)
  have h2 : ‖Tof a b d X Y‖ ^ 9 * 7 ≤ ‖Tof a b d X Y‖ ^ 7 * (‖hessDet a b d X Y‖ * β) := by
    rw [hDT]
    have e : ‖Tof a b d X Y‖ ^ 9 * 7 = ‖Tof a b d X Y‖ ^ 7 * (‖Tof a b d X Y‖ ^ 2 * 7) := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hβ (pow_nonneg (norm_nonneg _) 2))
      (pow_nonneg (norm_nonneg _) 7)
  exact lt_of_lt_of_le h1 h2

end NahmDR.Bdry22
