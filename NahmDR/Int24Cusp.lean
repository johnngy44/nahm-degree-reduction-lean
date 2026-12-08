import NahmDR.Cusp24
import NahmDR.Int24Data

/-!
# The cusp equation at a deep place for integral shifts

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 15.6.
For the matrix `(tp, 1 + tq; 1 + tq, tg)` with `7`-integral `p, q, g, B, C`, `0 < ‖t‖ < 1`, a unit
`X` and `Ψ₂ = 0`: at a deep place, `0 < ‖D‖ < ‖t‖`, the cubic `q = h³ Y₀(1 + Y₀) - b³ X(1 + X)`
is smaller than `t` (`second_eq`), because

  `h⁶ Ψ₂ = (5/16) q⁴ + D q² K̃₂₁ + D² K̃₂₂ + D³ K̃₂₃ + D⁴ K̃₂₄ + (terms of degree ≥ 5 in D)`

(`psi2_id`) and all terms but the first are smaller than `‖t‖⁴`. Since
`q = t F(h) + t² E` with `F(h) = (2h + 1)p + (h - h²)q - (h³ + 2h²)g`, this is the cusp equation
`F(h) ≡ 0` (`deep_cusp_int`). No shift pole is used.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22

namespace NahmDR.Cusp24

/-- What `chk2` says. -/
theorem chk2_facts :
    intOK (Wt22.chartN 2) = true ∧ preOK 2 0 (Wt22.chartN 2) = true ∧
      preOK 2 1 (Wt22.chartN 2) = true ∧ preOK 2 2 (Wt22.chartN 2) = true ∧
      preOK 2 3 (Wt22.chartN 2) = true ∧ preOK 2 4 (Wt22.chartN 2) = true ∧
      kTil 2 0 (Wt22.chartN 2) = const nvC (5 / 16) ∧
      intOK (kTil 2 1 (Wt22.chartN 2)) = true ∧ ordGE 1 (kTil 2 1 (Wt22.chartN 2)) = true ∧
      intOK (kTil 2 2 (Wt22.chartN 2)) = true ∧ ordGE 2 (kTil 2 2 (Wt22.chartN 2)) = true ∧
      intOK (kTil 2 3 (Wt22.chartN 2)) = true ∧ ordGE 1 (kTil 2 3 (Wt22.chartN 2)) = true ∧
      intOK (kTil 2 4 (Wt22.chartN 2)) = true := by
  have h : chk2 (Wt22.chartN 2) (kTil 2 0 (Wt22.chartN 2)) (kTil 2 1 (Wt22.chartN 2))
      (kTil 2 2 (Wt22.chartN 2)) (kTil 2 3 (Wt22.chartN 2)) (kTil 2 4 (Wt22.chartN 2)) = true :=
    allChk2_ok
  simp only [chk2, Bool.and_eq_true] at h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, of_decide_eq_true a7, a8, a9, a10, a11, a12, a13, a14⟩

/-! ## The identity -/

section Point

variable {F : Type*} [Field F] [CharZero F]

/-- **The second equation**: `h⁶ Ψ₂ = (5/16) q⁴ + D q² K̃₂₁ + D² K̃₂₂ + D³ K̃₂₃ + D⁴ K̃₂₄` plus the
terms of degree at least five in `D`. -/
theorem psi2_id {a b d B C X Y h hi Y0 D U V q : F}
    (P : Wt22.WPt a b d B C X Y h hi Y0 D U V q) :
    h ^ 6 * Psi a b d B C X Y 2 = 5 / 16 * q ^ 4 +
      D * (q ^ 2 * eval (ptK h hi q a b d B C X Y0 D) (kTil 2 1 (Wt22.chartN 2))) +
      D ^ 2 * eval (ptK h hi q a b d B C X Y0 D) (kTil 2 2 (Wt22.chartN 2)) +
      D ^ 3 * eval (ptK h hi q a b d B C X Y0 D) (kTil 2 3 (Wt22.chartN 2)) +
      D ^ 4 * eval (ptK h hi q a b d B C X Y0 D) (kTil 2 4 (Wt22.chartN 2)) +
      eval (ptK h hi q a b d B C X Y0 D) (restD 5 (Wt22.chartN 2)) := by
  obtain ⟨f0, f2, f31, f32, f30, f34, f35⟩ := ptK_facts P
  obtain ⟨-, p0, p1, p2, p3, p4, k0, -⟩ := chk2_facts
  have hN : eval (ptK h hi q a b d B C X Y0 D) (Wt22.chartN 2) = h ^ 6 * Psi a b d B C X Y 2 :=
    eval_chartN P (by simp)
  obtain ⟨w, hw⟩ : ∃ w : ℕ → F, w = ptK h hi q a b d B C X Y0 D := ⟨_, rfl⟩
  rw [← hw] at f0 f2 f31 f32 f30 f34 f35 hN ⊢
  have w33 : w 33 = D := by rw [hw, pk33]
  have w2 : w 2 = q := by rw [hw, pk2]
  obtain ⟨p, hp⟩ : ∃ p : QPoly, p = Wt22.chartN 2 := ⟨_, rfl⟩
  rw [← hp] at p0 p1 p2 p3 p4 k0 hN ⊢
  have s0 : eval w p = eval w (grpD 0 p) + eval w (restD 1 p) := eval_restD w 0 p
  have s1 : eval w (restD 1 p) = eval w (grpD 1 p) + eval w (restD 2 p) := eval_restD w 1 p
  have s2 : eval w (restD 2 p) = eval w (grpD 2 p) + eval w (restD 3 p) := eval_restD w 2 p
  have s3 : eval w (restD 3 p) = eval w (grpD 3 p) + eval w (restD 4 p) := eval_restD w 3 p
  have s4 : eval w (restD 4 p) = eval w (grpD 4 p) + eval w (restD 5 p) := eval_restD w 4 p
  have g0 := eval_grp w f0 f2 f31 f32 f30 f34 f35 2 0 p p0
  have g1 := eval_grp w f0 f2 f31 f32 f30 f34 f35 2 1 p p1
  have g2 := eval_grp w f0 f2 f31 f32 f30 f34 f35 2 2 p p2
  have g3 := eval_grp w f0 f2 f31 f32 f30 f34 f35 2 3 p p3
  have g4 := eval_grp w f0 f2 f31 f32 f30 f34 f35 2 4 p p4
  have q0 : qExp 2 0 = 4 := rfl
  have q1 : qExp 2 1 = 2 := rfl
  have q2 : qExp 2 2 = 0 := rfl
  have q3 : qExp 2 3 = 0 := rfl
  have q4 : qExp 2 4 = 0 := rfl
  have kv : eval w (kTil 2 0 p) = 5 / 16 := by
    rw [k0, eval_const, algebraMap_F]
    norm_num
  rw [← hN, s0, s1, s2, s3, s4, g0, g1, g2, g3, g4, q0, q1, q2, q3, q4, kv, w33, w2]
  ring

end Point

/-! ## Bounds -/

/-- A `7`-integral polynomial of order at least `o` in `a, β, d`. -/
theorem norm_ordGE {w : ℕ → C7} {ε : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h3 : ‖w 3‖ ≤ ε) (h4 : ‖w 4‖ ≤ ε) (h5 : ‖w 5‖ ≤ ε) {o : ℕ} {K : QPoly}
    (hint : intOK K = true) (hr : ordGE o K = true) : ‖eval w K‖ ≤ ε ^ o := by
  refine BP.norm_eval_le (pow_nonneg hε0 _) _ fun s hs => ?_
  have hr' := hr
  unfold ordGE at hr'
  have hd : o ≤ sdegL [3, 4, 5] s.1 := of_decide_eq_true (List.all_eq_true.mp hr' s hs)
  have hsi : ¬ 7 ∣ s.2.den := of_decide_eq_true (List.all_eq_true.mp hint s hs)
  refine ⟨hsi, ?_⟩
  have hL : ∀ i ∈ [3, 4, 5], ‖w i‖ ≤ ε := by
    intro i hi
    have hi' : i = 3 ∨ i = 4 ∨ i = 5 := by simpa using hi
    rcases hi' with rfl | rfl | rfl
    · exact h3
    · exact h4
    · exact h5
  have h1 := Trunc22.norm_evalMon_le_sdeg hw hε0 [3, 4, 5] (by decide) hL s.1
  exact h1.trans (pow_le_pow_of_le_one hε0 hε1 hd)

/-- The terms of degree at least `n` in `D, U, V` of a `7`-integral polynomial. -/
theorem norm_restD {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) (h34 : w 34 = w 33 * w 6)
    (h35 : w 35 = w 33 * w 7) {p : QPoly} (hint : intOK p = true) (n : ℕ) :
    ‖eval w (restD n p)‖ ≤ ‖w 33‖ ^ n := by
  refine BP.norm_eval_le (pow_nonneg (norm_nonneg _) _) _ fun s hs => ?_
  have hsp : s ∈ p := restD_sub n p s hs
  have hn : n ≤ dTot s.1 := mem_restD n p s hs
  have hsi : ¬ 7 ∣ s.2.den := of_decide_eq_true (List.all_eq_true.mp hint s hsp)
  refine ⟨hsi, ?_⟩
  have k1 := evalMon_D w h34 h35 s.1
  have k3 : ‖evalMon (ptD w) s.1‖ ≤ 1 := norm_evalMonAux_le_one (ptD_le hw) _ 0
  have b1 : ‖w 33‖ ^ dTot s.1 ≤ ‖w 33‖ ^ n := pow_le_pow_of_le_one (norm_nonneg _) (hw 33) hn
  rw [k1, norm_mul, norm_pow]
  calc ‖w 33‖ ^ dTot s.1 * ‖evalMon (ptD w) s.1‖ ≤ ‖w 33‖ ^ n * 1 :=
        mul_le_mul b1 k3 (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
    _ = ‖w 33‖ ^ n := mul_one _

theorem norm_516 : ‖(5 / 16 : C7)‖ = 1 := by
  have a5 : ‖(5 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 5) (by decide)
  have a16 : ‖(16 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 16) (by decide)
  rw [norm_div, a5, a16, div_one]

theorem npow {x : C7} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hx

theorem n_two : ‖(2 : C7)‖ ≤ 1 := le_of_eq C7.norm_two

theorem n_three : ‖(3 : C7)‖ ≤ 1 := by
  have a3 : ‖(3 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 3) (by decide)
  exact le_of_eq a3

/-- **The second equation at a deep place**: `‖q‖ < ‖t‖`. -/
theorem second_eq {t Qv D k1 k2 k3 k4 r5 : C7} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hDt : ‖D‖ < ‖t‖)
    (hQ : ‖Qv‖ ≤ ‖t‖) (n1 : ‖k1‖ ≤ ‖t‖ ^ 1) (n2 : ‖k2‖ ≤ ‖t‖ ^ 2) (n3 : ‖k3‖ ≤ ‖t‖ ^ 1)
    (n4 : ‖k4‖ ≤ 1) (n5 : ‖r5‖ ≤ ‖D‖ ^ 5)
    (e : 0 = 5 / 16 * Qv ^ 4 + D * (Qv ^ 2 * k1) + D ^ 2 * k2 + D ^ 3 * k3 + D ^ 4 * k4 + r5) :
    ‖Qv‖ < ‖t‖ := by
  by_contra hcon
  have hQe : ‖Qv‖ = ‖t‖ := le_antisymm hQ (not_lt.mp hcon)
  have τ0 : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have x0 : 0 ≤ ‖D‖ := norm_nonneg D
  have d2 : ‖D‖ ^ 2 < ‖t‖ ^ 2 := pow_lt_pow_left₀ hDt x0 (by norm_num)
  have d3 : ‖D‖ ^ 3 < ‖t‖ ^ 3 := pow_lt_pow_left₀ hDt x0 (by norm_num)
  have d4 : ‖D‖ ^ 4 < ‖t‖ ^ 4 := pow_lt_pow_left₀ hDt x0 (by norm_num)
  have b1 : ‖D * (Qv ^ 2 * k1)‖ < ‖t‖ ^ 4 := by
    have nl : ‖D * (Qv ^ 2 * k1)‖ = ‖D‖ * (‖t‖ ^ 2 * ‖k1‖) := by
      rw [norm_mul, norm_mul, norm_pow, hQe]
    rw [nl]
    calc ‖D‖ * (‖t‖ ^ 2 * ‖k1‖) ≤ ‖D‖ * (‖t‖ ^ 2 * ‖t‖ ^ 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n1 (sq_nonneg _)) x0
      _ < ‖t‖ * (‖t‖ ^ 2 * ‖t‖ ^ 1) :=
          mul_lt_mul_of_pos_right hDt (mul_pos (pow_pos τ0 2) (pow_pos τ0 1))
      _ = ‖t‖ ^ 4 := by ring
  have b2 : ‖D ^ 2 * k2‖ < ‖t‖ ^ 4 := by
    rw [norm_mul, norm_pow]
    calc ‖D‖ ^ 2 * ‖k2‖ ≤ ‖D‖ ^ 2 * ‖t‖ ^ 2 := mul_le_mul_of_nonneg_left n2 (sq_nonneg _)
      _ < ‖t‖ ^ 2 * ‖t‖ ^ 2 := mul_lt_mul_of_pos_right d2 (pow_pos τ0 2)
      _ = ‖t‖ ^ 4 := by ring
  have b3 : ‖D ^ 3 * k3‖ < ‖t‖ ^ 4 := by
    rw [norm_mul, norm_pow]
    calc ‖D‖ ^ 3 * ‖k3‖ ≤ ‖D‖ ^ 3 * ‖t‖ ^ 1 :=
          mul_le_mul_of_nonneg_left n3 (pow_nonneg x0 _)
      _ < ‖t‖ ^ 3 * ‖t‖ ^ 1 := mul_lt_mul_of_pos_right d3 (pow_pos τ0 1)
      _ = ‖t‖ ^ 4 := by ring
  have b4 : ‖D ^ 4 * k4‖ < ‖t‖ ^ 4 := by
    rw [norm_mul, norm_pow]
    calc ‖D‖ ^ 4 * ‖k4‖ ≤ ‖D‖ ^ 4 * 1 := mul_le_mul_of_nonneg_left n4 (pow_nonneg x0 _)
      _ = ‖D‖ ^ 4 := mul_one _
      _ < ‖t‖ ^ 4 := d4
  have b5 : ‖r5‖ < ‖t‖ ^ 4 := by
    have h54 : ‖D‖ ^ 5 ≤ ‖D‖ ^ 4 :=
      pow_le_pow_of_le_one x0 (hDt.le.trans ht.le) (by norm_num)
    exact lt_of_le_of_lt (n5.trans h54) d4
  have nlead : ‖5 / 16 * Qv ^ 4‖ = ‖t‖ ^ 4 := by
    rw [norm_mul, norm_516, one_mul, norm_pow, hQe]
  have e' : 5 / 16 * Qv ^ 4 +
      (D * (Qv ^ 2 * k1) + D ^ 2 * k2 + D ^ 3 * k3 + D ^ 4 * k4 + r5) = 0 := by
    linear_combination (-1 : C7) * e
  have hlt : ‖D * (Qv ^ 2 * k1) + D ^ 2 * k2 + D ^ 3 * k3 + D ^ 4 * k4 + r5‖ <
      ‖5 / 16 * Qv ^ 4‖ := by
    rw [nlead]
    exact FlatExtra.nlt_add (FlatExtra.nlt_add (FlatExtra.nlt_add (FlatExtra.nlt_add b1 b2) b3)
      b4) b5
  exact Deep22.no_dom e' hlt

/-! ## The cusp equation -/

/-- **The cusp equation at a deep place for integral shifts** (Proposition 15.6): `F(h) ≡ 0`
for `h = tp + X`. -/
theorem deep_cusp_int {t p q g B C X Y : C7} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (ip : ‖p‖ ≤ 1)
    (iq : ‖q‖ ≤ 1) (ig : ‖g‖ ≤ 1) (iB : ‖B‖ ≤ 1) (iC : ‖C‖ ≤ 1) (hX : ‖X‖ = 1)
    (hΨ : Psi (t * p) (1 + t * q) (t * g) B C X Y 2 = 0)
    (hD0 : hessDet (t * p) (1 + t * q) (t * g) X Y ≠ 0)
    (hdeep : ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖ < ‖t‖) :
    ‖(2 * (t * p + X) + 1) * p + ((t * p + X) - (t * p + X) ^ 2) * q -
      ((t * p + X) ^ 3 + 2 * (t * p + X) ^ 2) * g‖ < 1 := by
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have it : ‖t‖ ≤ 1 := ht.le
  obtain ⟨D, hD⟩ : ∃ D : C7, D = hessDet (t * p) (1 + t * q) (t * g) X Y := ⟨_, rfl⟩
  rw [← hD] at hD0 hdeep
  obtain ⟨h, hh⟩ : ∃ h : C7, h = t * p + X := ⟨_, rfl⟩
  rw [← hh]
  -- `h` is a unit
  have nh : ‖h‖ = 1 := by
    have e1 : h - X = t * p := by
      rw [hh]
      ring
    have e : ‖h - X‖ < ‖X‖ := by
      rw [e1, hX]
      exact lt_of_le_of_lt (nmul_r ip) ht
    rw [UCensus.norm_eq_of_sub_lt e, hX]
  have ih : ‖h‖ ≤ 1 := nh.le
  have h0 : h ≠ 0 := by
    intro e
    rw [e, norm_zero] at nh
    exact zero_ne_one nh
  obtain ⟨hi, hhid⟩ : ∃ hi : C7, hi = h⁻¹ := ⟨_, rfl⟩
  have hhi : h * hi = 1 := by
    rw [hhid]
    exact mul_inv_cancel₀ h0
  have nhi : ‖hi‖ = 1 := by rw [hhid, norm_inv, nh, inv_one]
  -- the chart
  obtain ⟨Y0, hY0⟩ : ∃ Y0 : C7, Y0 = Y - D * hi := ⟨_, rfl⟩
  obtain ⟨Qv, hQd⟩ : ∃ Qv : C7, Qv = Wt22.qW (1 + t * q) h X Y0 := ⟨_, rfl⟩
  have hYY : Y0 + D * hi = Y := by
    rw [hY0]
    ring
  have P : Wt22.WPt (t * p) (1 + t * q) (t * g) B C X Y h hi Y0 D (D * B) (D * C) Qv :=
    ⟨hh, hhi, hD, hD0, hYY, rfl, rfl, hQd⟩
  obtain ⟨f0, f2, f31, f32, f30, f34, f35⟩ := ptK_facts P
  have hXe : X = h - t * p := by
    rw [hh]
    ring
  have hY0b : Y0 = (1 + t * q) * (1 + t * q) * hi - t * g := by
    have gg := f32
    rw [pk32, eval_sY0, pk4, pk26, pk5] at gg
    rw [gg]
    ring
  -- `q = t F + t² E`
  obtain ⟨Fh, hF⟩ : ∃ Fh : C7,
      Fh = (2 * h + 1) * p + (h - h ^ 2) * q - (h ^ 3 + 2 * h ^ 2) * g := ⟨_, rfl⟩
  rw [← hF]
  obtain ⟨E, hE⟩ : ∃ E : C7, E = g ^ 2 * h ^ 3 - (2 * q + t * q ^ 2) * (q + 2 * g) * h ^ 2 +
      (3 * q + 3 * t * q ^ 2 + t ^ 2 * q ^ 3) * (2 * p + q) * h -
      p * ((1 + t * q) ^ 3 * p - (3 * q + 3 * t * q ^ 2 + t ^ 2 * q ^ 3)) := ⟨_, rfl⟩
  have hQ : Qv = t * Fh + t ^ 2 * E := by
    have gg := f2
    rw [pk2, eval_qP, pk5, pk0, pk4, pk3] at gg
    rw [gg, hF, hE]
    ring
  have iF : ‖Fh‖ ≤ 1 := by
    rw [hF]
    exact nsub (FlatExtra.nle_add (nmul (FlatExtra.nle_add (nmul n_two ih) n_one) ip)
      (nmul (nsub ih (npow ih 2)) iq))
      (nmul (FlatExtra.nle_add (npow ih 3) (nmul n_two (npow ih 2))) ig)
  have iβ3 : ‖3 * q + 3 * t * q ^ 2 + t ^ 2 * q ^ 3‖ ≤ 1 :=
    FlatExtra.nle_add (FlatExtra.nle_add (nmul n_three iq) (nmul (nmul n_three it) (npow iq 2)))
      (nmul (npow it 2) (npow iq 3))
  have iE : ‖E‖ ≤ 1 := by
    rw [hE]
    exact nsub (FlatExtra.nle_add (nsub (nmul (npow ig 2) (npow ih 3))
      (nmul (nmul (FlatExtra.nle_add (nmul n_two iq) (nmul it (npow iq 2)))
        (FlatExtra.nle_add iq (nmul n_two ig))) (npow ih 2)))
      (nmul (nmul iβ3 (FlatExtra.nle_add (nmul n_two ip) iq)) ih))
      (nmul ip (nsub (nmul (npow (FlatExtra.nle_add n_one (nmul it iq)) 3) ip) iβ3))
  have hQle : ‖Qv‖ ≤ ‖t‖ := by
    have e : Qv = t * (Fh + t * E) := by
      rw [hQ]
      ring
    rw [e]
    exact nmul_r (FlatExtra.nle_add iF (nmul it iE))
  -- the chart point is integral
  have nta : ‖t * p‖ ≤ 1 := nmul it ip
  have ntg : ‖t * g‖ ≤ 1 := nmul it ig
  have nb : ‖1 + t * q‖ ≤ 1 := FlatExtra.nle_add n_one (nmul it iq)
  have nβ : ‖1 + t * q - 1‖ ≤ 1 := nsub nb n_one
  have nX : ‖X‖ ≤ 1 := hX.le
  have nY0 : ‖Y0‖ ≤ 1 := by
    rw [hY0b]
    exact nsub (nmul (nmul nb nb) nhi.le) ntg
  have nD : ‖D‖ ≤ 1 := hdeep.le.trans it
  have hwK : ∀ i, ‖ptK h hi Qv (t * p) (1 + t * q) (t * g) B C X Y0 D i‖ ≤ 1 :=
    ptK_le ih (hQle.trans it) nta nβ ntg iB iC nhi.le nb nX nY0 nD (nmul nD iB) (nmul nD iC)
  have g3 : ‖ptK h hi Qv (t * p) (1 + t * q) (t * g) B C X Y0 D 3‖ ≤ ‖t‖ := by
    rw [pk3]
    exact nmul_r ip
  have g4 : ‖ptK h hi Qv (t * p) (1 + t * q) (t * g) B C X Y0 D 4‖ ≤ ‖t‖ := by
    have e : (1 + t * q - 1 : C7) = t * q := by ring
    rw [pk4, e]
    exact nmul_r iq
  have g5 : ‖ptK h hi Qv (t * p) (1 + t * q) (t * g) B C X Y0 D 5‖ ≤ ‖t‖ := by
    rw [pk5]
    exact nmul_r ig
  -- the second equation
  obtain ⟨ic, -, -, -, -, -, -, i1, o1, i2, o2, i3, o3, i4⟩ := chk2_facts
  have n1 := norm_ordGE hwK (norm_nonneg t) it g3 g4 g5 i1 o1
  have n2 := norm_ordGE hwK (norm_nonneg t) it g3 g4 g5 i2 o2
  have n3 := norm_ordGE hwK (norm_nonneg t) it g3 g4 g5 i3 o3
  have n4 := int_le hwK i4
  have n5 := norm_restD hwK f34 f35 ic 5
  rw [pk33] at n5
  have p2 := psi2_id P
  rw [hΨ, mul_zero] at p2
  have hlt := second_eq ht0 ht hdeep hQle n1 n2 n3 n4 n5 p2
  -- `t F = q - t² E`
  have e : t * Fh = Qv + t ^ 2 * -E := by
    rw [hQ]
    ring
  have b2 : ‖t ^ 2 * -E‖ < ‖t‖ := by
    rw [norm_mul, norm_pow, norm_neg]
    calc ‖t‖ ^ 2 * ‖E‖ ≤ ‖t‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left iE (sq_nonneg _)
      _ = ‖t‖ * ‖t‖ := by ring
      _ < ‖t‖ * 1 := mul_lt_mul_of_pos_left ht htpos
      _ = ‖t‖ := mul_one _
  have h2 : ‖t‖ * ‖Fh‖ < ‖t‖ * 1 := by
    rw [mul_one, ← norm_mul, e]
    exact FlatExtra.nlt_add hlt b2
  exact lt_of_mul_lt_mul_left h2 (norm_nonneg t)

end NahmDR.Cusp24
