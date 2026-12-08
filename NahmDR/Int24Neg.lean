import NahmDR.Int24Cusp

/-!
# Integral shifts: a place that is not deep has `v(r) ≥ -v(t)`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 15.7. For the
matrix `(tp, 1 + tq; 1 + tq, tg)` with `7`-integral `p, q, g, B, C`, `0 < ‖t‖ < 1`, a unit `X`,
integral `Y`, and `Ψ₁ = r D³`: if `‖t‖ ≤ ‖D‖` then `‖t r‖ ≤ 1` (`nondeep_r`). Indeed

  `h³ Ψ₁ = (5/24) q² + D K̃₁₁ + D² K̃₁₂ + D³ K̃₁₃`

with `‖q‖ ≤ ‖t‖` and `‖K̃₁₁‖ ≤ ‖t‖`, so `‖Ψ₁‖ ≤ ‖D‖²` and `‖r‖ ≤ 1/‖D‖ ≤ 1/‖t‖`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22

namespace NahmDR.Cusp24

/-- `K̃₁₁` has no term of degree zero in `a, β, d`. -/
theorem k11_lo : kLo 0 (kTil 1 1 (Wt22.chartN 1)) = [] := by
  have h := all_facts.1
  simp only [chk1, shapeK, ordOK, Bool.and_eq_true] at h
  obtain ⟨-, -, hlo⟩ := h
  exact of_decide_eq_true (List.all_eq_true.mp hlo 0 (by simp))

/-- A `7`-integral polynomial without a term of degree zero in `a, β, d`. -/
theorem norm_lo0 {w : ℕ → C7} {ε : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h3 : ‖w 3‖ ≤ ε) (h4 : ‖w 4‖ ≤ ε) (h5 : ‖w 5‖ ≤ ε) {K : QPoly} (hint : intOK K = true)
    (hlo : kLo 0 K = []) : ‖eval w K‖ ≤ ε := by
  refine BP.norm_eval_le hε0 _ fun s hs => ?_
  have hsi : ¬ 7 ∣ s.2.den := of_decide_eq_true (List.all_eq_true.mp hint s hs)
  refine ⟨hsi, ?_⟩
  have hd : 1 ≤ sdegL [3, 4, 5] s.1 := by
    by_contra hc
    have h0 : sdegL [3, 4, 5] s.1 = 0 := by omega
    have hb : (deg3 s.1 == 0) = true := beq_iff_eq.mpr h0
    have hmem : s ∈ kLo 0 K := List.mem_filter.mpr ⟨hs, hb⟩
    rw [hlo] at hmem
    simp at hmem
  have hL : ∀ i ∈ [3, 4, 5], ‖w i‖ ≤ ε := by
    intro i hi
    have hi' : i = 3 ∨ i = 4 ∨ i = 5 := by simpa using hi
    rcases hi' with rfl | rfl | rfl
    · exact h3
    · exact h4
    · exact h5
  have h1 := Trunc22.norm_evalMon_le_sdeg hw hε0 [3, 4, 5] (by decide) hL s.1
  calc ‖evalMon w s.1‖ ≤ ε ^ sdegL [3, 4, 5] s.1 := h1
    _ ≤ ε ^ 1 := pow_le_pow_of_le_one hε0 hε1 hd
    _ = ε := pow_one ε

/-- **The first equation at a place that is not deep**: `‖t r‖ ≤ 1`. -/
theorem first_bound {t Qv D h r k1 k2 k3 : C7} (hD0 : D ≠ 0) (hnd : ‖t‖ ≤ ‖D‖)
    (nD : ‖D‖ ≤ 1) (nh : ‖h‖ = 1) (hQ : ‖Qv‖ ≤ ‖t‖) (n1 : ‖k1‖ ≤ ‖t‖) (n2 : ‖k2‖ ≤ 1)
    (n3 : ‖k3‖ ≤ 1)
    (e : h ^ 3 * (r * D ^ 3) = 5 / 24 * Qv ^ 2 + D * k1 + D ^ 2 * k2 + D ^ 3 * k3) :
    ‖t * r‖ ≤ 1 := by
  have x0 : 0 < ‖D‖ := norm_pos_iff.mpr hD0
  have b1 : ‖5 / 24 * Qv ^ 2‖ ≤ ‖D‖ ^ 2 := by
    rw [norm_mul, norm_524, one_mul, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hQ.trans hnd) 2
  have b2 : ‖D * k1‖ ≤ ‖D‖ ^ 2 := by
    rw [norm_mul]
    calc ‖D‖ * ‖k1‖ ≤ ‖D‖ * ‖D‖ := mul_le_mul_of_nonneg_left (n1.trans hnd) (norm_nonneg _)
      _ = ‖D‖ ^ 2 := (sq _).symm
  have b3 : ‖D ^ 2 * k2‖ ≤ ‖D‖ ^ 2 := by
    rw [norm_mul, norm_pow]
    calc ‖D‖ ^ 2 * ‖k2‖ ≤ ‖D‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left n2 (sq_nonneg _)
      _ = ‖D‖ ^ 2 := mul_one _
  have b4 : ‖D ^ 3 * k3‖ ≤ ‖D‖ ^ 2 := by
    rw [norm_mul, norm_pow]
    calc ‖D‖ ^ 3 * ‖k3‖ ≤ ‖D‖ ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left n3 (pow_nonneg (norm_nonneg _) _)
      _ = ‖D‖ ^ 3 := mul_one _
      _ ≤ ‖D‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) nD (by norm_num)
  have hsum : ‖h ^ 3 * (r * D ^ 3)‖ ≤ ‖D‖ ^ 2 := by
    rw [e]
    exact FlatExtra.nle_add (FlatExtra.nle_add (FlatExtra.nle_add b1 b2) b3) b4
  have nl : ‖h ^ 3 * (r * D ^ 3)‖ = ‖r‖ * ‖D‖ ^ 3 := by
    rw [norm_mul, norm_pow, nh, one_pow, one_mul, norm_mul, norm_pow]
  rw [nl] at hsum
  have h2 : ‖D‖ ^ 2 * (‖r‖ * ‖D‖) ≤ ‖D‖ ^ 2 * 1 := by
    rw [mul_one]
    calc ‖D‖ ^ 2 * (‖r‖ * ‖D‖) = ‖r‖ * ‖D‖ ^ 3 := by ring
      _ ≤ ‖D‖ ^ 2 := hsum
  have h3 : ‖r‖ * ‖D‖ ≤ 1 := le_of_mul_le_mul_left h2 (pow_pos x0 2)
  rw [norm_mul]
  calc ‖t‖ * ‖r‖ ≤ ‖D‖ * ‖r‖ := mul_le_mul_of_nonneg_right hnd (norm_nonneg _)
    _ = ‖r‖ * ‖D‖ := mul_comm _ _
    _ ≤ 1 := h3

/-- **Lemma 15.7 at a point**: a place that is not deep has `‖t r‖ ≤ 1`. -/
theorem nondeep_r {t p q g B C X Y r : C7} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (ip : ‖p‖ ≤ 1)
    (iq : ‖q‖ ≤ 1) (ig : ‖g‖ ≤ 1) (iB : ‖B‖ ≤ 1) (iC : ‖C‖ ≤ 1) (hX : ‖X‖ = 1) (hY : ‖Y‖ ≤ 1)
    (hD0 : hessDet (t * p) (1 + t * q) (t * g) X Y ≠ 0)
    (hnd : ‖t‖ ≤ ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖)
    (h1 : Psi (t * p) (1 + t * q) (t * g) B C X Y 1 =
      r * hessDet (t * p) (1 + t * q) (t * g) X Y ^ 3) : ‖t * r‖ ≤ 1 := by
  have it : ‖t‖ ≤ 1 := ht.le
  have nta : ‖t * p‖ ≤ 1 := nmul it ip
  have ntg : ‖t * g‖ ≤ 1 := nmul it ig
  have nb : ‖1 + t * q‖ ≤ 1 := FlatExtra.nle_add n_one (nmul it iq)
  have nβ : ‖1 + t * q - 1‖ ≤ 1 := nsub nb n_one
  obtain ⟨D, hD⟩ : ∃ D : C7, D = hessDet (t * p) (1 + t * q) (t * g) X Y := ⟨_, rfl⟩
  rw [← hD] at hD0 hnd h1
  have nD : ‖D‖ ≤ 1 := by
    rw [hD, hessDet]
    exact nsub (nmul (FlatExtra.nle_add nta hX.le) (FlatExtra.nle_add ntg hY)) (npow nb 2)
  obtain ⟨h, hh⟩ : ∃ h : C7, h = t * p + X := ⟨_, rfl⟩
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
  have hY0b : Y0 = (1 + t * q) * (1 + t * q) * hi - t * g := by
    have gg := f32
    rw [pk32, eval_sY0, pk4, pk26, pk5] at gg
    rw [gg]
    ring
  -- `q = t S`
  obtain ⟨S, hS⟩ : ∃ S : C7, S = g * (t * g - 1) * h ^ 3 -
      (1 + t * q) * (1 + t * q) * (q + 2 * g) * h ^ 2 + (1 + t * q) ^ 3 * (2 * p + q) * h -
      (1 + t * q) ^ 3 * (p * (t * p - 1)) := ⟨_, rfl⟩
  have hQ : Qv = t * S := by
    have gg := f2
    rw [pk2, eval_qP, pk5, pk0, pk4, pk3] at gg
    rw [gg, hS]
    ring
  have iS : ‖S‖ ≤ 1 := by
    rw [hS]
    exact nsub (FlatExtra.nle_add (nsub (nmul (nmul ig (nsub ntg n_one)) (npow ih 3))
      (nmul (nmul (nmul nb nb) (FlatExtra.nle_add iq (nmul n_two ig))) (npow ih 2)))
      (nmul (nmul (npow nb 3) (FlatExtra.nle_add (nmul n_two ip) iq)) ih))
      (nmul (npow nb 3) (nmul ip (nsub nta n_one)))
  have hQle : ‖Qv‖ ≤ ‖t‖ := by
    rw [hQ]
    exact nmul_r iS
  -- the chart point is integral
  have nY0 : ‖Y0‖ ≤ 1 := by
    rw [hY0b]
    exact nsub (nmul (nmul nb nb) nhi.le) ntg
  have hwK : ∀ i, ‖ptK h hi Qv (t * p) (1 + t * q) (t * g) B C X Y0 D i‖ ≤ 1 :=
    ptK_le ih (hQle.trans it) nta nβ ntg iB iC nhi.le nb hX.le nY0 nD (nmul nD iB) (nmul nD iC)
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
  -- the first equation
  obtain ⟨-, -, -, ⟨i11, -, -⟩, ⟨i12, -⟩, ⟨i13, -⟩⟩ := chk1_facts
  have n1 := norm_lo0 hwK (norm_nonneg t) it g3 g4 g5 i11 k11_lo
  have n2 := int_le hwK i12
  have n3 := int_le hwK i13
  have p1 := psi1_id P
  rw [h1] at p1
  exact first_bound hD0 hnd nD nh hQle n1 n2 n3 p1

end NahmDR.Cusp24
