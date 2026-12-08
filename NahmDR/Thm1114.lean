import NahmDR.Chart2

/-!
# Theorem 11.14: nonunit points lie in the small disc

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Theorem 11.14.

At a nonunit place put `h = M/N` with `M = 7ˢ M₀`, `s ≥ 1`, `7 ∤ M₀ N`. Let `v` be a point of
the nonunit disc, `‖v‖ = 7^{-w}` with `w > 0`, carrying a solution `X` of the first coefficient
equation `λ₁ = r` on the principal branch `(-X)^N = (1 - v)^M`, `‖1 + X‖ = 7^{-u} < 1`. If the
canonical valuation relation `N w = M u` holds, then `w > 1/6` (`w_gt_sixth`), that is,
`7‖v‖⁶ < 1` (`seven_mul_norm_pow_six_lt`). That is the disc of Lemma 11.11.

**Proof.** Put `U = (1 + X)/(h v)`, so `X = h v U − 1` and `‖h v U‖ = 7^{-u}`. The first
equation becomes `P − r h v D₀³ = 0` (`Shift11.first_eq`). If `w ≤ 1/6`, `Depth11.depth_cases`
puts the point in one of the two outer ranges, and both are empty (`Chart1.chart1_absurd`,
`Chart2.chart2_absurd`).

The relation `N w = M u` (Proposition 11.1) is a hypothesis here.
-/

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Depth11 NahmDR.Shift11
  NahmDR.Chart1 NahmDR.Chart2

namespace NahmDR.Thm1114

/-- `N h = 7ˢ M₀` with `7 ∤ N M₀` gives `‖h‖ = 7^{-s}`. -/
theorem norm_h_eq {s M0 N M : ℕ} (hM0 : Nat.Coprime 7 M0) (hN : Nat.Coprime 7 N)
    (hM : M = 7 ^ s * M0) {h : ℤ_[7]} (hNM : (N : ℤ_[7]) * h = M) :
    ‖ιC h‖ = (7 : ℝ) ^ (-(s : ℝ)) := by
  have hN1 : ‖ιC (N : ℤ_[7])‖ = 1 := by rw [map_natCast]; exact C7.norm_natCast_eq_one hN
  have hM1 : ‖ιC (M0 : ℤ_[7])‖ = 1 := by rw [map_natCast]; exact C7.norm_natCast_eq_one hM0
  have h7 : ‖ιC (7 : ℤ_[7])‖ = 7⁻¹ := by rw [map_ofNat]; exact C7.norm_seven
  have hMeq : ((M : ℕ) : ℤ_[7]) = (7 : ℤ_[7]) ^ s * (M0 : ℤ_[7]) := by
    rw [hM]
    norm_num
  have e : ‖ιC (N : ℤ_[7])‖ * ‖ιC h‖ = ‖ιC (7 : ℤ_[7])‖ ^ s * ‖ιC (M0 : ℤ_[7])‖ := by
    rw [← norm_mul, ← map_mul ιC, hNM, hMeq, map_mul ιC, map_pow ιC, norm_mul, norm_pow]
  rw [hN1, hM1, h7, one_mul, mul_one] at e
  rw [e, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 7), Real.rpow_natCast, inv_pow]

/-- **Theorem 11.14.** A nonunit point carrying a solution of the first coefficient equation on
the principal branch has `v₇(v) > 1/6`, given the canonical valuation relation `N w = M u`. -/
theorem w_gt_sixth {s M0 N M : ℕ} (hs : 1 ≤ s) (hM0 : Nat.Coprime 7 M0) (hN : Nat.Coprime 7 N)
    (hM : M = 7 ^ s * M0) (h τ : ℤ_[7]) (hNM : (N : ℤ_[7]) * h = M) (sB sC r : ℚ_[7])
    {v X : C7} {u w : ℝ} (hv : v ≠ 0) (hvw : ‖v‖ = (7 : ℝ) ^ (-w))
    (hXu : ‖1 + X‖ = (7 : ℝ) ^ (-u)) (hw0 : 0 < w) (hX1 : ‖1 + X‖ < 1)
    (hbr : (-X) ^ N = (1 - v) ^ M) (hrel : (N : ℝ) * w = M * u)
    (hdet : hessDet 1 (-ιC h) (ιC τ) X ((1 - v) / v) ≠ 0)
    (hlam : lam 1 (-ιC h) (ιC τ) (ιQ sB) (ιQ sC) X ((1 - v) / v) 1 = ιQ r) : 1 / 6 < w := by
  by_contra hw6
  push_neg at hw6
  have hh := norm_h_eq hM0 hN hM hNM
  have hhne : ιC h ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hh
    linarith [rpow7_pos (-(s : ℝ))]
  -- the chart coordinate `U = (1 + X)/(h v)`
  obtain ⟨U, hUdef⟩ : ∃ U : C7, U = (1 + X) / (ιC h * v) := ⟨_, rfl⟩
  have hXU : X = ιC h * v * U - 1 := by
    have := (eq_div_iff (mul_ne_zero hhne hv)).mp hUdef
    linear_combination (-1 : C7) * this
  have hz : ‖ιC h * v * U‖ = (7 : ℝ) ^ (-u) := by
    rw [← hXu]
    congr 1
    rw [hXU]
    ring
  rw [hXU] at hdet hlam
  have heq := first_eq v U (ιC h) (ιC τ) (1 + (ιC τ - 1) * v)
    (U * (1 + (ιC τ - 1) * v) - ιC h) (ιQ sB) (ιQ sC) (ιQ r) hv hhne rfl rfl hdet hlam
  have hτn : ‖ιC τ‖ ≤ 1 := by rw [norm_ιC]; exact PadicInt.norm_le_one τ
  have hτq : ‖(τ : ℚ_[7])‖ ≤ 1 := by rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one τ
  -- the two outer ranges
  subst hM
  have hbr' : (-X) ^ N = (1 - v) ^ (7 ^ s * M0) := hbr
  have hrel' : (N : ℝ) * w = (7 : ℝ) ^ s * M0 * u := by exact_mod_cast hrel
  rcases depth_cases hs hM0 hN hvw hXu hw0 hX1 hbr' hrel' hw6 with
    ⟨hα0, hα2, hu, hupw, hwk⟩ | ⟨hα, hu2w, humw, hu, hupw, hwk⟩
  · exact chart1_absurd sB sC r hh hτn hvw hz hw0 hα0 hα2 hu hupw hwk heq
  · exact chart2_absurd (h := ιC h) (τ := ιC τ) (h : ℚ_[7]) (τ : ℚ_[7]) sB sC r rfl rfl hs hh
      hτq hvw hz hw0 hα hu2w humw hu hupw hwk heq

/-- **Theorem 11.14**, in the form used by Lemma 11.11: `7‖v‖⁶ < 1`. -/
theorem seven_mul_norm_pow_six_lt {s M0 N M : ℕ} (hs : 1 ≤ s) (hM0 : Nat.Coprime 7 M0)
    (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (h τ : ℤ_[7]) (hNM : (N : ℤ_[7]) * h = M)
    (sB sC r : ℚ_[7]) {v X : C7} {u w : ℝ} (hv : v ≠ 0) (hvw : ‖v‖ = (7 : ℝ) ^ (-w))
    (hXu : ‖1 + X‖ = (7 : ℝ) ^ (-u)) (hw0 : 0 < w) (hX1 : ‖1 + X‖ < 1)
    (hbr : (-X) ^ N = (1 - v) ^ M) (hrel : (N : ℝ) * w = M * u)
    (hdet : hessDet 1 (-ιC h) (ιC τ) X ((1 - v) / v) ≠ 0)
    (hlam : lam 1 (-ιC h) (ιC τ) (ιQ sB) (ιQ sC) X ((1 - v) / v) 1 = ιQ r) :
    7 * ‖v‖ ^ 6 < 1 := by
  have hw := w_gt_sixth hs hM0 hN hM h τ hNM sB sC r hv hvw hXu hw0 hX1 hbr hrel hdet hlam
  rw [hvw, seven_mul_rpow7_pow6]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

end NahmDR.Thm1114
