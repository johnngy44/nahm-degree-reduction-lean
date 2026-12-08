import NahmDR.D24Core
import NahmDR.D24ZeroData
import NahmDR.D24Endpoint

/-!
# The component of degree `(2, 2)`: the decoupled case `b = 0`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4. For `b = 0` and `a, d ≠ 1` no irreducible polynomial of degree `2` in `X` and in `Y`
divides both `f_r` and `Ψ₂` (`core22_zero`): in the coordinates `S = X + a`, `T = Y + d` the
polynomial `f_r` is `(5/24) d² (d - 1)² S³` on `T = 0` and `(5/24) a² (a - 1)² T³` on `S = 0`,
while the coefficient of `S T` of `σ₂` is not zero (`zero_case`).
-/

noncomputable section

namespace NahmDR.D24

open Polynomial

theorem linX_neg_one (a : ℚ) : linX a (-1) = X - C a := by
  unfold linX
  rw [map_neg, map_one]
  ring

/-- If the variable `z` has the value `0`, only the terms without it contribute. -/
theorem eval_groupAt_zero {S : Type*} [CommRing S] [Algebra ℚ S] (v : ℕ → S) (z : ℕ)
    (hz : v z = 0) (q : QPoly) : QPoly.eval v q = QPoly.eval v (Univ.groupAt z 0 q) := by
  rw [eval_eq_sum_groupAt v z q, Finset.sum_eq_single 0]
  · rw [pow_zero, one_mul]
  · intro k _ hk
    rw [hz, zero_pow hk, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

section Shift

variable (a b d B Cq r : ℚ)

theorem eval_vM_sSY : QPoly.eval (vM a b d B Cq r) sSY = (linX d (-1)).map C := by
  rw [linX_neg_one]
  simp [sSY, QPoly.eval_sub, QPoly.eval_var, vM, wZ]

theorem sh_comp_vXYr :
    ⇑(chi a (-1) d) ∘ vXYr a b d B Cq r =
      Function.update (Function.update (vM a b d B Cq r) 36 (QPoly.eval (vM a b d B Cq r) sSY))
        35 (QPoly.eval (Function.update (vM a b d B Cq r) 36
          (QPoly.eval (vM a b d B Cq r) sSY)) sSX) := by
  funext i
  by_cases h35 : i = 35
  · subst h35
    rw [Function.update_self]
    simp [sSX, QPoly.eval_sub, QPoly.eval_var, vM, wZ, vXYr, vXY, chi, linX_neg_one]
  · rw [Function.update_of_ne h35]
    by_cases h36 : i = 36
    · subst h36
      rw [Function.update_self, eval_vM_sSY]
      simp [vXYr, vXY, chi]
    · rw [Function.update_of_ne h36, vM_ne a b d B Cq r h36]
      simp only [Function.comp_apply]
      unfold vXYr wZ vXY
      split_ifs <;> simp_all [chi, Polynomial.algebraMap_apply]

/-- **The shift on a compiled polynomial.** -/
theorem sh_eval (q : QPoly) :
    chi a (-1) d (QPoly.eval (vXYr a b d B Cq r) q) = QPoly.eval (vM a b d B Cq r) (toSh q) := by
  rw [eval_algHom, sh_comp_vXYr, toSh, Univ.eval_normalize, Univ.eval_substVar,
    Univ.eval_normalize, Univ.eval_substVar]

theorem coeff_sh_eval (q : QPoly) (j : ℕ) :
    (chi a (-1) d (QPoly.eval (vXYr a b d B Cq r) q)).coeff j =
      QPoly.eval (wZ a b d B Cq r 35) (Univ.groupAt 36 j (toSh q)) := by
  rw [sh_eval]
  exact coeff_eval (v := vM a b d B Cq r) (w := wZ a b d B Cq r 35) (z := 36)
    (vM_36 a b d B Cq r) (fun i hi => vM_ne a b d B Cq r hi) (toSh q) j

theorem wZ_eq_C {i : ℕ} (hi : i ≠ 35) :
    wZ a b d B Cq r 35 i = C (npt a b d B Cq r 0 i) := by
  unfold npt wZ
  split_ifs <;> simp_all

/-- The coefficient of `Sⁱ Tʲ`. -/
theorem coeff_coeff_sh_eval (q : QPoly) (i j : ℕ) :
    ((chi a (-1) d (QPoly.eval (vXYr a b d B Cq r) q)).coeff j).coeff i =
      QPoly.eval (npt a b d B Cq r 0) (Univ.groupAt 35 i (Univ.groupAt 36 j (toSh q))) := by
  rw [coeff_sh_eval]
  exact coeff_eval (v := wZ a b d B Cq r 35) (w := npt a b d B Cq r 0) (z := 35)
    (wZ_35 a b d B Cq r) (fun i hi => wZ_eq_C a b d B Cq r hi) _ i

end Shift

/-! ## The four facts at `b = 0` -/

section Facts

variable (a d B Cq r : ℚ)

/-- `f_r(S, 0) = (5/24) d² (d - 1)² S³`. -/
theorem zero_axis1 :
    (chi a (-1) d (fr a 0 d B Cq r)).coeff 0 = C (5 / 24 * (d * (d - 1)) ^ 2) * X ^ 3 := by
  rw [fr_eq_eval, coeff_sh_eval]
  refine Polynomial.funext fun x => ?_
  rw [eval_eval_wZ, eval_groupAt_zero _ 31 (npt_31 a 0 d B Cq r x),
    eval_eq_of_eqOK zeroFr1_ok]
  simp only [zR1, c3K, QPoly.eval_smul, QPoly.eval_mul, QPoly.eval_pow, QPoly.eval_sub,
    QPoly.eval_var, QPoly.eval_const, npt_32, npt_35, Algebra.algebraMap_self_apply, eval_mul,
    eval_pow, eval_C, eval_X]
  ring

/-- `f_r(0, T) = (5/24) a² (a - 1)² T³`. -/
theorem zero_axis2 :
    (chi a (-1) d (fr a 0 d B Cq r)).map (evalRingHom 0) =
      C (5 / 24 * (a * (a - 1)) ^ 2) * X ^ 3 := by
  ext n
  rw [coeff_map, coe_evalRingHom, fr_eq_eval, coeff_sh_eval, eval_eval_wZ,
    eval_groupAt_zero _ 31 (npt_31 a 0 d B Cq r 0),
    eval_groupAt_zero _ 35 (npt_35 a 0 d B Cq r 0), coeff_C_mul_X_pow]
  by_cases h3 : n ≤ 3
  · interval_cases n
    · rw [eval_eq_of_eqOK zeroFrA0_ok, QPoly.eval_nil, if_neg (by norm_num)]
    · rw [eval_eq_of_eqOK zeroFrA1_ok, QPoly.eval_nil, if_neg (by norm_num)]
    · rw [eval_eq_of_eqOK zeroFrA2_ok, QPoly.eval_nil, if_neg (by norm_num)]
    · rw [eval_eq_of_eqOK zeroFrA3_ok, if_pos rfl]
      simp only [zR2, c0K, QPoly.eval_smul, QPoly.eval_mul, QPoly.eval_pow, QPoly.eval_sub,
        QPoly.eval_var, QPoly.eval_const, npt_30, Algebra.algebraMap_self_apply]
  · have hn : Univ.groupAt 36 n (toSh frq) = [] :=
      groupAt_eq_nil_of_lt (by rw [zeroFrDeg]; omega)
    have hn3 : n ≠ 3 := by omega
    rw [hn, if_neg hn3]
    rfl

/-- The coefficient of `S²` of `σ₂` vanishes. -/
theorem zero_s20 : ((chi a (-1) d (sigma2 a 0 d B Cq r)).coeff 0).coeff 2 = 0 := by
  rw [sigma2_eq_eval, coeff_coeff_sh_eval, eval_groupAt_zero _ 31 (npt_31 a 0 d B Cq r 0),
    eval_eq_of_eqOK zeroS20_ok, QPoly.eval_nil]

/-- The coefficient of `S T` of `σ₂`. -/
theorem zero_s11 : ((chi a (-1) d (sigma2 a 0 d B Cq r)).coeff 1).coeff 1 =
    -5 / 8 * ((a * (a - 1)) ^ 2 * (d * (d - 1)) ^ 2) := by
  rw [sigma2_eq_eval, coeff_coeff_sh_eval, eval_groupAt_zero _ 31 (npt_31 a 0 d B Cq r 0),
    eval_eq_of_eqOK zeroS11_ok]
  simp only [zR4, c0K, c3K, QPoly.eval_smul, QPoly.eval_mul, QPoly.eval_pow, QPoly.eval_sub,
    QPoly.eval_var, QPoly.eval_const, npt_30, npt_32, Algebra.algebraMap_self_apply]

end Facts

/-- **The decoupled case of the component of degree `(2, 2)`.** -/
theorem core22_zero {a d B Cq r : ℚ} {G : MvPolynomial (Fin 2) ℚ} (ha : 0 < a) (hd : 0 < d)
    (ha1 : a ≠ 1) (hd1 : d ≠ 1) (hG : Irreducible G) (hGf : G ∣ fr a 0 d B Cq r)
    (hGP : G ∣ Psixy 2 a 0 d B Cq) (hw : MvPolynomial.degreeOf 0 G = 2)
    (hh : MvPolynomial.degreeOf 1 G = 2) : False := by
  obtain ⟨J, hJ⟩ := dvd_sigma2_of hG hGf hGP hw
  obtain ⟨L, hL⟩ := hGf
  have hΔ : 0 < a * d - (0 : ℚ) ^ 2 := by
    rw [zero_pow two_ne_zero, sub_zero]
    exact mul_pos ha hd
  have hf0 : fr a 0 d B Cq r ≠ 0 := fr_ne_zero ha hΔ (fun h => ha1 h.2.1)
  have hG0 : G ≠ 0 := hG.ne_zero
  have hL0 : L ≠ 0 := by
    rintro rfl
    exact hf0 (by rw [hL, mul_zero])
  have dL0 : MvPolynomial.degreeOf 0 L ≤ 1 := by
    have e := degreeOf_zero_mul' hG0 hL0
    rw [← hL] at e
    have := (deg_fr a 0 d B Cq r).1
    omega
  have dL1 : MvPolynomial.degreeOf 1 L ≤ 1 := by
    have e := degreeOf_one_mul hG0 hL0
    rw [← hL] at e
    have := (deg_fr a 0 d B Cq r).2
    omega
  have eL : chi a (-1) d G * chi a (-1) d L = chi a (-1) d (fr a 0 d B Cq r) := by
    rw [hL, map_mul]
  have eJ : chi a (-1) d G * chi a (-1) d J = chi a (-1) d (sigma2 a 0 d B Cq r) := by
    rw [hJ, map_mul]
  have ha' : a * (a - 1) ≠ 0 := mul_ne_zero ha.ne' (sub_ne_zero.mpr ha1)
  have hd' : d * (d - 1) ≠ 0 := mul_ne_zero hd.ne' (sub_ne_zero.mpr hd1)
  refine zero_case (PG := chi a (-1) d G) (PL := chi a (-1) d L) (PJ := chi a (-1) d J)
    (ca := 5 / 24 * (a * (a - 1)) ^ 2) (cd := 5 / 24 * (d * (d - 1)) ^ 2)
    (s11 := -5 / 8 * ((a * (a - 1)) ^ 2 * (d * (d - 1)) ^ 2))
    ((natDegree_chi_le a (-1) d G).trans hh.le) ((natDegree_chi_le a (-1) d L).trans dL1)
    ((natDegree_coeff_chi_le a (-1) d G 0).trans hw.le)
    ((natDegree_coeff_chi_le a (-1) d L 0).trans dL0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [eL]
    exact zero_axis1 a d B Cq r
  · rw [eL]
    exact zero_axis2 a d B Cq r
  · rw [eJ]
    exact zero_s20 a d B Cq r
  · rw [eJ]
    exact zero_s11 a d B Cq r
  · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 ha')
  · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hd')
  · exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 ha') (pow_ne_zero 2 hd'))

end NahmDR.D24
