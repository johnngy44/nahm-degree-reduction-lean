import NahmDR.D24Zero
import NahmDR.D24ZeroGenData
import NahmDR.D24ZeroAll

/-!
# The decoupled case `b = 0` for a component of any degree

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4. For `b = 0` and `a, d ≠ 1` no irreducible polynomial of degree at most `2` in `X` and
in `Y` divides both `f_r` and `σ₂` (`zero_all`). In the coordinates `S = X + a`, `T = Y + d` the
polynomial `f_r` is `c_d S³ + c_a T³` up to terms of order at least `4`, and `σ₂` is a nonzero
multiple of `S T` up to terms of order at least `3` (`zero_case_all`).

`dvd_of_dvd_Dpow_mul`, `dvd_sigma2_of_point`, `dvd_sigma3_of_point`: a component of `f_r` through a
point where `D ≠ 0` that divides `Ψ₂` (`Ψ₃`) divides `σ₂` (`σ₃`).
-/

noncomputable section

namespace NahmDR.D24

open Polynomial

/-! ## Components through a point with `D ≠ 0` -/

section Point

variable {a b d B Cq r : ℚ} {G : MvPolynomial (Fin 2) ℚ} {P : Fin 2 → ℝ}

theorem dvd_of_dvd_Dpow_mul (hG : Irreducible G) (hGz : MvPolynomial.aeval P G = 0)
    (hD : MvPolynomial.aeval P (Dxy a b d B Cq) ≠ 0) {k : ℕ} {σ : MvPolynomial (Fin 2) ℚ}
    (h : G ∣ Dxy a b d B Cq ^ k * σ) : G ∣ σ := by
  rcases hG.prime.dvd_or_dvd h with h1 | h1
  · exfalso
    obtain ⟨T, hT⟩ := hG.prime.dvd_of_dvd_pow h1
    apply hD
    rw [hT, map_mul, hGz, zero_mul]
  · exact h1

/-- A component of `f_r` through a point with `D ≠ 0` that divides `Ψ₂` divides `σ₂`. -/
theorem dvd_sigma2_of_point (hG : Irreducible G) (hGz : MvPolynomial.aeval P G = 0)
    (hD : MvPolynomial.aeval P (Dxy a b d B Cq) ≠ 0) (hGf : G ∣ fr a b d B Cq r)
    (hGP : G ∣ Psixy 2 a b d B Cq) : G ∣ sigma2 a b d B Cq r := by
  rw [Psixy_two, Psi2xy_eq a b d B Cq r] at hGP
  exact dvd_of_dvd_Dpow_mul hG hGz hD ((dvd_add_left (hGf.mul_right _)).mp hGP)

/-- A component of `f_r` through a point with `D ≠ 0` that divides `Ψ₃` divides `σ₃`. -/
theorem dvd_sigma3_of_point (hG : Irreducible G) (hGz : MvPolynomial.aeval P G = 0)
    (hD : MvPolynomial.aeval P (Dxy a b d B Cq) ≠ 0) (hGf : G ∣ fr a b d B Cq r)
    (hGP : G ∣ Psixy 3 a b d B Cq) : G ∣ sigma3 a b d B Cq r := by
  rw [Psi3xy_eq a b d B Cq r] at hGP
  exact dvd_of_dvd_Dpow_mul hG hGz hD ((dvd_add_left (hGf.mul_right _)).mp hGP)

end Point

/-- An irreducible polynomial has positive degree in `X` or in `Y`. -/
theorem degreeOf_pos_of_irreducible {G : MvPolynomial (Fin 2) ℚ} (hG : Irreducible G) :
    0 < MvPolynomial.degreeOf 0 G + MvPolynomial.degreeOf 1 G := by
  by_contra hc
  have h0 : MvPolynomial.degreeOf 0 G = 0 := by omega
  have h1 : MvPolynomial.degreeOf 1 G = 0 := by omega
  have e := eq_C_of_degreeOf_eq_zero h0 h1
  have hc0 : MvPolynomial.coeff 0 G ≠ 0 := by
    intro hz
    rw [hz, map_zero] at e
    exact hG.ne_zero e
  apply hG.not_isUnit
  rw [e]
  exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C

/-! ## The coefficients at `b = 0` -/

section Facts

variable (a d B Cq r : ℚ)

/-- The coefficients of `S T`, `S² T`, `S T²` of `f_r` vanish. -/
theorem zero_fr_mixed {i j : ℕ} (hij : i + j ≤ 3) (hi : 0 < i) (hj : 0 < j) :
    ((chi a (-1) d (fr a 0 d B Cq r)).coeff j).coeff i = 0 := by
  have h : (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by omega
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [fr_eq_eval, coeff_coeff_sh_eval, eval_groupAt_zero _ 31 (npt_31 a 0 d B Cq r 0),
      eval_eq_of_eqOK (zeroAt_spec zeroFr11_ok), QPoly.eval_nil]
  · rw [fr_eq_eval, coeff_coeff_sh_eval, eval_groupAt_zero _ 31 (npt_31 a 0 d B Cq r 0),
      eval_eq_of_eqOK (zeroAt_spec zeroFr21_ok), QPoly.eval_nil]
  · rw [fr_eq_eval, coeff_coeff_sh_eval, eval_groupAt_zero _ 31 (npt_31 a 0 d B Cq r 0),
      eval_eq_of_eqOK (zeroAt_spec zeroFr12_ok), QPoly.eval_nil]

/-- The coefficients of order at most `2` of `σ₂` other than that of `S T` vanish. -/
theorem zero_s2_low {i j : ℕ} (hij : i + j ≤ 2) (hne : ¬ (i = 1 ∧ j = 1)) :
    ((chi a (-1) d (sigma2 a 0 d B Cq r)).coeff j).coeff i = 0 := by
  have h : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨
      (i = 2 ∧ j = 0) := by omega
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [sigma2_eq_eval, coeff_coeff_sh_eval, eval_groupAt_zero _ 31 (npt_31 a 0 d B Cq r 0),
      eval_eq_of_eqOK (zeroAt_spec zeroS00_ok), QPoly.eval_nil]
  · rw [sigma2_eq_eval, coeff_coeff_sh_eval, eval_groupAt_zero _ 31 (npt_31 a 0 d B Cq r 0),
      eval_eq_of_eqOK (zeroAt_spec zeroS10_ok), QPoly.eval_nil]
  · rw [sigma2_eq_eval, coeff_coeff_sh_eval, eval_groupAt_zero _ 31 (npt_31 a 0 d B Cq r 0),
      eval_eq_of_eqOK (zeroAt_spec zeroS01_ok), QPoly.eval_nil]
  · rw [sigma2_eq_eval, coeff_coeff_sh_eval, eval_groupAt_zero _ 31 (npt_31 a 0 d B Cq r 0),
      eval_eq_of_eqOK (zeroAt_spec zeroS02_ok), QPoly.eval_nil]
  · exact zero_s20 a d B Cq r

end Facts

/-- **The decoupled case `b = 0`, `a, d ≠ 1`**: no irreducible polynomial of degree at most `2` in
`X` and in `Y` divides `f_r` and `σ₂`. -/
theorem zero_all {a d B Cq r : ℚ} {G : MvPolynomial (Fin 2) ℚ} (ha : 0 < a) (hd : 0 < d)
    (ha1 : a ≠ 1) (hd1 : d ≠ 1) (hG : Irreducible G) (hGf : G ∣ fr a 0 d B Cq r)
    (hGs : G ∣ sigma2 a 0 d B Cq r) (hw : MvPolynomial.degreeOf 0 G ≤ 2)
    (hh : MvPolynomial.degreeOf 1 G ≤ 2) : False := by
  obtain ⟨J, hJ⟩ := hGs
  obtain ⟨L, hL⟩ := hGf
  have hΔ : 0 < a * d - (0 : ℚ) ^ 2 := by
    rw [zero_pow two_ne_zero, sub_zero]
    exact mul_pos ha hd
  have hf0 : fr a 0 d B Cq r ≠ 0 := fr_ne_zero ha hΔ (fun h => ha1 h.2.1)
  have hG0 : G ≠ 0 := hG.ne_zero
  have hL0 : L ≠ 0 := by
    rintro rfl
    exact hf0 (by rw [hL, mul_zero])
  have dL0 : MvPolynomial.degreeOf 0 L ≤ 3 - MvPolynomial.degreeOf 0 G := by
    have e := degreeOf_zero_mul' hG0 hL0
    rw [← hL] at e
    have := (deg_fr a 0 d B Cq r).1
    omega
  have dL1 : MvPolynomial.degreeOf 1 L ≤ 3 - MvPolynomial.degreeOf 1 G := by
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
  refine zero_case_all (PG := chi a (-1) d G) (PL := chi a (-1) d L) (PJ := chi a (-1) d J)
    (ca := 5 / 24 * (a * (a - 1)) ^ 2) (cd := 5 / 24 * (d * (d - 1)) ^ 2)
    (s11 := -5 / 8 * ((a * (a - 1)) ^ 2 * (d * (d - 1)) ^ 2))
    (w := MvPolynomial.degreeOf 0 G) (h := MvPolynomial.degreeOf 1 G) hw hh
    (degreeOf_pos_of_irreducible hG) (natDegree_chi_le a (-1) d G)
    (fun j => natDegree_coeff_chi_le a (-1) d G j)
    ((natDegree_chi_le a (-1) d L).trans dL1)
    (fun j => (natDegree_coeff_chi_le a (-1) d L j).trans dL0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [eL]
    exact zero_axis1 a d B Cq r
  · rw [eL]
    exact zero_axis2 a d B Cq r
  · intro i j hij hi hj
    rw [eL]
    exact zero_fr_mixed a d B Cq r hij hi hj
  · intro i j hij hne
    rw [eJ]
    exact zero_s2_low a d B Cq r hij hne
  · rw [eJ]
    exact zero_s11 a d B Cq r
  · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 ha')
  · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hd')
  · exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 ha') (pow_ne_zero 2 hd'))

end NahmDR.D24
