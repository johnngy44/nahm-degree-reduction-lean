import NahmDR.D24J3Data

/-!
# Theorem 4.1: the count for `j = 3`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4, proof of Theorem 4.1, the case where the component `G` of `f_r` through the Nahm point
divides `Ψ₂` but not `Ψ₃`.

* `Psi3xy_div`: Lemma 4.23 for `j = 3` in `ℚ[X, Y]`, from `div3Chk_ok`.
* `Psi3xy_eq`: `Ψ₃ = D³ σ₃ + f_r Φ₃` with `σ₃ = c₃₀ + r c₃₁ D² + r² c₃₂ D⁴ + r³ c₃₃ D⁶`, of degree at
  most `6` in `X` and in `Y` (the proof of Corollary 4.25 for `j = 3`).
* `bound_j3`: if `λ₁ = r`, `λ₃ = 0`, and an irreducible factor `G` of `f_r` through the Nahm point
  has degree at most `2` in `X` and in `Y` and does not divide `Ψ₃`, then `ℚ(x, y)` is a number
  field of degree at most `2·6 + 2·6 = 24`.
* `caseJ3_of`: `CaseJ3` follows from the width lemma (`WidthJ2`, Lemma 4.13) and the decoupled
  degenerate cases `b = 0`, `a = 1` or `d = 1` (`DecoupledBound`).
-/

noncomputable section

namespace NahmDR.D24

open MvPolynomial

/-! ## The cofactors in `ℚ[X, Y]` -/

/-- `c₃₀ ∈ ℚ[X, Y]`. -/
def c30xy (a b d B C : ℚ) : MvPolynomial (Fin 2) ℚ := QPoly.eval (vXY a b d B C) c30Q

/-- `c₃₁ ∈ ℚ[X, Y]`. -/
def c31xy (a b d B C : ℚ) : MvPolynomial (Fin 2) ℚ := QPoly.eval (vXY a b d B C) c31Q

/-- `c₃₂ ∈ ℚ[X, Y]`. -/
def c32xy (a b d B C : ℚ) : MvPolynomial (Fin 2) ℚ := QPoly.eval (vXY a b d B C) c32Q

/-- `σ₃ = c₃₀ + r c₃₁ D² + r² c₃₂ D⁴ + r³ c₃₃ D⁶` (proof of Corollary 4.25). -/
def sigma3 (a b d B C r : ℚ) : MvPolynomial (Fin 2) ℚ :=
  c30xy a b d B C + MvPolynomial.C r * c31xy a b d B C * Dxy a b d B C ^ 2 +
    MvPolynomial.C (r ^ 2) * c32xy a b d B C * Dxy a b d B C ^ 4 +
      MvPolynomial.C (2652 / 25 * r ^ 3) * Dxy a b d B C ^ 6

variable (a b d B C r : ℚ)

/-- **Lemma 4.23 for `j = 3`**, as an identity in `ℚ[X, Y]`. -/
theorem Psi3xy_div : Psixy 3 a b d B C =
    MvPolynomial.C (2652 / 25 : ℚ) * R1xy a b d B C ^ 3 +
      c32xy a b d B C * R1xy a b d B C ^ 2 * Dxy a b d B C +
        c31xy a b d B C * R1xy a b d B C * Dxy a b d B C ^ 2 +
          c30xy a b d B C * Dxy a b d B C ^ 3 := by
  have h0 : Univ.normalize (Div14.padM 37 (QPoly.sub (Sj 3) rhs3)) = [] :=
    List.isEmpty_iff.mp div3Chk_ok
  have e := Univ.eval_normalize (vXY a b d B C) (Div14.padM 37 (QPoly.sub (Sj 3) rhs3))
  rw [h0, QPoly.eval_nil, Div14.eval_padM, QPoly.eval_sub] at e
  have e3 : algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (2652 / 25) =
      MvPolynomial.C (2652 / 25 : ℚ) := by
    rw [MvPolynomial.algebraMap_eq]
  simp only [rhs3, R1sqQ, DsqQ, DcubeQ, QPoly.eval_add, QPoly.eval_smul, QPoly.eval_mul, e3] at e
  rw [Psixy, R1xy, Dxy, c30xy, c31xy, c32xy]
  linear_combination -e

/-- `Ψ₃ = D³ σ₃ + f_r Φ₃`, from Lemma 4.23 and `R₁ = f_r + r D³`. -/
theorem Psi3xy_eq : Psixy 3 a b d B C = Dxy a b d B C ^ 3 * sigma3 a b d B C r +
    fr a b d B C r * (MvPolynomial.C (2652 / 25 : ℚ) * (fr a b d B C r ^ 2 +
      3 * MvPolynomial.C r * fr a b d B C r * Dxy a b d B C ^ 3 +
        3 * MvPolynomial.C r ^ 2 * Dxy a b d B C ^ 6) +
      c32xy a b d B C * (fr a b d B C r + 2 * MvPolynomial.C r * Dxy a b d B C ^ 3) *
        Dxy a b d B C + c31xy a b d B C * Dxy a b d B C ^ 2) := by
  rw [Psi3xy_div, sigma3, fr]
  simp only [map_mul, map_pow]
  ring

theorem deg_c32xy : degreeOf 0 (c32xy a b d B C) ≤ 2 ∧ degreeOf 1 (c32xy a b d B C) ≤ 2 :=
  ⟨(degreeOf_eval_le 0 _ wtX (degX_vXY a b d B C) _).trans wdeg_c32.1,
    (degreeOf_eval_le 1 _ wtY (degY_vXY a b d B C) _).trans wdeg_c32.2⟩

theorem deg_c31xy : degreeOf 0 (c31xy a b d B C) ≤ 4 ∧ degreeOf 1 (c31xy a b d B C) ≤ 4 :=
  ⟨(degreeOf_eval_le 0 _ wtX (degX_vXY a b d B C) _).trans wdeg_c31.1,
    (degreeOf_eval_le 1 _ wtY (degY_vXY a b d B C) _).trans wdeg_c31.2⟩

theorem deg_c30xy : degreeOf 0 (c30xy a b d B C) ≤ 6 ∧ degreeOf 1 (c30xy a b d B C) ≤ 6 :=
  ⟨(degreeOf_eval_le 0 _ wtX (degX_vXY a b d B C) _).trans wdeg_c30.1,
    (degreeOf_eval_le 1 _ wtY (degY_vXY a b d B C) _).trans wdeg_c30.2⟩

theorem deg_sigma3 :
    degreeOf 0 (sigma3 a b d B C r) ≤ 6 ∧ degreeOf 1 (sigma3 a b d B C r) ≤ 6 := by
  have key : ∀ j : Fin 2, degreeOf j (c30xy a b d B C) ≤ 6 → degreeOf j (c31xy a b d B C) ≤ 4 →
      degreeOf j (c32xy a b d B C) ≤ 2 → degreeOf j (Dxy a b d B C) ≤ 1 →
      degreeOf j (sigma3 a b d B C r) ≤ 6 := by
    intro j h0 h1 h2 hD
    have t1 : degreeOf j (MvPolynomial.C r * c31xy a b d B C * Dxy a b d B C ^ 2) ≤ 6 := by
      calc degreeOf j (MvPolynomial.C r * c31xy a b d B C * Dxy a b d B C ^ 2)
          ≤ degreeOf j (MvPolynomial.C r * c31xy a b d B C) + degreeOf j (Dxy a b d B C ^ 2) :=
            degreeOf_mul_le _ _ _
        _ ≤ degreeOf j (c31xy a b d B C) + 2 * degreeOf j (Dxy a b d B C) :=
            Nat.add_le_add (degreeOf_C_mul_le _ _ _) (degreeOf_pow_le _ _ _)
        _ ≤ 4 + 2 * 1 := Nat.add_le_add h1 (Nat.mul_le_mul le_rfl hD)
        _ = 6 := by norm_num
    have t2 : degreeOf j (MvPolynomial.C (r ^ 2) * c32xy a b d B C * Dxy a b d B C ^ 4) ≤ 6 := by
      calc degreeOf j (MvPolynomial.C (r ^ 2) * c32xy a b d B C * Dxy a b d B C ^ 4)
          ≤ degreeOf j (MvPolynomial.C (r ^ 2) * c32xy a b d B C) +
              degreeOf j (Dxy a b d B C ^ 4) :=
            degreeOf_mul_le _ _ _
        _ ≤ degreeOf j (c32xy a b d B C) + 4 * degreeOf j (Dxy a b d B C) :=
            Nat.add_le_add (degreeOf_C_mul_le _ _ _) (degreeOf_pow_le _ _ _)
        _ ≤ 2 + 4 * 1 := Nat.add_le_add h2 (Nat.mul_le_mul le_rfl hD)
        _ = 6 := by norm_num
    have t3 : degreeOf j (MvPolynomial.C (2652 / 25 * r ^ 3) * Dxy a b d B C ^ 6) ≤ 6 := by
      calc degreeOf j (MvPolynomial.C (2652 / 25 * r ^ 3) * Dxy a b d B C ^ 6)
          ≤ degreeOf j (Dxy a b d B C ^ 6) := degreeOf_C_mul_le _ _ _
        _ ≤ 6 * degreeOf j (Dxy a b d B C) := degreeOf_pow_le _ _ _
        _ ≤ 6 * 1 := Nat.mul_le_mul le_rfl hD
        _ = 6 := by norm_num
    unfold sigma3
    exact (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_add_le _ _ _).trans
      (max_le ((degreeOf_add_le _ _ _).trans (max_le h0 t1)) t2)) t3)
  exact ⟨key 0 (deg_c30xy a b d B C).1 (deg_c31xy a b d B C).1 (deg_c32xy a b d B C).1
      (deg_Dxy a b d B C).1,
    key 1 (deg_c30xy a b d B C).2 (deg_c31xy a b d B C).2 (deg_c32xy a b d B C).2
      (deg_Dxy a b d B C).2⟩

/-! ## Values at the Nahm point -/

variable {a b d B C r}

theorem aeval_Psi3xy_eq_zero {X₀ Y₀ : ℝ} (hD : hessDet (a : ℝ) b d X₀ Y₀ ≠ 0)
    (h3 : lam (a : ℝ) b d B C X₀ Y₀ 3 = 0) : aeval ![X₀, Y₀] (Psixy 3 a b d B C) = 0 := by
  rw [aeval_Psixy (j := 3) (by simp) a b d B C X₀ Y₀ hD, Psi, h3, mul_zero]

theorem aeval_sigma3_eq_zero {P : Fin 2 → ℝ} (hD : aeval P (Dxy a b d B C) ≠ 0)
    (hf : aeval P (fr a b d B C r) = 0) (hΨ : aeval P (Psixy 3 a b d B C) = 0) :
    aeval P (sigma3 a b d B C r) = 0 := by
  have h := congrArg (aeval P : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℝ) (Psi3xy_eq a b d B C r)
  rw [hΨ, map_add, map_mul, map_mul, hf, zero_mul, add_zero, map_pow] at h
  rcases mul_eq_zero.mp h.symm with h' | h'
  · exact absurd h' (pow_ne_zero 3 hD)
  · exact h'

/-! ## The count for `j = 3` -/

/-- **Theorem 4.1, the count for `j = 3`.** If `λ₁ = r` and `λ₃ = 0` at the Nahm point, and an
irreducible factor `G` of `f_r` that vanishes there has degree at most `2` in `X` and in `Y` and
does not divide `Ψ₃`, then `ℚ(x, y)` is a number field of degree at most `24`. -/
theorem bound_j3 (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (h1 : lamAt a b d B C x y 1 = r)
    (h3 : lamAt a b d B C x y 3 = 0) {G : MvPolynomial (Fin 2) ℚ}
    (hG : Irreducible G) (hGf : G ∣ fr a b d B C r)
    (hGP : aeval ![x / (1 - x), y / (1 - y)] G = 0) (hGΨ : ¬ G ∣ Psixy 3 a b d B C)
    (hw : degreeOf 0 G ≤ 2) (hh : degreeOf 1 G ≤ 2) :
    FiniteDimensional ℚ (jointField x y) ∧ Module.finrank ℚ (jointField x y) ≤ 24 := by
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  have hD : hessDet (a : ℝ) b d (x / (1 - x)) (y / (1 - y)) ≠ 0 :=
    (hessDet_pos ha hΔ (div_pos hx.1 (sub_pos.mpr hx.2)) (div_pos hy.1 (sub_pos.mpr hy.2))).ne'
  have hfP := aeval_fr_eq_zero hD h1
  have hΨP := aeval_Psi3xy_eq_zero hD h3
  have hDP : aeval ![x / (1 - x), y / (1 - y)] (Dxy a b d B C) ≠ 0 := by
    rw [aeval_Dxy]
    exact hD
  have hσP := aeval_sigma3_eq_zero hDP hfP hΨP
  have hGσ : ¬ G ∣ sigma3 a b d B C r := by
    intro h
    apply hGΨ
    rw [Psi3xy_eq a b d B C r]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hGf _)
  obtain ⟨hfin, hdim⟩ := bound_of_not_dvd hx1 hy1 hG hGσ hGP hσP
  refine ⟨hfin, hdim.trans ?_⟩
  obtain ⟨hs0, hs1⟩ := deg_sigma3 a b d B C r
  calc degreeOf 0 G * degreeOf 1 (sigma3 a b d B C r) +
        degreeOf 1 G * degreeOf 0 (sigma3 a b d B C r)
      ≤ 2 * 6 + 2 * 6 := Nat.add_le_add (Nat.mul_le_mul hw hs1) (Nat.mul_le_mul hh hs0)
    _ = 24 := by norm_num

/-! ## `CaseJ3` from the width lemma -/

/-- **The width lemma** (Lemma 4.13) for a component through the Nahm point: outside the
decoupled degenerate cases, a component of `f_r` that divides `Ψ₂` has degree at most `2` in `X`
and in `Y`. -/
def WidthJ2 : Prop :=
  ∀ (a b d B C r : ℚ) (x y : ℝ) (G : MvPolynomial (Fin 2) ℚ), CaseHyp a b d B C r x y G →
    ¬ (b = 0 ∧ (a = 1 ∨ d = 1)) → G ∣ Psixy 2 a b d B C →
    degreeOf 0 G ≤ 2 ∧ degreeOf 1 G ≤ 2

/-- **The decoupled degenerate cases** `b = 0`, `a = 1` or `d = 1` (proof of Theorem 4.1). -/
def DecoupledBound : Prop :=
  ∀ (a b d B C r : ℚ) (x y : ℝ) (G : MvPolynomial (Fin 2) ℚ), CaseHyp a b d B C r x y G →
    b = 0 ∧ (a = 1 ∨ d = 1) → Bound24 x y

theorem caseJ3_of (hW : WidthJ2) (hDec : DecoupledBound) : CaseJ3 := by
  unfold CaseJ3
  intro a b d B C r x y G hyp g2 g3
  by_cases hdec : b = 0 ∧ (a = 1 ∨ d = 1)
  · exact hDec a b d B C r x y G hyp hdec
  obtain ⟨hw, hh⟩ := hW a b d B C r x y G hyp hdec g2
  unfold CaseHyp at hyp
  obtain ⟨ha, hΔ, -, hx, hy, -, -, h1, -, h3, -, hG, hGf, hGP⟩ := hyp
  exact bound_j3 ha hΔ hx hy h1 h3 hG hGf hGP g3 hw hh

end NahmDR.D24
