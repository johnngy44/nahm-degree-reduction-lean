import NahmDR.D24Poly

/-!
# Theorem 4.1: the case `j = 2`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4, proof of Theorem 4.1, in the case where the component `G` of `f_r = R₁ - r D³` through
the Nahm point `P = (x/(1 - x), y/(1 - y))` does not divide `Ψ₂`.

* `exists_irreducible_dvd_of_aeval_eq_zero`: a nonzero polynomial that vanishes at a real point
  has an irreducible factor vanishing there.
* `bound_of_not_dvd`: if `G` is irreducible, `G ∤ σ`, and both vanish at `P`, then `ℚ(x, y)` is a
  number field of degree at most `deg_X G · deg_Y σ + deg_Y G · deg_X σ` (Lemma 4.24, through
  `jointField_finrank_le`).
* `Psi2xy_eq`: `Ψ₂ = D² σ₂ + f_r Φ₂` with `σ₂ = c_{2,0} + r c_{2,1} D² + r² c_{2,2} D⁴` (the proof
  of Corollary 4.25 for `j = 2`); `σ₂` has degree at most `4` in `X` and in `Y`, and `f_r` at
  most `3`.
* `bound_j2`: if `λ₁ = r`, `λ₂ = 0`, `f_r ≠ 0`, and an irreducible factor `G` of `f_r` through `P`
  does not divide `Ψ₂`, then `ℚ(x, y)` is a number field of degree at most `3·4 + 3·4 = 24`.
-/

noncomputable section

namespace NahmDR.D24

open MvPolynomial

/-! ## General facts -/

/-- A nonzero polynomial that vanishes at a real point has an irreducible factor that vanishes
there. -/
theorem exists_irreducible_dvd_of_aeval_eq_zero {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0)
    {P : Fin 2 → ℝ} (hfP : aeval P f = 0) :
    ∃ G : MvPolynomial (Fin 2) ℚ, Irreducible G ∧ G ∣ f ∧ aeval P G = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hf
  have h1 : aeval P (UniqueFactorizationMonoid.factors f).prod = 0 := by
    have h2 := congrArg (aeval P : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℝ) hu
    rw [map_mul, hfP] at h2
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd h (u.isUnit.map (aeval P : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℝ)).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h1
  obtain ⟨G, hG, hGP⟩ := h1
  exact ⟨G, UniqueFactorizationMonoid.irreducible_of_factor G hG,
    UniqueFactorizationMonoid.dvd_of_mem_factors hG, hGP⟩

/-- Degrees of a divisor of a nonzero polynomial. -/
theorem degreeOf_le_of_dvd {G f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) (hGf : G ∣ f) :
    degreeOf 0 G ≤ degreeOf 0 f ∧ degreeOf 1 G ≤ degreeOf 1 f := by
  obtain ⟨Q, rfl⟩ := hGf
  have hG : G ≠ 0 := left_ne_zero_of_mul hf
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hf
  rw [degreeOf_zero_mul' hG hQ, degreeOf_one_mul hG hQ]
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- **The field degree from a curve and a polynomial that it does not divide** (Lemma 4.24,
through `jointField_finrank_le`). -/
theorem bound_of_not_dvd {x y : ℝ} (hx1 : 1 - x ≠ 0) (hy1 : 1 - y ≠ 0)
    {G σ : MvPolynomial (Fin 2) ℚ} (hG : Irreducible G) (hGσ : ¬ G ∣ σ)
    (hGP : aeval ![x / (1 - x), y / (1 - y)] G = 0)
    (hσP : aeval ![x / (1 - x), y / (1 - y)] σ = 0) :
    FiniteDimensional ℚ (jointField x y) ∧
      Module.finrank ℚ (jointField x y) ≤
        degreeOf 0 G * degreeOf 1 σ + degreeOf 1 G * degreeOf 0 σ := by
  have hσ : σ ≠ 0 := by
    rintro rfl
    exact hGσ (dvd_zero G)
  exact jointField_finrank_le hG.ne_zero hσ (hG.isRelPrime_iff_not_dvd.mpr hGσ) hx1 hy1 hGP hσP

/-- `D > 0` at a point with positive coordinates. -/
theorem hessDet_pos {a b d : ℚ} (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) {X₀ Y₀ : ℝ}
    (hX : 0 < X₀) (hY : 0 < Y₀) : 0 < hessDet (a : ℝ) b d X₀ Y₀ := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hΔ' : (0 : ℝ) < (a : ℝ) * d - (b : ℝ) ^ 2 := by exact_mod_cast hΔ
  have hd' : (0 : ℝ) < d := by nlinarith [sq_nonneg (b : ℝ)]
  unfold hessDet
  nlinarith [mul_pos ha' hY, mul_pos hX hY, mul_pos hX hd']

/-! ## `f_r` and `σ₂` -/

/-- `f_r = R₁ - r D³`. -/
def fr (a b d B C r : ℚ) : MvPolynomial (Fin 2) ℚ :=
  R1xy a b d B C - MvPolynomial.C r * Dxy a b d B C ^ 3

/-- `σ₂ = c_{2,0} + r c_{2,1} D² + r² c_{2,2} D⁴` (proof of Corollary 4.25). -/
def sigma2 (a b d B C r : ℚ) : MvPolynomial (Fin 2) ℚ :=
  J2xy a b d B C + MvPolynomial.C r * AGxy a b d B C * Dxy a b d B C ^ 2 +
    MvPolynomial.C (36 / 5 * r ^ 2) * Dxy a b d B C ^ 4

variable (a b d B C r : ℚ)

/-- `Ψ₂ = D² σ₂ + f_r Φ₂`, from Lemma 4.23 and `R₁ = f_r + r D³`. -/
theorem Psi2xy_eq : Psi2xy a b d B C = Dxy a b d B C ^ 2 * sigma2 a b d B C r +
    fr a b d B C r * (MvPolynomial.C (36 / 5 : ℚ) *
      (fr a b d B C r + 2 * MvPolynomial.C r * Dxy a b d B C ^ 3) +
        Dxy a b d B C * AGxy a b d B C) := by
  rw [Psi2xy_div, sigma2, fr, map_mul, map_pow]
  ring

theorem deg_fr : degreeOf 0 (fr a b d B C r) ≤ 3 ∧ degreeOf 1 (fr a b d B C r) ≤ 3 := by
  have key : ∀ j : Fin 2, degreeOf j (R1xy a b d B C) ≤ 3 → degreeOf j (Dxy a b d B C) ≤ 1 →
      degreeOf j (fr a b d B C r) ≤ 3 := by
    intro j hR hD
    have t : degreeOf j (MvPolynomial.C r * Dxy a b d B C ^ 3) ≤ 3 := by
      calc degreeOf j (MvPolynomial.C r * Dxy a b d B C ^ 3)
          ≤ degreeOf j (Dxy a b d B C ^ 3) := degreeOf_C_mul_le _ _ _
        _ ≤ 3 * degreeOf j (Dxy a b d B C) := degreeOf_pow_le _ _ _
        _ ≤ 3 * 1 := Nat.mul_le_mul le_rfl hD
        _ = 3 := by norm_num
    unfold fr
    exact (degreeOf_sub_le _ _ _).trans (max_le hR t)
  exact ⟨key 0 (deg_R1xy a b d B C).1 (deg_Dxy a b d B C).1,
    key 1 (deg_R1xy a b d B C).2 (deg_Dxy a b d B C).2⟩

theorem deg_sigma2 :
    degreeOf 0 (sigma2 a b d B C r) ≤ 4 ∧ degreeOf 1 (sigma2 a b d B C r) ≤ 4 := by
  have key : ∀ j : Fin 2, degreeOf j (J2xy a b d B C) ≤ 4 → degreeOf j (AGxy a b d B C) ≤ 2 →
      degreeOf j (Dxy a b d B C) ≤ 1 → degreeOf j (sigma2 a b d B C r) ≤ 4 := by
    intro j hJ hA hD
    have t2 : degreeOf j (MvPolynomial.C r * AGxy a b d B C * Dxy a b d B C ^ 2) ≤ 4 := by
      calc degreeOf j (MvPolynomial.C r * AGxy a b d B C * Dxy a b d B C ^ 2)
          ≤ degreeOf j (MvPolynomial.C r * AGxy a b d B C) + degreeOf j (Dxy a b d B C ^ 2) :=
            degreeOf_mul_le _ _ _
        _ ≤ degreeOf j (AGxy a b d B C) + 2 * degreeOf j (Dxy a b d B C) :=
            Nat.add_le_add (degreeOf_C_mul_le _ _ _) (degreeOf_pow_le _ _ _)
        _ ≤ 2 + 2 * 1 := Nat.add_le_add hA (Nat.mul_le_mul le_rfl hD)
        _ = 4 := by norm_num
    have t3 : degreeOf j (MvPolynomial.C (36 / 5 * r ^ 2) * Dxy a b d B C ^ 4) ≤ 4 := by
      calc degreeOf j (MvPolynomial.C (36 / 5 * r ^ 2) * Dxy a b d B C ^ 4)
          ≤ degreeOf j (Dxy a b d B C ^ 4) := degreeOf_C_mul_le _ _ _
        _ ≤ 4 * degreeOf j (Dxy a b d B C) := degreeOf_pow_le _ _ _
        _ ≤ 4 * 1 := Nat.mul_le_mul le_rfl hD
        _ = 4 := by norm_num
    unfold sigma2
    exact (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_add_le _ _ _).trans (max_le hJ t2)) t3)
  exact ⟨key 0 (deg_J2xy a b d B C).1 (deg_AGxy a b d B C).1 (deg_Dxy a b d B C).1,
    key 1 (deg_J2xy a b d B C).2 (deg_AGxy a b d B C).2 (deg_Dxy a b d B C).2⟩

/-! ## Values at the Nahm point -/

variable {a b d B C r}

theorem aeval_fr_eq_zero {X₀ Y₀ : ℝ} (hD : hessDet (a : ℝ) b d X₀ Y₀ ≠ 0)
    (h1 : lam (a : ℝ) b d B C X₀ Y₀ 1 = r) : aeval ![X₀, Y₀] (fr a b d B C r) = 0 := by
  have e : (algebraMap ℚ ℝ) r = (r : ℝ) := eq_ratCast _ r
  rw [fr, map_sub, map_mul, map_pow, aeval_R1xy a b d B C X₀ Y₀ hD, aeval_Dxy, aeval_C, e, Psi,
    h1]
  ring

theorem aeval_Psi2xy_eq_zero {X₀ Y₀ : ℝ} (hD : hessDet (a : ℝ) b d X₀ Y₀ ≠ 0)
    (h2 : lam (a : ℝ) b d B C X₀ Y₀ 2 = 0) : aeval ![X₀, Y₀] (Psi2xy a b d B C) = 0 := by
  rw [aeval_Psi2xy a b d B C X₀ Y₀ hD, Psi, h2, mul_zero]

theorem aeval_sigma2_eq_zero {P : Fin 2 → ℝ} (hD : aeval P (Dxy a b d B C) ≠ 0)
    (hf : aeval P (fr a b d B C r) = 0) (hΨ : aeval P (Psi2xy a b d B C) = 0) :
    aeval P (sigma2 a b d B C r) = 0 := by
  have h := congrArg (aeval P : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℝ) (Psi2xy_eq a b d B C r)
  rw [hΨ, map_add, map_mul, map_mul, hf, zero_mul, add_zero, map_pow] at h
  rcases mul_eq_zero.mp h.symm with h' | h'
  · exact absurd h' (pow_ne_zero 2 hD)
  · exact h'

/-! ## The case `j = 2` -/

/-- **Theorem 4.1, the case `j = 2`.** If `λ₁ = r ∈ ℚ` and `λ₂ = 0` at the Nahm point, `f_r ≠ 0`,
and an irreducible factor `G` of `f_r` that vanishes at the Nahm point does not divide `Ψ₂`, then
`ℚ(x, y)` is a number field of degree at most `24`. -/
theorem bound_j2 (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (h1 : lamAt a b d B C x y 1 = r)
    (h2 : lamAt a b d B C x y 2 = 0) (hf : fr a b d B C r ≠ 0) {G : MvPolynomial (Fin 2) ℚ}
    (hG : Irreducible G) (hGf : G ∣ fr a b d B C r)
    (hGP : aeval ![x / (1 - x), y / (1 - y)] G = 0) (hGΨ : ¬ G ∣ Psi2xy a b d B C) :
    FiniteDimensional ℚ (jointField x y) ∧ Module.finrank ℚ (jointField x y) ≤ 24 := by
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  have hD : hessDet (a : ℝ) b d (x / (1 - x)) (y / (1 - y)) ≠ 0 :=
    (hessDet_pos ha hΔ (div_pos hx.1 (sub_pos.mpr hx.2)) (div_pos hy.1 (sub_pos.mpr hy.2))).ne'
  have hfP := aeval_fr_eq_zero hD h1
  have hΨP := aeval_Psi2xy_eq_zero hD h2
  have hDP : aeval ![x / (1 - x), y / (1 - y)] (Dxy a b d B C) ≠ 0 := by
    rw [aeval_Dxy]
    exact hD
  have hσP := aeval_sigma2_eq_zero hDP hfP hΨP
  have hGσ : ¬ G ∣ sigma2 a b d B C r := by
    intro h
    apply hGΨ
    rw [Psi2xy_eq a b d B C r]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hGf _)
  obtain ⟨hfin, hdim⟩ := bound_of_not_dvd hx1 hy1 hG hGσ hGP hσP
  refine ⟨hfin, hdim.trans ?_⟩
  obtain ⟨hG0, hG1⟩ := degreeOf_le_of_dvd hf hGf
  obtain ⟨hf0, hf1⟩ := deg_fr a b d B C r
  obtain ⟨hs0, hs1⟩ := deg_sigma2 a b d B C r
  calc degreeOf 0 G * degreeOf 1 (sigma2 a b d B C r) +
        degreeOf 1 G * degreeOf 0 (sigma2 a b d B C r)
      ≤ 3 * 4 + 3 * 4 :=
        Nat.add_le_add (Nat.mul_le_mul (hG0.trans hf0) hs1) (Nat.mul_le_mul (hG1.trans hf1) hs0)
    _ = 24 := by norm_num

end NahmDR.D24
