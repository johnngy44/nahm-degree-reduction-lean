import NahmDR.D24Chart
import NahmDR.D24Roots

/-!
# The component of degree `(2, 2)`: the generic case

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4. Let `G` be irreducible of degree `2` in `X` and in `Y`, dividing `f_r` and `Ψ₂`, with
`b ≠ 0` and `d ≠ 1`. Then `G` divides `σ₂` (`dvd_sigma2_of`), and the four identities along the
determinant conic (`conic_fr`, `conic_sigma2`) together with the analysis of the roots of the cubic
`Q̂` (`conic_repeated_root`, `conic_squarefree`, `grid_repeated_root`, `grid_simple_roots`) give:
the parameters lie on one of the five loci, or in the endpoint family `a = 1`, `d = 1 + b²`
(`core22_generic`).
-/

noncomputable section

namespace NahmDR.D24

open Polynomial

theorem Dxy_ne_zero (a b d B Cq : ℚ) : Dxy a b d B Cq ≠ 0 := by
  intro h
  have h1 := aeval_eval_vXY_rat a b d B Cq (1 - a) (b * b + 1 - d) Div14.Dq
  rw [eval_Dq_rat] at h1
  have h2 : MvPolynomial.aeval ![1 - a, b * b + 1 - d] (Dxy a b d B Cq) = 0 := by
    rw [h, map_zero]
  unfold Dxy at h2
  rw [h1] at h2
  have e : (a + (1 - a)) * (d + (b * b + 1 - d)) - b * b = (1 : ℚ) := by ring
  rw [e] at h2
  exact one_ne_zero h2

/-- A component of degree `2` in `X` that divides `f_r` and `Ψ₂` divides `σ₂`. -/
theorem dvd_sigma2_of {a b d B Cq r : ℚ} {G : MvPolynomial (Fin 2) ℚ} (hG : Irreducible G)
    (hGf : G ∣ fr a b d B Cq r) (hGP : G ∣ Psixy 2 a b d B Cq)
    (hw : MvPolynomial.degreeOf 0 G = 2) : G ∣ sigma2 a b d B Cq r := by
  rw [Psixy_two, Psi2xy_eq a b d B Cq r] at hGP
  have h1 : G ∣ Dxy a b d B Cq ^ 2 * sigma2 a b d B Cq r :=
    (dvd_add_left (hGf.mul_right _)).mp hGP
  rcases hG.prime.dvd_or_dvd h1 with h | h
  · exfalso
    have h2 := hG.prime.dvd_of_dvd_pow h
    have h3 := (degreeOf_le_of_dvd (Dxy_ne_zero a b d B Cq) h2).1
    have h4 := (deg_Dxy a b d B Cq).1
    omega
  · exact h

/-- **The generic case of the component of degree `(2, 2)`.** -/
theorem core22_generic {a b d B Cq r : ℚ} {G : MvPolynomial (Fin 2) ℚ} (ha : 0 < a)
    (hΔ : 0 < a * d - b ^ 2) (hb : b ≠ 0) (hd1 : d ≠ 1) (hG : Irreducible G)
    (hGf : G ∣ fr a b d B Cq r) (hGP : G ∣ Psixy 2 a b d B Cq)
    (hw : MvPolynomial.degreeOf 0 G = 2) (hh : MvPolynomial.degreeOf 1 G = 2) :
    (a = d ∨ (b = a ∧ d = a + 1) ∨ (b = d ∧ a = d + 1) ∨ (a = 1 ∧ b = -1) ∨ (d = 1 ∧ b = -1)) ∨
      (a = 1 ∧ d = 1 + b ^ 2) := by
  have hd0 : 0 < d := by nlinarith [sq_nonneg b]
  obtain ⟨J, hJ⟩ := dvd_sigma2_of hG hGf hGP hw
  obtain ⟨L, hL⟩ := hGf
  have hf0 : fr a b d B Cq r ≠ 0 := fr_ne_zero ha hΔ (fun h => hb h.1)
  have hG0 : G ≠ 0 := hG.ne_zero
  have hL0 : L ≠ 0 := by
    rintro rfl
    exact hf0 (by rw [hL, mul_zero])
  -- degrees of the cofactors
  have dL0 : MvPolynomial.degreeOf 0 L ≤ 1 := by
    have e := degreeOf_zero_mul' hG0 hL0
    rw [← hL] at e
    have := (deg_fr a b d B Cq r).1
    omega
  have dL1 : MvPolynomial.degreeOf 1 L ≤ 1 := by
    have e := degreeOf_one_mul hG0 hL0
    rw [← hL] at e
    have := (deg_fr a b d B Cq r).2
    omega
  have dJ : MvPolynomial.degreeOf 0 J ≤ 2 ∧ MvPolynomial.degreeOf 1 J ≤ 2 := by
    by_cases hJ0 : J = 0
    · rw [hJ0, MvPolynomial.degreeOf_zero, MvPolynomial.degreeOf_zero]
      exact ⟨Nat.zero_le 2, Nat.zero_le 2⟩
    · have e0 := degreeOf_zero_mul' hG0 hJ0
      have e1 := degreeOf_one_mul hG0 hJ0
      rw [← hJ] at e0 e1
      have := deg_sigma2 a b d B Cq r
      omega
  -- the four identities
  obtain ⟨P1, P2⟩ := conic_fr a b d B Cq r hL hh.le dL1
  obtain ⟨P3, P4⟩ := conic_sigma2 a b d B Cq r hJ hh.le dJ.2
  have hg0 : (con0 2 (chi a b d G)).natDegree ≤ 4 :=
    (natDegree_con0_chi_le a b d 2 G).trans (by omega)
  have hg1 : (con1 2 (chi a b d G)).natDegree ≤ 4 :=
    (natDegree_con1_chi_le a b d 2 G).trans (by omega)
  have hl0 : (con0 1 (chi a b d L)).natDegree ≤ 2 :=
    (natDegree_con0_chi_le a b d 1 L).trans (by omega)
  have hl1 : (con1 1 (chi a b d L)).natDegree ≤ 2 :=
    (natDegree_con1_chi_le a b d 1 L).trans (by omega)
  have hj0 : (con0 2 (chi a b d J)).natDegree ≤ 4 :=
    (natDegree_con0_chi_le a b d 2 J).trans (by omega)
  have hj1 : (con1 2 (chi a b d J)).natDegree ≤ 4 :=
    (natDegree_con1_chi_le a b d 2 J).trans (by omega)
  have hc3 : d * (d - 1) ≠ 0 := mul_ne_zero hd0.ne' (sub_ne_zero.mpr hd1)
  by_cases hdisc : disc3 (a * (a - 1)) (b * (2 * a - 1 + b)) (b * (2 * d - 1 + b))
      (d * (d - 1)) = 0
  · -- a repeated root of the cubic
    left
    obtain ⟨k, hk, hk1⟩ := cubic_repeated_root hc3 hdisc
    by_cases hpk : (a + b * k) * (a + b * k - 1) = 0
    · exact grid_repeated_root ha hΔ hb hd1 hk hk1 hpk
    · exfalso
      have hk0 : k ≠ 0 := by
        rintro rfl
        apply hpk
        linear_combination hk
      have hpe : (pc a b).eval k ≠ 0 := by
        simp only [pc, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one]
        exact hpk
      exact conic_repeated_root (c0 := a * (a - 1)) (c1 := b * (2 * a - 1 + b))
        (c2 := b * (2 * d - 1 + b)) (c3 := d * (d - 1)) (β := b) hg0 hg1 hl0 hl1 hj0 hj1 P1 P2 P3
        P4 hb hc3 hk0 hpe hk hk1
  · -- the cubic is squarefree
    have hpd : (pc a b).natDegree ≤ 2 := by
      unfold pc
      compute_degree
    obtain ⟨k3, hk3⟩ : ∃ k3 : ℚ, b * k3 = 2 - a :=
      ⟨b⁻¹ * (2 - a), by rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]⟩
    have hp0 : pc a b ≠ 0 := by
      intro h0
      have h := congrArg (eval k3) h0
      simp only [pc, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one, eval_zero] at h
      have e : a + b * k3 = 2 := by linear_combination hk3
      rw [e] at h
      norm_num at h
    have hdvd : pc a b ∣ cub (a * (a - 1)) (b * (2 * a - 1 + b)) (b * (2 * d - 1 + b))
        (d * (d - 1)) :=
      conic_squarefree (c0 := a * (a - 1)) (c1 := b * (2 * a - 1 + b))
        (c2 := b * (2 * d - 1 + b)) (c3 := d * (d - 1)) (β := b) hl0 hpd hp0 P1 P3 hb hc3 hdisc
    obtain ⟨k1, hk1⟩ : ∃ k1 : ℚ, b * k1 = -a :=
      ⟨b⁻¹ * (-a), by rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]⟩
    obtain ⟨k2, hk2⟩ : ∃ k2 : ℚ, b * k2 = 1 - a :=
      ⟨b⁻¹ * (1 - a), by rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]⟩
    have e1 : a + b * k1 = 0 := by linear_combination hk1
    have e2 : a + b * k2 = 1 := by linear_combination hk2
    have hp1 : (pc a b).eval k1 = 0 := by
      simp only [pc, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one]
      rw [e1, zero_mul]
    have hp2 : (pc a b).eval k2 = 0 := by
      simp only [pc, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one]
      rw [e2, sub_self, mul_zero]
    have q1 := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hp1
    have q2 := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hp2
    simp only [cub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at q1 q2
    rcases grid_simple_roots ha hΔ hb hd1 e1 e2 q1 q2 with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

end NahmDR.D24
