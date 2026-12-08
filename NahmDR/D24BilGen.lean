import NahmDR.D24Low
import NahmDR.D24BilData
import NahmDR.D24Bil
import NahmDR.D24Loci

/-!
# Common components of degree `(1, 1)`: the generic case and the five loci

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4. Let `G` be an irreducible common component of `f_r`, `σ₂`, `σ₃` of degree `(1, 1)`,
`b ≠ 0`.

* `con0_chi_sigma3`: the value of order `0` of `σ₃` along the determinant conic;
* `bil_setup`: the six identities along the conic for `f_r = G L`, `σ₂ = G J`, `σ₃ = G N`;
* `bil_generic`: for `d ≠ 1` the parameters lie on one of the five loci or in the endpoint family
  `a = 1`, `d = 1 + b²` (`bil_master`);
* `bil_not_dvd_loci`: on each of the five loci `G` does not divide the Nahm relation
  (`bil_loci_no_component`, `bil_diag_no_component`).
-/

noncomputable section

namespace NahmDR.D24

open Polynomial

/-! ## The value of order `0` of `σ₃` -/

section Conic

variable (a b d B Cq r : ℚ)

theorem eval_conT0 :
    QPoly.eval (wZ a b d B Cq r 35) conT0 =
      QPoly.eval (wZ a b d B Cq r 35) s3K * Qc a b d +
        QPoly.eval (wZ a b d B Cq r 35) t3K * Qc1 a b d ^ 2 := by
  refine Polynomial.funext fun x => ?_
  simp only [eval_eval_wZ, eval_add, eval_mul, eval_pow, eval_Qc_eq a b d B Cq r,
    eval_Qc1_eq a b d B Cq r]
  simp only [conT0, QPoly.eval_add, QPoly.eval_mul, QPoly.eval_pow]
  ring

/-- **`σ₃` along the conic**: the term of order `0` is `S₃ Q̂ + T₃ Q̂'²`. -/
theorem con0_chi_sigma3 :
    con0 6 (chi a b d (sigma3 a b d B Cq r)) =
      QPoly.eval (wZ a b d B Cq r 35) s3K * Qc a b d +
        QPoly.eval (wZ a b d B Cq r 35) t3K * Qc1 a b d ^ 2 := by
  rw [sigma3_eq_eval, con0_chi_eval, eval_eq_of_eqOK conS3z_ok, eval_conT0]

theorem pc_facts (hb : b ≠ 0) :
    (pc a b).natDegree ≤ 2 ∧ pc a b ≠ 0 ∧ (pc a b).eval 0 = a * (a - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold pc
    compute_degree
  · obtain ⟨k3, hk3⟩ : ∃ k3 : ℚ, b * k3 = 2 - a :=
      ⟨b⁻¹ * (2 - a), by rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]⟩
    intro h0
    have h := congrArg (eval k3) h0
    simp only [pc, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one, eval_zero] at h
    have e : a + b * k3 = 2 := by linear_combination hk3
    rw [e] at h
    norm_num at h
  · simp only [pc, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one]
    ring

theorem eval_j0K_zero :
    (QPoly.eval (wZ a b d B Cq r 35) j0K).eval 0 = 15 * (a * (a - 1)) := by
  rw [eval_eval_wZ]
  simp only [j0K, c0K, QPoly.eval_add, QPoly.eval_mul, QPoly.eval_smul, QPoly.eval_sub,
    QPoly.eval_pow, QPoly.eval_var, QPoly.eval_const, npt_30, npt_31, npt_35,
    Algebra.algebraMap_self_apply]
  ring

end Conic

/-! ## The identities along the conic -/

section Bil

variable {a b d B Cq r : ℚ} {G : MvPolynomial (Fin 2) ℚ}

/-- **`f_r = G L`, `σ₂ = G J`, `σ₃ = G N` along the conic**, for `G` of degree at most `1` in
`Y`. -/
theorem conic_split_bil {L J N : MvPolynomial (Fin 2) ℚ} (hL : fr a b d B Cq r = G * L)
    (hJ : sigma2 a b d B Cq r = G * J) (hN : sigma3 a b d B Cq r = G * N)
    (hG : MvPolynomial.degreeOf 1 G ≤ 1) (hLd : MvPolynomial.degreeOf 1 L ≤ 2)
    (hJd : MvPolynomial.degreeOf 1 J ≤ 3) (hNd : MvPolynomial.degreeOf 1 N ≤ 5) :
    (con0 1 (chi a b d G) * con0 2 (chi a b d L) = C (-5 / 24 * b ^ 3) * Qc a b d ^ 2 ∧
      con1 1 (chi a b d G) * con0 2 (chi a b d L) +
          con0 1 (chi a b d G) * con1 2 (chi a b d L) =
        C (b ^ 3 / 8) * X * pc a b * Qc1 a b d -
          C (b ^ 3 / 24) * Qc a b d * QPoly.eval (wZ a b d B Cq r 35) j0K ∧
      con0 1 (chi a b d G) * con0 3 (chi a b d J) =
        C (-5 / 21) * (C (7 * b / 10) * (pc a b * Qc1 a b d -
          QPoly.eval (wZ a b d B Cq r 35) eeK * Qc a b d)) ^ 2 +
        Qc a b d * (C (7 / 48 * b ^ 2) * pc a b ^ 2 * Qc2 b d +
          QPoly.eval (wZ a b d B Cq r 35) u1K * Qc a b d +
          QPoly.eval (wZ a b d B Cq r 35) u2K * Qc1 a b d)) ∧
    (con1 1 (chi a b d G) * con0 3 (chi a b d J) +
          con0 1 (chi a b d G) * con1 3 (chi a b d J) =
        -(C (1 / 8 * b ^ 2 * (d * (d - 1))) * X * pc a b ^ 3) +
          QPoly.eval (wZ a b d B Cq r 35) v1K * Qc a b d +
          QPoly.eval (wZ a b d B Cq r 35) v2K * Qc1 a b d +
          QPoly.eval (wZ a b d B Cq r 35) v3K * Qc2 b d ∧
      con0 1 (chi a b d G) * con0 5 (chi a b d N) =
        QPoly.eval (wZ a b d B Cq r 35) s3K * Qc a b d +
          QPoly.eval (wZ a b d B Cq r 35) t3K * Qc1 a b d ^ 2 ∧
      con1 1 (chi a b d G) * con0 5 (chi a b d N) +
          con0 1 (chi a b d G) * con1 5 (chi a b d N) =
        -(C (21 / 640 * b ^ 3) * X * pc a b ^ 4 * Qc2 b d ^ 2) +
          QPoly.eval (wZ a b d B Cq r 35) a3K * Qc a b d +
          QPoly.eval (wZ a b d B Cq r 35) b3K * Qc1 a b d) := by
  have hGd := (natDegree_chi_le a b d G).trans hG
  have hLd' := (natDegree_chi_le a b d L).trans hLd
  have hJd' := (natDegree_chi_le a b d J).trans hJd
  have hNd' := (natDegree_chi_le a b d N).trans hNd
  have eL : chi a b d (fr a b d B Cq r) = chi a b d G * chi a b d L := by
    rw [hL, map_mul]
  have eJ : chi a b d (sigma2 a b d B Cq r) = chi a b d G * chi a b d J := by
    rw [hJ, map_mul]
  have eN : chi a b d (sigma3 a b d B Cq r) = chi a b d G * chi a b d N := by
    rw [hN, map_mul]
  have e1 : con0 3 (chi a b d G * chi a b d L) =
      con0 1 (chi a b d G) * con0 2 (chi a b d L) := con0_mul (M := 1) (N := 2) hGd hLd'
  have e2 : con1 3 (chi a b d G * chi a b d L) =
      con1 1 (chi a b d G) * con0 2 (chi a b d L) + con0 1 (chi a b d G) * con1 2 (chi a b d L) :=
    con1_mul (M := 1) (N := 2) hGd hLd'
  have e3 : con0 4 (chi a b d G * chi a b d J) =
      con0 1 (chi a b d G) * con0 3 (chi a b d J) := con0_mul (M := 1) (N := 3) hGd hJd'
  have e4 : con1 4 (chi a b d G * chi a b d J) =
      con1 1 (chi a b d G) * con0 3 (chi a b d J) + con0 1 (chi a b d G) * con1 3 (chi a b d J) :=
    con1_mul (M := 1) (N := 3) hGd hJd'
  have e5 : con0 6 (chi a b d G * chi a b d N) =
      con0 1 (chi a b d G) * con0 5 (chi a b d N) := con0_mul (M := 1) (N := 5) hGd hNd'
  have e6 : con1 6 (chi a b d G * chi a b d N) =
      con1 1 (chi a b d G) * con0 5 (chi a b d N) + con0 1 (chi a b d G) * con1 5 (chi a b d N) :=
    con1_mul (M := 1) (N := 5) hGd hNd'
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← e1, ← eL, con0_chi_fr]
  · rw [← e2, ← eL, con1_chi_fr]
  · rw [← e3, ← eJ, con0_chi_sigma2]
  · rw [← e4, ← eJ, con1_chi_sigma2]
  · rw [← e5, ← eN, con0_chi_sigma3]
  · rw [← e6, ← eN, con1_chi_sigma3]

/-- The conic coefficients of the cofactors of a common component of degree `(1, 1)`. -/
theorem bil_setup (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) (hb : b ≠ 0) (hG : Irreducible G)
    (hGf : G ∣ fr a b d B Cq r) (hG2 : G ∣ sigma2 a b d B Cq r)
    (hG3 : G ∣ sigma3 a b d B Cq r) (hw : MvPolynomial.degreeOf 0 G = 1)
    (hh : MvPolynomial.degreeOf 1 G = 1) :
    ∃ l0 l1 j0 j1 n0 n1 : ℚ[X], l0.natDegree ≤ 4 ∧
      con0 1 (chi a b d G) * l0 = C (-5 / 24 * b ^ 3) * Qc a b d ^ 2 ∧
      con1 1 (chi a b d G) * l0 + con0 1 (chi a b d G) * l1 =
        C (b ^ 3 / 8) * X * pc a b * Qc1 a b d -
          C (b ^ 3 / 24) * Qc a b d * QPoly.eval (wZ a b d B Cq r 35) j0K ∧
      con0 1 (chi a b d G) * j0 =
        C (-5 / 21) * (C (7 * b / 10) * (pc a b * Qc1 a b d -
          QPoly.eval (wZ a b d B Cq r 35) eeK * Qc a b d)) ^ 2 +
        Qc a b d * (C (7 / 48 * b ^ 2) * pc a b ^ 2 * Qc2 b d +
          QPoly.eval (wZ a b d B Cq r 35) u1K * Qc a b d +
          QPoly.eval (wZ a b d B Cq r 35) u2K * Qc1 a b d) ∧
      con1 1 (chi a b d G) * j0 + con0 1 (chi a b d G) * j1 =
        -(C (1 / 8 * b ^ 2 * (d * (d - 1))) * X * pc a b ^ 3) +
          QPoly.eval (wZ a b d B Cq r 35) v1K * Qc a b d +
          QPoly.eval (wZ a b d B Cq r 35) v2K * Qc1 a b d +
          QPoly.eval (wZ a b d B Cq r 35) v3K * Qc2 b d ∧
      con0 1 (chi a b d G) * n0 =
        QPoly.eval (wZ a b d B Cq r 35) s3K * Qc a b d +
          QPoly.eval (wZ a b d B Cq r 35) t3K * Qc1 a b d ^ 2 ∧
      con1 1 (chi a b d G) * n0 + con0 1 (chi a b d G) * n1 =
        -(C (21 / 640 * b ^ 3) * X * pc a b ^ 4 * Qc2 b d ^ 2) +
          QPoly.eval (wZ a b d B Cq r 35) a3K * Qc a b d +
          QPoly.eval (wZ a b d B Cq r 35) b3K * Qc1 a b d := by
  obtain ⟨N, hN⟩ := hG3
  obtain ⟨J, hJ⟩ := hG2
  obtain ⟨L, hL⟩ := hGf
  have hf0 : fr a b d B Cq r ≠ 0 := fr_ne_zero ha hΔ (fun h => hb h.1)
  have hG0 : G ≠ 0 := hG.ne_zero
  have hL0 : L ≠ 0 := by
    rintro rfl
    exact hf0 (by rw [hL, mul_zero])
  have dL0 : MvPolynomial.degreeOf 0 L ≤ 2 := by
    have e := degreeOf_zero_mul' hG0 hL0
    rw [← hL] at e
    have := (deg_fr a b d B Cq r).1
    omega
  have dL1 : MvPolynomial.degreeOf 1 L ≤ 2 := by
    have e := degreeOf_one_mul hG0 hL0
    rw [← hL] at e
    have := (deg_fr a b d B Cq r).2
    omega
  have dJ1 : MvPolynomial.degreeOf 1 J ≤ 3 := by
    by_cases hJ0 : J = 0
    · rw [hJ0, MvPolynomial.degreeOf_zero]
      exact Nat.zero_le _
    · have e1 := degreeOf_one_mul hG0 hJ0
      rw [← hJ] at e1
      have := (deg_sigma2 a b d B Cq r).2
      omega
  have dN1 : MvPolynomial.degreeOf 1 N ≤ 5 := by
    by_cases hN0 : N = 0
    · rw [hN0, MvPolynomial.degreeOf_zero]
      exact Nat.zero_le _
    · have e1 := degreeOf_one_mul hG0 hN0
      rw [← hN] at e1
      have := (deg_sigma3 a b d B Cq r).2
      omega
  obtain ⟨⟨P1, P2, P3⟩, P4, P5, P6⟩ := conic_split_bil hL hJ hN hh.le dL1 dJ1 dN1
  exact ⟨con0 2 (chi a b d L), con1 2 (chi a b d L), con0 3 (chi a b d J),
    con1 3 (chi a b d J), con0 5 (chi a b d N), con1 5 (chi a b d N),
    (natDegree_con0_chi_le a b d 2 L).trans (by omega), P1, P2, P3, P4, P5, P6⟩

/-- **The generic case of the component of degree `(1, 1)`** (`d ≠ 1`): the five loci or the
endpoint family. -/
theorem bil_generic (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) (hb : b ≠ 0) (hd1 : d ≠ 1)
    (hG : Irreducible G) (hGf : G ∣ fr a b d B Cq r) (hG2 : G ∣ sigma2 a b d B Cq r)
    (hG3 : G ∣ sigma3 a b d B Cq r) (hw : MvPolynomial.degreeOf 0 G = 1)
    (hh : MvPolynomial.degreeOf 1 G = 1) :
    (a = d ∨ (b = a ∧ d = a + 1) ∨ (b = d ∧ a = d + 1) ∨ (a = 1 ∧ b = -1) ∨ (d = 1 ∧ b = -1)) ∨
      (a = 1 ∧ d = 1 + b ^ 2) := by
  have hd0 : 0 < d := by nlinarith [sq_nonneg b]
  obtain ⟨l0, l1, j0, j1, n0, n1, hl0, P1, P2, P3, P4, P5, P6⟩ :=
    bil_setup ha hΔ hb hG hGf hG2 hG3 hw hh
  have hg0 : (con0 1 (chi a b d G)).natDegree ≤ 2 :=
    (natDegree_con0_chi_le a b d 1 G).trans (by omega)
  have hc3 : d * (d - 1) ≠ 0 := mul_ne_zero hd0.ne' (sub_ne_zero.mpr hd1)
  obtain ⟨hpd, hp0, hpe0⟩ := pc_facts a b hb
  have prim := prim_of_layout1 (a := a) (d := d) hb hG hh
  rcases bil_master (c0 := a * (a - 1)) (c1 := b * (2 * a - 1 + b))
      (c2 := b * (2 * d - 1 + b)) (c3 := d * (d - 1)) (β := b) hg0 hl0 P1 P2 P3 P4 P5 P6 hb hc3
      hpd hp0 hpe0 (eval_j0K_zero a b d B Cq r) prim.1 prim.2 with ⟨k, hk, hk1, hpk⟩ | hdvd
  · left
    simp only [pc, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one] at hpk
    exact grid_repeated_root ha hΔ hb hd1 hk hk1 hpk
  · obtain ⟨k1, hk1⟩ : ∃ k1 : ℚ, b * k1 = -a :=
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

/-! ## The five loci -/

/-- The conic value of order `0` of a constant multiple of a polynomial of degree at most
`(1, 1)`. -/
theorem bil_hg {k0 k1 k2 k3 c : ℚ} (hu : bil k0 k1 k2 k3 = G * MvPolynomial.C c) :
    con0 1 (chi a b d G) * C c =
      C (-(b * (k1 - k3 * d))) * X ^ 2 +
        C (k0 - k2 * d - a * (k1 - k3 * d) + b ^ 2 * k3) * X + C (a * b * k3 - b * k2) := by
  rw [← con0_chi_bil, hu, map_mul, chi_C, con0_mul_C]

/-- **On the five loci a common component of degree `(1, 1)` is not the Nahm relation.** -/
theorem bil_not_dvd_loci (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) (hb : b ≠ 0)
    (hG : Irreducible G) (hGf : G ∣ fr a b d B Cq r) (hG2 : G ∣ sigma2 a b d B Cq r)
    (hG3 : G ∣ sigma3 a b d B Cq r) (hw : MvPolynomial.degreeOf 0 G = 1)
    (hh : MvPolynomial.degreeOf 1 G = 1) {k0 k1 k2 k3 : ℚ}
    (hloc : (a = d ∧ k0 = 0 ∧ k1 = 1 ∧ k2 = -1 ∧ k3 = 0) ∨
      (b = a ∧ d = a + 1 ∧ k0 = -1 ∧ k1 = -1 ∧ k2 = 1 ∧ k3 = 0) ∨
      (b = d ∧ a = d + 1 ∧ k0 = -1 ∧ k1 = 1 ∧ k2 = -1 ∧ k3 = 0) ∨
      (a = 1 ∧ b = -1 ∧ k0 = 0 ∧ k1 = 1 ∧ k2 = -1 ∧ k3 = 1) ∨
      (d = 1 ∧ b = -1 ∧ k0 = 0 ∧ k1 = -1 ∧ k2 = 1 ∧ k3 = 1))
    (hne : bil k0 k1 k2 k3 ≠ 0) : ¬ G ∣ bil k0 k1 k2 k3 := by
  rintro ⟨u, hu⟩
  have hG0 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hne (by rw [hu, mul_zero])
  obtain ⟨hb0, hb1⟩ := degreeOf_bil_le k0 k1 k2 k3
  have e0 := degreeOf_zero_mul' hG0 hu0
  rw [← hu] at e0
  have e1 := degreeOf_one_mul hG0 hu0
  rw [← hu] at e1
  have hu' := eq_C_of_degreeOf_eq_zero (q := u) (by omega) (by omega)
  have hc : MvPolynomial.coeff 0 u ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hu'
    exact hu0 hu'
  have hu2 : bil k0 k1 k2 k3 = G * MvPolynomial.C (MvPolynomial.coeff 0 u) := by
    rw [← hu']
    exact hu
  have hg := bil_hg (a := a) (b := b) (d := d) hu2
  obtain ⟨l0, l1, j0, j1, n0, n1, -, P1, P2, P3, -, -, -⟩ :=
    bil_setup ha hΔ hb hG hGf hG2 hG3 hw hh
  have hα : (-5 / 24 * b ^ 3 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hb)
  rcases hloc with ⟨had, hk0, hk1, hk2, hk3⟩ | hloc
  · obtain ⟨-, -, hpe0⟩ := pc_facts a b hb
    have prim := prim_of_layout1 (a := a) (d := d) hb hG hh
    have hQ0 : (cub (a * (a - 1)) (b * (2 * a - 1 + b)) (b * (2 * d - 1 + b))
        (d * (d - 1))).eval 0 = a * (a - 1) := by
      simp only [cub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      ring
    refine bil_diag_no_component (p := pc a b) ha hΔ hb had hα hc hk0 hk1 hk2 hk3 hg P1 rfl ?_
    intro q hq hqg hqQ
    exact (thin_simple_factor
      (thin_cub_derivative (a * (a - 1)) (b * (2 * a - 1 + b)) (b * (2 * d - 1 + b))
        (d * (d - 1))) P1 P2 P3 hb (hpe0.trans hQ0.symm)
      ((eval_j0K_zero a b d B Cq r).trans (by rw [hQ0])) prim.1 prim.2 hq hqg hqQ).1
  · exact bil_loci_no_component ha hΔ hα hc hg P1 hloc

end Bil

end NahmDR.D24
