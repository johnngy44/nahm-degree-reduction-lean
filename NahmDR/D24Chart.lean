import NahmDR.D24Conic
import NahmDR.D24ConicData

/-!
# The determinant conic: the chart

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4, the case of a component of degree `(2, 2)`.

The chart `chi a b d : ℚ[X, Y] → ℚ[κ][μ]`, `X ↦ -a - b κ`, `Y ↦ -d - b μ`, the bridge to the
compiled polynomials (`chi_eval`, `con0_chi_eval`, `con1_chi_eval`) and the four identities along
the conic for factorizations `f_r = G L` and `σ₂ = G J`:

* `conic_fr`: `g₀ ℓ₀ = -(5/24) b³ Q̂²` and `g₁ ℓ₀ + g₀ ℓ₁ = (b³/8) κ p Q̂' - (b³/24) Q̂ J₀`;
* `conic_sigma2`: `g₀ j₀ = -(5/21) θ² + Q̂ (7/48 b² p² Q̂'' + U₁ Q̂ + U₂ Q̂')` and
  `g₁ j₀ + g₀ j₁ = -(1/8) b² d (d - 1) κ p³ + V₁ Q̂ + V₂ Q̂' + V₃ Q̂''`,

where `g₀ = con0 2 (chi G)`, `g₁ = con1 2 (chi G)` and so on.
-/

noncomputable section

namespace NahmDR.D24

open Polynomial

/-! ## The chart -/

/-- `-a - b κ`. -/
def linX (a b : ℚ) : ℚ[X] := -C a - C b * X

/-- The chart `X ↦ -a - b κ`, `Y ↦ -d - b μ`. -/
def chi (a b d : ℚ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ[X][X] :=
  MvPolynomial.aeval ![C (linX a b), (linX d b).map C]

theorem natDegree_linX_le (a b : ℚ) : (linX a b).natDegree ≤ 1 := by
  unfold linX
  compute_degree

theorem chi_monomial (a b d : ℚ) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    chi a b d (MvPolynomial.monomial m c) =
      C (C c * linX a b ^ m 0) * (linX d b ^ m 1).map C := by
  rw [chi, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self_apply, map_mul, map_pow, Polynomial.map_pow]
    ring
  · intro i
    simp

theorem natDegree_chi_le (a b d : ℚ) (p : MvPolynomial (Fin 2) ℚ) :
    (chi a b d p).natDegree ≤ MvPolynomial.degreeOf 1 p := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [chi_monomial]
  refine (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ?_)
  refine (natDegree_pow_le_of_le (m 1) (natDegree_linX_le d b)).trans ?_
  exact (mul_one _).le.trans (MvPolynomial.monomial_le_degreeOf 1 hm)

theorem natDegree_coeff_chi_le (a b d : ℚ) (p : MvPolynomial (Fin 2) ℚ) (j : ℕ) :
    ((chi a b d p).coeff j).natDegree ≤ MvPolynomial.degreeOf 0 p := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, finset_sum_coeff]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [chi_monomial, coeff_C_mul, coeff_map]
  have h1 : (C (MvPolynomial.coeff m p) * linX a b ^ m 0 : ℚ[X]).natDegree ≤ m 0 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    exact (natDegree_pow_le_of_le (m 0) (natDegree_linX_le a b)).trans (mul_one _).le
  exact (natDegree_mul_le_of_le h1 (natDegree_C _).le).trans
    ((Nat.add_zero _).le.trans (MvPolynomial.monomial_le_degreeOf 0 hm))

theorem natDegree_con0_chi_le (a b d : ℚ) (N : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    (con0 N (chi a b d p)).natDegree ≤ MvPolynomial.degreeOf 0 p + N :=
  natDegree_con0_le fun j => natDegree_coeff_chi_le a b d p j

theorem natDegree_con1_chi_le (a b d : ℚ) (N : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    (con1 N (chi a b d p)).natDegree ≤ MvPolynomial.degreeOf 0 p + N :=
  natDegree_con1_le fun j => natDegree_coeff_chi_le a b d p j

/-! ## The bridge to the compiled polynomials -/

/-- The variables in `ℚ[κ][μ]`: `μ` in the slot `36`, the others in `ℚ[κ]`. -/
def vM (a b d B Cq r : ℚ) (i : ℕ) : ℚ[X][X] :=
  if i = 36 then X else C (wZ a b d B Cq r 35 i)

section Bridge

variable (a b d B Cq r : ℚ)

theorem vM_36 : vM a b d B Cq r 36 = X := if_pos rfl

theorem vM_ne {i : ℕ} (h : i ≠ 36) : vM a b d B Cq r i = C (wZ a b d B Cq r 35 i) := if_neg h

theorem wZ_35 : wZ a b d B Cq r 35 35 = X := by simp [wZ]

theorem eval_vM_sKY : QPoly.eval (vM a b d B Cq r) sKY = (linX d b).map C := by
  simp [sKY, QPoly.eval_sub, QPoly.eval_neg, QPoly.eval_mul, QPoly.eval_var, vM, wZ, linX]

theorem chi_comp_vXYr :
    ⇑(chi a b d) ∘ vXYr a b d B Cq r =
      Function.update (Function.update (vM a b d B Cq r) 36 (QPoly.eval (vM a b d B Cq r) sKY))
        35 (QPoly.eval (Function.update (vM a b d B Cq r) 36
          (QPoly.eval (vM a b d B Cq r) sKY)) sKX) := by
  funext i
  by_cases h35 : i = 35
  · subst h35
    rw [Function.update_self]
    simp [sKX, QPoly.eval_sub, QPoly.eval_neg, QPoly.eval_mul, QPoly.eval_var, vM, wZ, vXYr,
      vXY, chi, linX]
  · rw [Function.update_of_ne h35]
    by_cases h36 : i = 36
    · subst h36
      rw [Function.update_self, eval_vM_sKY]
      simp [vXYr, vXY, chi]
    · rw [Function.update_of_ne h36, vM_ne a b d B Cq r h36]
      simp only [Function.comp_apply]
      unfold vXYr wZ vXY
      split_ifs <;> simp_all [chi, Polynomial.algebraMap_apply]

/-- **The chart on a compiled polynomial.** -/
theorem chi_eval (q : QPoly) :
    chi a b d (QPoly.eval (vXYr a b d B Cq r) q) = QPoly.eval (vM a b d B Cq r) (toKM q) := by
  rw [eval_algHom, chi_comp_vXYr, toKM, Univ.eval_normalize, Univ.eval_substVar,
    Univ.eval_normalize, Univ.eval_substVar]

theorem coeff_chi_eval (q : QPoly) (j : ℕ) :
    (chi a b d (QPoly.eval (vXYr a b d B Cq r) q)).coeff j =
      QPoly.eval (wZ a b d B Cq r 35) (Univ.groupAt 36 j (toKM q)) := by
  rw [chi_eval]
  exact coeff_eval (v := vM a b d B Cq r) (w := wZ a b d B Cq r 35) (z := 36)
    (vM_36 a b d B Cq r) (fun i hi => vM_ne a b d B Cq r hi) (toKM q) j

theorem con0_chi_eval (N : ℕ) (q : QPoly) :
    con0 N (chi a b d (QPoly.eval (vXYr a b d B Cq r) q)) =
      QPoly.eval (wZ a b d B Cq r 35) (conK0 N (toKM q)) := by
  rw [con0, conK0, Calc.eval_sumRange]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_chi_eval, QPoly.eval_mul, QPoly.eval_pow, QPoly.eval_var, wZ_35]

theorem con1_chi_eval (N : ℕ) (q : QPoly) :
    con1 N (chi a b d (QPoly.eval (vXYr a b d B Cq r) q)) =
      QPoly.eval (wZ a b d B Cq r 35) (conK1 N (toKM q)) := by
  rw [con1_eq_sum, conK1, Calc.eval_sumRange]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_chi_eval, QPoly.eval_smul, QPoly.eval_mul, QPoly.eval_pow, QPoly.eval_var, wZ_35,
    map_natCast, mul_assoc]

/-- `σ₂` as an evaluation. -/
theorem sigma2_eq_eval : sigma2 a b d B Cq r = QPoly.eval (vXYr a b d B Cq r) sig2q := by
  have h1 : QPoly.eval (vXYr a b d B Cq r) Div14.J2 = J2xy a b d B Cq :=
    eval_congr_usesOnly J2_uses fun _ hk => vXYr_slots a b d B Cq r hk
  have h2 : QPoly.eval (vXYr a b d B Cq r) Div14.AG = AGxy a b d B Cq :=
    eval_congr_usesOnly AG_uses fun _ hk => vXYr_slots a b d B Cq r hk
  have h3 : QPoly.eval (vXYr a b d B Cq r) Div14.Dq = Dxy a b d B Cq :=
    eval_congr_usesOnly Dq_uses fun _ hk => vXYr_slots a b d B Cq r hk
  have h29 : vXYr a b d B Cq r 29 = MvPolynomial.C r := by simp [vXYr]
  simp only [sig2q, QPoly.eval_add, QPoly.eval_mul, QPoly.eval_smul, QPoly.eval_pow,
    QPoly.eval_var, h1, h2, h3, h29, sigma2, MvPolynomial.algebraMap_eq, map_mul, map_pow]
  ring

/-! ## Values at a rational `κ` -/

/-- The variables at `κ = x`. -/
def npt (x : ℚ) (i : ℕ) : ℚ := (wZ a b d B Cq r 35 i).eval x

theorem eval_eval_wZ (x : ℚ) (q : QPoly) :
    (QPoly.eval (wZ a b d B Cq r 35) q).eval x = QPoly.eval (npt a b d B Cq r x) q := by
  have h := eval_algHom (Polynomial.aeval x : ℚ[X] →ₐ[ℚ] ℚ) (wZ a b d B Cq r 35) q
  rw [coe_aeval_eq_eval] at h
  exact h

theorem npt_30 (x : ℚ) : npt a b d B Cq r x 30 = a := by simp [npt, wZ]

theorem npt_31 (x : ℚ) : npt a b d B Cq r x 31 = b := by simp [npt, wZ]

theorem npt_32 (x : ℚ) : npt a b d B Cq r x 32 = d := by simp [npt, wZ]

theorem npt_35 (x : ℚ) : npt a b d B Cq r x 35 = x := by simp [npt, wZ]

end Bridge

/-! ## The polynomials along the conic -/

/-- `Q̂ = d(d-1) κ³ + b(2d-1+b) κ² + b(2a-1+b) κ + a(a-1)`. -/
def Qc (a b d : ℚ) : ℚ[X] :=
  C (d * (d - 1)) * X ^ 3 + C (b * (2 * d - 1 + b)) * X ^ 2 + C (b * (2 * a - 1 + b)) * X +
    C (a * (a - 1))

/-- `Q̂'`. -/
def Qc1 (a b d : ℚ) : ℚ[X] :=
  C (3 * (d * (d - 1))) * X ^ 2 + C (2 * (b * (2 * d - 1 + b))) * X + C (b * (2 * a - 1 + b))

/-- `Q̂''`. -/
def Qc2 (b d : ℚ) : ℚ[X] := C (6 * (d * (d - 1))) * X + C (2 * (b * (2 * d - 1 + b)))

/-- `p = (a + b κ)(a + b κ - 1)`. -/
def pc (a b : ℚ) : ℚ[X] := (C a + C b * X) * (C a + C b * X - 1)

section Values

variable (a b d B Cq r : ℚ)

theorem eval_Qc_eq (x : ℚ) : (Qc a b d).eval x = QPoly.eval (npt a b d B Cq r x) qhK := by
  simp only [Qc, qhK, c3K, c2K, c1K, c0K, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    QPoly.eval_smul, QPoly.eval_mul, QPoly.eval_add, QPoly.eval_sub, QPoly.eval_pow,
    QPoly.eval_var, QPoly.eval_const, npt_30, npt_31, npt_32, npt_35,
    Algebra.algebraMap_self_apply] <;> ring

theorem eval_Qc1_eq (x : ℚ) : (Qc1 a b d).eval x = QPoly.eval (npt a b d B Cq r x) dqK := by
  simp only [Qc1, dqK, c3K, c2K, c1K, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    QPoly.eval_smul, QPoly.eval_mul, QPoly.eval_add, QPoly.eval_sub, QPoly.eval_pow,
    QPoly.eval_var, QPoly.eval_const, npt_30, npt_31, npt_32, npt_35,
    Algebra.algebraMap_self_apply] <;> ring

theorem eval_Qc2_eq (x : ℚ) : (Qc2 b d).eval x = QPoly.eval (npt a b d B Cq r x) ddqK := by
  simp only [Qc2, ddqK, c3K, c2K, eval_add, eval_mul, eval_C, eval_X, QPoly.eval_smul,
    QPoly.eval_mul, QPoly.eval_add, QPoly.eval_sub, QPoly.eval_var, QPoly.eval_const, npt_31,
    npt_32, npt_35, Algebra.algebraMap_self_apply] <;> ring

theorem eval_pc_eq (x : ℚ) : (pc a b).eval x = QPoly.eval (npt a b d B Cq r x) ppK := by
  simp only [pc, ppK, axK, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one,
    QPoly.eval_mul, QPoly.eval_add, QPoly.eval_sub, QPoly.eval_var, QPoly.eval_const, npt_30,
    npt_31, npt_35, Algebra.algebraMap_self_apply] <;> ring

theorem eval_conR0 :
    QPoly.eval (wZ a b d B Cq r 35) conR0 = C (-5 / 24 * b ^ 3) * Qc a b d ^ 2 := by
  refine Polynomial.funext fun x => ?_
  simp only [eval_eval_wZ, eval_mul, eval_pow, eval_C, eval_Qc_eq a b d B Cq r]
  simp only [conR0, QPoly.eval_smul, QPoly.eval_mul, QPoly.eval_pow, QPoly.eval_var, npt_31,
    Algebra.algebraMap_self_apply]
  ring

theorem eval_conR1 :
    QPoly.eval (wZ a b d B Cq r 35) conR1 =
      C (b ^ 3 / 8) * X * pc a b * Qc1 a b d -
        C (b ^ 3 / 24) * Qc a b d * QPoly.eval (wZ a b d B Cq r 35) j0K := by
  refine Polynomial.funext fun x => ?_
  simp only [eval_eval_wZ, eval_sub, eval_mul, eval_C, eval_X, eval_Qc_eq a b d B Cq r,
    eval_Qc1_eq a b d B Cq r, eval_pc_eq a b d B Cq r]
  simp only [conR1, QPoly.eval_sub, QPoly.eval_smul, QPoly.eval_mul, QPoly.eval_pow,
    QPoly.eval_var, npt_31, npt_35, Algebra.algebraMap_self_apply]
  ring

theorem eval_conS0 :
    QPoly.eval (wZ a b d B Cq r 35) conS0 =
      C (-5 / 21) * (C (7 * b / 10) * (pc a b * Qc1 a b d -
        QPoly.eval (wZ a b d B Cq r 35) eeK * Qc a b d)) ^ 2 +
      Qc a b d * (C (7 / 48 * b ^ 2) * pc a b ^ 2 * Qc2 b d +
        QPoly.eval (wZ a b d B Cq r 35) u1K * Qc a b d +
        QPoly.eval (wZ a b d B Cq r 35) u2K * Qc1 a b d) := by
  refine Polynomial.funext fun x => ?_
  simp only [eval_eval_wZ, eval_add, eval_sub, eval_mul, eval_pow, eval_C,
    eval_Qc_eq a b d B Cq r, eval_Qc1_eq a b d B Cq r, eval_Qc2_eq a b d B Cq r,
    eval_pc_eq a b d B Cq r]
  simp only [conS0, pi20K, thK, QPoly.eval_add, QPoly.eval_sub, QPoly.eval_smul, QPoly.eval_mul,
    QPoly.eval_pow, QPoly.eval_var, npt_31, Algebra.algebraMap_self_apply]
  ring

theorem eval_conS1 :
    QPoly.eval (wZ a b d B Cq r 35) conS1 =
      -(C (1 / 8 * b ^ 2 * (d * (d - 1))) * X * pc a b ^ 3) +
        QPoly.eval (wZ a b d B Cq r 35) v1K * Qc a b d +
        QPoly.eval (wZ a b d B Cq r 35) v2K * Qc1 a b d +
        QPoly.eval (wZ a b d B Cq r 35) v3K * Qc2 b d := by
  refine Polynomial.funext fun x => ?_
  simp only [eval_eval_wZ, eval_add, eval_neg, eval_mul, eval_pow, eval_C, eval_X,
    eval_Qc_eq a b d B Cq r, eval_Qc1_eq a b d B Cq r, eval_Qc2_eq a b d B Cq r,
    eval_pc_eq a b d B Cq r]
  simp only [conS1, c3K, QPoly.eval_add, QPoly.eval_sub, QPoly.eval_smul, QPoly.eval_mul,
    QPoly.eval_pow, QPoly.eval_var, QPoly.eval_const, npt_31, npt_32, npt_35,
    Algebra.algebraMap_self_apply]
  ring

/-! ## The four identities -/

/-- **`f_r = G L` along the conic.** -/
theorem conic_fr {G L : MvPolynomial (Fin 2) ℚ} (h : fr a b d B Cq r = G * L)
    (hG : MvPolynomial.degreeOf 1 G ≤ 2) (hL : MvPolynomial.degreeOf 1 L ≤ 1) :
    con0 2 (chi a b d G) * con0 1 (chi a b d L) = C (-5 / 24 * b ^ 3) * Qc a b d ^ 2 ∧
    con1 2 (chi a b d G) * con0 1 (chi a b d L) + con0 2 (chi a b d G) * con1 1 (chi a b d L) =
      C (b ^ 3 / 8) * X * pc a b * Qc1 a b d -
        C (b ^ 3 / 24) * Qc a b d * QPoly.eval (wZ a b d B Cq r 35) j0K := by
  have hGd := (natDegree_chi_le a b d G).trans hG
  have hLd := (natDegree_chi_le a b d L).trans hL
  have e : chi a b d (QPoly.eval (vXYr a b d B Cq r) frq) = chi a b d G * chi a b d L := by
    rw [← fr_eq_eval, h, map_mul]
  have e0 : con0 3 (chi a b d G * chi a b d L) =
      con0 2 (chi a b d G) * con0 1 (chi a b d L) := con0_mul (M := 2) (N := 1) hGd hLd
  have e1 : con1 3 (chi a b d G * chi a b d L) =
      con1 2 (chi a b d G) * con0 1 (chi a b d L) + con0 2 (chi a b d G) * con1 1 (chi a b d L) :=
    con1_mul (M := 2) (N := 1) hGd hLd
  constructor
  · rw [← e0, ← e, con0_chi_eval, eval_eq_of_eqOK conFr0_ok, eval_conR0]
  · rw [← e1, ← e, con1_chi_eval, eval_eq_of_eqOK conFr1_ok, eval_conR1]

/-- **`σ₂ = G J` along the conic.** -/
theorem conic_sigma2 {G J : MvPolynomial (Fin 2) ℚ} (h : sigma2 a b d B Cq r = G * J)
    (hG : MvPolynomial.degreeOf 1 G ≤ 2) (hJ : MvPolynomial.degreeOf 1 J ≤ 2) :
    con0 2 (chi a b d G) * con0 2 (chi a b d J) =
      C (-5 / 21) * (C (7 * b / 10) * (pc a b * Qc1 a b d -
        QPoly.eval (wZ a b d B Cq r 35) eeK * Qc a b d)) ^ 2 +
      Qc a b d * (C (7 / 48 * b ^ 2) * pc a b ^ 2 * Qc2 b d +
        QPoly.eval (wZ a b d B Cq r 35) u1K * Qc a b d +
        QPoly.eval (wZ a b d B Cq r 35) u2K * Qc1 a b d) ∧
    con1 2 (chi a b d G) * con0 2 (chi a b d J) + con0 2 (chi a b d G) * con1 2 (chi a b d J) =
      -(C (1 / 8 * b ^ 2 * (d * (d - 1))) * X * pc a b ^ 3) +
        QPoly.eval (wZ a b d B Cq r 35) v1K * Qc a b d +
        QPoly.eval (wZ a b d B Cq r 35) v2K * Qc1 a b d +
        QPoly.eval (wZ a b d B Cq r 35) v3K * Qc2 b d := by
  have hGd := (natDegree_chi_le a b d G).trans hG
  have hJd := (natDegree_chi_le a b d J).trans hJ
  have e : chi a b d (QPoly.eval (vXYr a b d B Cq r) sig2q) = chi a b d G * chi a b d J := by
    rw [← sigma2_eq_eval, h, map_mul]
  have e0 : con0 4 (chi a b d G * chi a b d J) =
      con0 2 (chi a b d G) * con0 2 (chi a b d J) := con0_mul (M := 2) (N := 2) hGd hJd
  have e1 : con1 4 (chi a b d G * chi a b d J) =
      con1 2 (chi a b d G) * con0 2 (chi a b d J) + con0 2 (chi a b d G) * con1 2 (chi a b d J) :=
    con1_mul (M := 2) (N := 2) hGd hJd
  constructor
  · rw [← e0, ← e, con0_chi_eval, eval_eq_of_eqOK conS0_ok, eval_conS0]
  · rw [← e1, ← e, con1_chi_eval, eval_eq_of_eqOK conS1_ok, eval_conS1]

end Values

end NahmDR.D24
