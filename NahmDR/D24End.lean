import NahmDR.D24Core
import NahmDR.D24EndData
import NahmDR.D24Endpoint

/-!
# The component of degree `(2, 2)`: the endpoint family

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4. In the family `a = 1`, `d = 1 + b²` with `b ∉ {0, 1, -1}` no irreducible polynomial of
degree `2` in `X` and in `Y` divides both `f_r` and `Ψ₂` (`core22_endpoint`): the identities along
the determinant conic (`conic_fr`, `conic_sigma2`) and the restriction of `f_r` to the pencil of
conics `D = T X` (`end_hom2`, from the compiled identity `endPen_ok`) are the hypotheses of
`endpoint_master`.
-/

noncomputable section

namespace NahmDR.D24

open Polynomial

theorem hom2_three (u v : ℚ[X]) (P : ℚ[X][X]) :
    hom2 3 u v P =
      P.coeff 3 * u ^ 3 + P.coeff 2 * u ^ 2 * v + P.coeff 1 * u * v ^ 2 + P.coeff 0 * v ^ 3 := by
  simp only [hom2, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    pow_zero, pow_one, mul_one]

theorem eval_penK_three (v : ℕ → ℚ) (q : QPoly) :
    QPoly.eval v (penK 3 q) =
      QPoly.eval v (Univ.groupAt 36 3 q) * QPoly.eval v uK ^ 3 +
        QPoly.eval v (Univ.groupAt 36 2 q) * QPoly.eval v uK ^ 2 * QPoly.eval v vK +
        QPoly.eval v (Univ.groupAt 36 1 q) * QPoly.eval v uK * QPoly.eval v vK ^ 2 +
        QPoly.eval v (Univ.groupAt 36 0 q) * QPoly.eval v vK ^ 3 := by
  simp only [penK, Calc.eval_sumRange, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    QPoly.eval_mul, QPoly.eval_pow, Nat.reduceSub, pow_zero, pow_one, mul_one]

/-- The specialization does not change the value at a point of the family. -/
theorem eval_specE (v : ℕ → ℚ) (h30 : v 30 = 1) (h32 : v 32 = 1 + v 31 ^ 2) (q : QPoly) :
    QPoly.eval v (specE q) = QPoly.eval v q := by
  have hd : QPoly.eval v dEK = v 32 := by
    simp only [dEK, QPoly.eval_add, QPoly.eval_const, QPoly.eval_pow, QPoly.eval_var,
      Algebra.algebraMap_self_apply]
    exact h32.symm
  have h1 : QPoly.eval v (QPoly.const 37 1) = v 30 := by
    rw [QPoly.eval_const, Algebra.algebraMap_self_apply, h30]
  rw [specE, Univ.eval_normalize, Univ.eval_substVar, hd, Function.update_eq_self,
    Univ.eval_normalize, Univ.eval_substVar, h1, Function.update_eq_self]

/-- `A₀`. -/
def endA0 (b Bq T : ℚ) : ℚ :=
  -(b ^ 5 / 24) * ((b ^ 2 - T) * ((12 * Bq ^ 2 - 1) * T ^ 2 -
    b ^ 2 * (b + 1) * (12 * Bq + 3 * b + 1) * T + 5 * b ^ 4 * (b + 1) ^ 2))

/-- `A₁`. -/
def endA1 (b Bq Cq r T : ℚ) : ℚ :=
  b ^ 6 / 24 * (12 * Bq ^ 2 * T ^ 3 - 24 * Bq * Cq * T ^ 2 * b - 12 * Bq * T ^ 2 * b ^ 3 -
    12 * Bq * T ^ 2 * b ^ 2 + 12 * Bq * T * b ^ 5 + 12 * Bq * T * b ^ 3 - 12 * Cq * T ^ 2 * b ^ 2 +
    12 * Cq * T * b ^ 4 + 12 * Cq * T * b ^ 3 + 24 * T ^ 3 * r - 3 * T ^ 3 - 6 * T ^ 2 * b ^ 4 -
    4 * T ^ 2 * b ^ 3 + 16 * T * b ^ 6 + 14 * T * b ^ 5 + 12 * T * b ^ 4 + 4 * T * b ^ 3 -
    10 * b ^ 8 - 10 * b ^ 7 - 10 * b ^ 6 - 10 * b ^ 5)

/-- `A₂`. -/
def endA2 (b Cq r T : ℚ) : ℚ :=
  -(b ^ 7 / 24) * ((2 - 24 * r) * T ^ 3 +
    (12 * Cq ^ 2 + 12 * Cq * b ^ 2 + 3 * b ^ 4 - 1) * T ^ 2 -
    b ^ 2 * (12 * Cq * (b ^ 2 + 1) + 8 * b ^ 4 + 9 * b ^ 2 + 1) * T +
    5 * b ^ 4 * (b ^ 2 + 1) ^ 2)

section End

variable (b B Cq r : ℚ)

/-- The variables at `κ = x`, with `T` in the slot `28`, in the family `a = 1`, `d = 1 + b²`. -/
def nT (x T : ℚ) : ℕ → ℚ := Function.update (npt 1 b (1 + b ^ 2) B Cq r x) 28 T

theorem nT_28 (x T : ℚ) : nT b B Cq r x T 28 = T := by simp [nT]

theorem nT_29 (x T : ℚ) : nT b B Cq r x T 29 = r := by simp [nT, npt, wZ]

theorem nT_30 (x T : ℚ) : nT b B Cq r x T 30 = 1 := by simp [nT, npt, wZ]

theorem nT_31 (x T : ℚ) : nT b B Cq r x T 31 = b := by simp [nT, npt, wZ]

theorem nT_32 (x T : ℚ) : nT b B Cq r x T 32 = 1 + b ^ 2 := by simp [nT, npt, wZ]

theorem nT_33 (x T : ℚ) : nT b B Cq r x T 33 = B := by simp [nT, npt, wZ]

theorem nT_34 (x T : ℚ) : nT b B Cq r x T 34 = Cq := by simp [nT, npt, wZ]

theorem nT_35 (x T : ℚ) : nT b B Cq r x T 35 = x := by simp [nT, npt, wZ]

theorem eval_uK (x T : ℚ) :
    QPoly.eval (nT b B Cq r x T) uK = b ^ 2 - T * (b * x + 1) := by
  simp only [uK, QPoly.eval_sub, QPoly.eval_pow, QPoly.eval_mul, QPoly.eval_add, QPoly.eval_var,
    QPoly.eval_const, nT_28, nT_31, nT_35, Algebra.algebraMap_self_apply]

theorem eval_vK (x T : ℚ) : QPoly.eval (nT b B Cq r x T) vK = b ^ 2 * x := by
  simp only [vK, QPoly.eval_pow, QPoly.eval_mul, QPoly.eval_var, nT_31, nT_35]

/-- **`f_r` on the pencil**, at a point. -/
theorem end_pen (x T : ℚ) :
    QPoly.eval (nT b B Cq r x T) (penK 3 (toKM frq)) =
      (x * (b * x + 1)) ^ 2 * (endA0 b B T + endA1 b B Cq r T * x + endA2 b Cq r T * x ^ 2) := by
  rw [← eval_specE (nT b B Cq r x T) (nT_30 b B Cq r x T)
    (by rw [nT_32, nT_31]) (penK 3 (toKM frq)), eval_eq_of_eqOK endPen_ok]
  simp only [endRhs, kbK, endA0K, endA1K, endA2K, QPoly.eval_add, QPoly.eval_mul,
    QPoly.eval_smul, QPoly.eval_pow, QPoly.eval_var, QPoly.eval_const, nT_28, nT_29, nT_31,
    nT_33, nT_34, nT_35, Algebra.algebraMap_self_apply, endA0, endA1, endA2]
  ring

/-- **`f_r` on the pencil.** -/
theorem end_hom2 (T : ℚ) :
    hom2 3 (C (b ^ 2) - C T * (C b * X + 1)) (C (b ^ 2) * X)
        (chi 1 b (1 + b ^ 2) (fr 1 b (1 + b ^ 2) B Cq r)) =
      (X * (C b * X + 1)) ^ 2 *
        (C (endA0 b B T) + C (endA1 b B Cq r T) * X + C (endA2 b Cq r T) * X ^ 2) := by
  rw [hom2_three, fr_eq_eval, coeff_chi_eval, coeff_chi_eval, coeff_chi_eval, coeff_chi_eval]
  refine Polynomial.funext fun x => ?_
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_eval_wZ]
  have hne : ∀ k ∈ [29, 30, 31, 32, 33, 34, 35, 36],
      npt 1 b (1 + b ^ 2) B Cq r x k = nT b B Cq r x T k := by
    intro k hk
    have h28 : k ≠ 28 := by
      rintro rfl
      simp at hk
    exact (Function.update_of_ne h28 _ _).symm
  rw [eval_congr_usesOnly endUses3 hne, eval_congr_usesOnly endUses2 hne,
    eval_congr_usesOnly endUses1 hne, eval_congr_usesOnly endUses0 hne]
  have key := end_pen b B Cq r x T
  rw [eval_penK_three, eval_uK, eval_vK] at key
  linear_combination key

end End

/-- **The endpoint family of the component of degree `(2, 2)`.** -/
theorem core22_endpoint {b B Cq r : ℚ} {G : MvPolynomial (Fin 2) ℚ} (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hbm : b ≠ -1) (hG : Irreducible G) (hGf : G ∣ fr 1 b (1 + b ^ 2) B Cq r)
    (hGP : G ∣ Psixy 2 1 b (1 + b ^ 2) B Cq) (hw : MvPolynomial.degreeOf 0 G = 2)
    (hh : MvPolynomial.degreeOf 1 G = 2) : False := by
  obtain ⟨J, hJ⟩ := dvd_sigma2_of hG hGf hGP hw
  obtain ⟨L, hL⟩ := hGf
  have hΔ : 0 < (1 : ℚ) * (1 + b ^ 2) - b ^ 2 := by
    have e : (1 : ℚ) * (1 + b ^ 2) - b ^ 2 = 1 := by ring
    rw [e]
    exact one_pos
  have hf0 : fr 1 b (1 + b ^ 2) B Cq r ≠ 0 := fr_ne_zero one_pos hΔ (fun h => hb0 h.1)
  have hG0 : G ≠ 0 := hG.ne_zero
  have hL0 : L ≠ 0 := by
    rintro rfl
    exact hf0 (by rw [hL, mul_zero])
  have dL0 : MvPolynomial.degreeOf 0 L ≤ 1 := by
    have e := degreeOf_zero_mul' hG0 hL0
    rw [← hL] at e
    have := (deg_fr 1 b (1 + b ^ 2) B Cq r).1
    omega
  have dL1 : MvPolynomial.degreeOf 1 L ≤ 1 := by
    have e := degreeOf_one_mul hG0 hL0
    rw [← hL] at e
    have := (deg_fr 1 b (1 + b ^ 2) B Cq r).2
    omega
  have dJ1 : MvPolynomial.degreeOf 1 J ≤ 2 := by
    by_cases hJ0 : J = 0
    · rw [hJ0, MvPolynomial.degreeOf_zero]
      exact Nat.zero_le 2
    · have e1 := degreeOf_one_mul hG0 hJ0
      rw [← hJ] at e1
      have := (deg_sigma2 1 b (1 + b ^ 2) B Cq r).2
      omega
  obtain ⟨P1, P2⟩ := conic_fr 1 b (1 + b ^ 2) B Cq r hL hh.le dL1
  obtain ⟨P3, -⟩ := conic_sigma2 1 b (1 + b ^ 2) B Cq r hJ hh.le dJ1
  obtain ⟨J', hJ'⟩ : X ∣ QPoly.eval (wZ 1 b (1 + b ^ 2) B Cq r 35) j0K := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_eval_wZ]
    simp only [j0K, c0K, QPoly.eval_add, QPoly.eval_mul, QPoly.eval_smul, QPoly.eval_sub,
      QPoly.eval_pow, QPoly.eval_var, QPoly.eval_const, npt_30, npt_31, npt_35,
      Algebra.algebraMap_self_apply]
    ring
  rw [hJ'] at P2
  have e : chi 1 b (1 + b ^ 2) G * chi 1 b (1 + b ^ 2) L =
      chi 1 b (1 + b ^ 2) (fr 1 b (1 + b ^ 2) B Cq r) := by
    rw [hL, map_mul]
  exact endpoint_master (b := b) (Bq := B) (Cq := Cq) (r := r) (c0 := 1 * (1 - 1))
    (c1 := b * (2 * 1 - 1 + b)) (c2 := b * (2 * (1 + b ^ 2) - 1 + b))
    (c3 := (1 + b ^ 2) * (1 + b ^ 2 - 1)) (p := pc 1 b) hb0 hb1 hbm (by ring) (by ring) (by ring)
    (by ring) (by unfold pc; rw [map_one]; ring)
    ((natDegree_chi_le 1 b (1 + b ^ 2) G).trans hh.le)
    (fun j => (natDegree_coeff_chi_le 1 b (1 + b ^ 2) G j).trans hw.le)
    ((natDegree_chi_le 1 b (1 + b ^ 2) L).trans dL1)
    (fun j => (natDegree_coeff_chi_le 1 b (1 + b ^ 2) L j).trans dL0) P1 P2 P3
    (fun T => ⟨endA0 b B T, endA1 b B Cq r T, endA2 b Cq r T,
      by rw [e]; exact end_hom2 b B Cq r T, rfl, by unfold endA0 endA1 endA2; ring, rfl⟩)

end NahmDR.D24
