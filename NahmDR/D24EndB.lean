import NahmDR.D24BilCase
import NahmDR.D24EndArith
import NahmDR.D24EndShape

/-!
# The endpoint family of the component of degree `(1, 1)`, and Theorem 4.1

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4. In the family `a = 1`, `d = 1 + b²`, `b ∉ {0, 1, -1}` there is no common component
`G` of `f_r`, `σ₂`, `σ₃` of degree `(1, 1)`:

* the conic value of order `0` of `G` is a constant multiple of `p` (`bil_shape`), so `G` is a
  member `D = T X` of the pencil, `T ≠ 0`, `T ≠ b²` (`pencil_of_shape`);
* `f_r` and `σ₂` vanish on that member: `end_hom2` and `end_hom2_s2` (from the compiled identity
  `endPen2_ok`) give the vanishing of the pencil coefficients `A₀, A₁, A₂`, `S₀, …, S₄`;
* at the two base points of the pencil these are the model equations `P₁ = P₂ = 0` at
  `(-b, K, 1/2 - B)` and at `(b, K, 1/2 - C + b B)`, `K = T - b²` (`endM2_ok`, `endP2_ok`);
* `endpoint_resultant` excludes them.

`initial_bound : InitialBoundStatement` is Theorem 4.1.
-/

noncomputable section

namespace NahmDR.D24

open Polynomial

theorem hom2_four (u v : ℚ[X]) (P : ℚ[X][X]) :
    hom2 4 u v P =
      P.coeff 4 * u ^ 4 + P.coeff 3 * u ^ 3 * v + P.coeff 2 * u ^ 2 * v ^ 2 +
        P.coeff 1 * u * v ^ 3 + P.coeff 0 * v ^ 4 := by
  simp only [hom2, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    pow_zero, pow_one, mul_one]

theorem eval_penK_four (v : ℕ → ℚ) (q : QPoly) :
    QPoly.eval v (penK 4 q) =
      QPoly.eval v (Univ.groupAt 36 4 q) * QPoly.eval v uK ^ 4 +
        QPoly.eval v (Univ.groupAt 36 3 q) * QPoly.eval v uK ^ 3 * QPoly.eval v vK +
        QPoly.eval v (Univ.groupAt 36 2 q) * QPoly.eval v uK ^ 2 * QPoly.eval v vK ^ 2 +
        QPoly.eval v (Univ.groupAt 36 1 q) * QPoly.eval v uK * QPoly.eval v vK ^ 3 +
        QPoly.eval v (Univ.groupAt 36 0 q) * QPoly.eval v vK ^ 4 := by
  simp only [penK, Calc.eval_sumRange, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    QPoly.eval_mul, QPoly.eval_pow, Nat.reduceSub, pow_zero, pow_one, mul_one]

section EndB

variable (b B Cq r : ℚ)

/-! ## `σ₂` on the pencil -/

/-- `S₀`. -/
def endS0 (T : ℚ) : ℚ := QPoly.eval (nT b B Cq r 0 T) endS0K

/-- `S₁`. -/
def endS1 (T : ℚ) : ℚ := QPoly.eval (nT b B Cq r 0 T) endS1K

/-- `S₂`. -/
def endS2 (T : ℚ) : ℚ := QPoly.eval (nT b B Cq r 0 T) endS2K

/-- `S₃`. -/
def endS3 (T : ℚ) : ℚ := QPoly.eval (nT b B Cq r 0 T) endS3K

/-- `S₄`. -/
def endS4 (T : ℚ) : ℚ := QPoly.eval (nT b B Cq r 0 T) endS4K

theorem nT_slots (x T : ℚ) :
    ∀ k ∈ [28, 29, 31, 33, 34], nT b B Cq r x T k = nT b B Cq r 0 T k := by
  intro k hk
  simp at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · rw [nT_28, nT_28]
  · rw [nT_29, nT_29]
  · rw [nT_31, nT_31]
  · rw [nT_33, nT_33]
  · rw [nT_34, nT_34]

/-- **`σ₂` on the pencil**, at a point. -/
theorem end_pen2 (x T : ℚ) :
    QPoly.eval (nT b B Cq r x T) (penK 4 (toKM sig2q)) =
      (x * (b * x + 1)) ^ 2 *
        (endS0 b B Cq r T + endS1 b B Cq r T * x + endS2 b B Cq r T * x ^ 2 +
          endS3 b B Cq r T * x ^ 3 + endS4 b B Cq r T * x ^ 4) := by
  rw [← eval_specE (nT b B Cq r x T) (nT_30 b B Cq r x T)
    (by rw [nT_32, nT_31]) (penK 4 (toKM sig2q)), eval_eq_of_eqOK endPen2_ok]
  simp only [endRhs2, kbK, QPoly.eval_add, QPoly.eval_mul, QPoly.eval_pow, QPoly.eval_var,
    QPoly.eval_const, nT_31, nT_35, Algebra.algebraMap_self_apply,
    eval_congr_usesOnly endSuses0 (nT_slots b B Cq r x T),
    eval_congr_usesOnly endSuses1 (nT_slots b B Cq r x T),
    eval_congr_usesOnly endSuses2 (nT_slots b B Cq r x T),
    eval_congr_usesOnly endSuses3 (nT_slots b B Cq r x T),
    eval_congr_usesOnly endSuses4 (nT_slots b B Cq r x T)]
  unfold endS0 endS1 endS2 endS3 endS4
  ring

/-- **`σ₂` on the pencil.** -/
theorem end_hom2_s2 (T : ℚ) :
    hom2 4 (C (b ^ 2) - C T * (C b * X + 1)) (C (b ^ 2) * X)
        (chi 1 b (1 + b ^ 2) (sigma2 1 b (1 + b ^ 2) B Cq r)) =
      (X * (C b * X + 1)) ^ 2 *
        (C (endS0 b B Cq r T) + C (endS1 b B Cq r T) * X + C (endS2 b B Cq r T) * X ^ 2 +
          C (endS3 b B Cq r T) * X ^ 3 + C (endS4 b B Cq r T) * X ^ 4) := by
  rw [hom2_four, sigma2_eq_eval, coeff_chi_eval, coeff_chi_eval, coeff_chi_eval, coeff_chi_eval,
    coeff_chi_eval]
  refine Polynomial.funext fun x => ?_
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_eval_wZ]
  have hne : ∀ k ∈ [29, 30, 31, 32, 33, 34, 35, 36],
      npt 1 b (1 + b ^ 2) B Cq r x k = nT b B Cq r x T k := by
    intro k hk
    have h28 : k ≠ 28 := by
      rintro rfl
      simp at hk
    exact (Function.update_of_ne h28 _ _).symm
  rw [eval_congr_usesOnly endUses2_4 hne, eval_congr_usesOnly endUses2_3 hne,
    eval_congr_usesOnly endUses2_2 hne, eval_congr_usesOnly endUses2_1 hne,
    eval_congr_usesOnly endUses2_0 hne]
  have key := end_pen2 b B Cq r x T
  rw [eval_penK_four, eval_uK, eval_vK] at key
  linear_combination key

/-! ## The model polynomials at the two base points -/

theorem eval_endP1mK (x T : ℚ) :
    QPoly.eval (nT b B Cq r x T) endP1mK = endP1 (-b) (T - b ^ 2) (1 / 2 - B) := by
  unfold endP1mK
  rw [eval_mP1K]
  simp only [endKq, endLmK, QPoly.eval_add, QPoly.eval_sub, QPoly.eval_neg, QPoly.eval_pow,
    QPoly.eval_var, QPoly.eval_const, nT_28, nT_31, nT_33, Algebra.algebraMap_self_apply]
  unfold endP1 mP1
  ring

theorem eval_endP2mK (x T : ℚ) :
    QPoly.eval (nT b B Cq r x T) endP2mK = endP2 (-b) (T - b ^ 2) (1 / 2 - B) := by
  unfold endP2mK
  rw [eval_mP2K]
  simp only [endKq, endLmK, QPoly.eval_add, QPoly.eval_sub, QPoly.eval_neg, QPoly.eval_pow,
    QPoly.eval_var, QPoly.eval_const, nT_28, nT_31, nT_33, Algebra.algebraMap_self_apply]
  unfold endP2 mP2
  ring

theorem eval_endP1pK (x T : ℚ) :
    QPoly.eval (nT b B Cq r x T) endP1pK = endP1 b (T - b ^ 2) (1 / 2 - Cq + b * B) := by
  unfold endP1pK
  rw [eval_mP1K]
  simp only [endKq, endLpK, QPoly.eval_add, QPoly.eval_sub, QPoly.eval_mul, QPoly.eval_pow,
    QPoly.eval_var, QPoly.eval_const, nT_28, nT_31, nT_33, nT_34, Algebra.algebraMap_self_apply]
  unfold endP1 mP1
  ring

theorem eval_endP2pK (x T : ℚ) :
    QPoly.eval (nT b B Cq r x T) endP2pK = endP2 b (T - b ^ 2) (1 / 2 - Cq + b * B) := by
  unfold endP2pK
  rw [eval_mP2K]
  simp only [endKq, endLpK, QPoly.eval_add, QPoly.eval_sub, QPoly.eval_mul, QPoly.eval_pow,
    QPoly.eval_var, QPoly.eval_const, nT_28, nT_31, nT_33, nT_34, Algebra.algebraMap_self_apply]
  unfold endP2 mP2
  ring

end EndB

/-! ## The endpoint family -/

/-- **The endpoint family of the case of degree `(1, 1)`**: for `a = 1`, `d = 1 + b²` and
`b ∉ {0, 1, -1}` there is no common component of `f_r`, `σ₂`, `σ₃` of degree `(1, 1)`. -/
theorem bilEndpoint : BilEndpoint := by
  unfold BilEndpoint
  intro b B Cq r G hb0 hb1 hbm hG hGf hG2 hG3 hw hh
  have ha : (0 : ℚ) < 1 := one_pos
  have hΔ : 0 < (1 : ℚ) * (1 + b ^ 2) - b ^ 2 := by
    have e : (1 : ℚ) * (1 + b ^ 2) - b ^ 2 = 1 := by ring
    rw [e]
    exact one_pos
  obtain ⟨l0, l1, j0, j1, n0, n1, hl0, P1, P2, P3, -, -, -⟩ :=
    bil_setup ha hΔ hb0 hG hGf hG2 hG3 hw hh
  have hg0 : (con0 1 (chi 1 b (1 + b ^ 2) G)).natDegree ≤ 2 :=
    (natDegree_con0_chi_le 1 b (1 + b ^ 2) 1 G).trans (by omega)
  have hd1 : (1 : ℚ) + b ^ 2 ≠ 0 := by positivity
  have hc3 : (1 + b ^ 2) * (1 + b ^ 2 - 1) ≠ 0 := by
    have e : (1 : ℚ) + b ^ 2 - 1 = b ^ 2 := by ring
    rw [e]
    exact mul_ne_zero hd1 (pow_ne_zero 2 hb0)
  obtain ⟨hpd, hpne, hp0⟩ := pc_facts 1 b hb0
  have prim := prim_of_layout1 (a := 1) (d := 1 + b ^ 2) hb0 hG hh
  -- the cubic is squarefree
  have hdisc : disc3 (1 * (1 - 1)) (b * (2 * 1 - 1 + b)) (b * (2 * (1 + b ^ 2) - 1 + b))
      ((1 + b ^ 2) * (1 + b ^ 2 - 1)) ≠ 0 := by
    have e : disc3 (1 * (1 - 1)) (b * (2 * 1 - 1 + b)) (b * (2 * (1 + b ^ 2) - 1 + b))
        ((1 + b ^ 2) * (1 + b ^ 2 - 1)) = b ^ 4 * (b - 1) ^ 2 * (b + 1) ^ 2 := by
      unfold disc3
      ring
    rw [e]
    have hbp : b + 1 ≠ 0 := fun h => hbm (by linarith)
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hb0) (pow_ne_zero 2 (sub_ne_zero.mpr hb1)))
      (pow_ne_zero 2 hbp)
  have hcop : IsCoprime
      (cub (1 * (1 - 1)) (b * (2 * 1 - 1 + b)) (b * (2 * (1 + b ^ 2) - 1 + b))
        ((1 + b ^ 2) * (1 + b ^ 2 - 1)))
      (cub1 (b * (2 * 1 - 1 + b)) (b * (2 * (1 + b ^ 2) - 1 + b))
        ((1 + b ^ 2) * (1 + b ^ 2 - 1))) := cubic_isCoprime hdisc
  -- the conic value of order `0` of `G` is a constant multiple of `p`
  obtain ⟨γ, hγ, hshape⟩ := bil_shape (c0 := 1 * (1 - 1)) (c1 := b * (2 * 1 - 1 + b))
    (c2 := b * (2 * (1 + b ^ 2) - 1 + b)) (c3 := (1 + b ^ 2) * (1 + b ^ 2 - 1)) (β := b)
    hg0 hl0 P1 P2 P3 hb0 hc3 hpd hpne hp0 (eval_j0K_zero 1 b (1 + b ^ 2) B Cq r) prim.1 prim.2
    hcop
  -- `G` is a member of the pencil
  have hGd : (chi 1 b (1 + b ^ 2) G).natDegree ≤ 1 :=
    (natDegree_chi_le 1 b (1 + b ^ 2) G).trans hh.le
  have hlow := degreeOf_one_le_natDegree_chi (a := 1) (d := 1 + b ^ 2) hb0 G
  rw [hh] at hlow
  have hPGd : (chi 1 b (1 + b ^ 2) G).natDegree = 1 := le_antisymm hGd hlow
  obtain ⟨-, ec0, -⟩ := layout1_chart (a := 1) (d := 1 + b ^ 2) hb0 hG hh
  have hg : X * (chi 1 b (1 + b ^ 2) G).coeff 0 + (chi 1 b (1 + b ^ 2) G).coeff 1 =
      C γ * ((C (1 : ℚ) + C b * X) * (C (1 : ℚ) + C b * X - 1)) := by
    rw [← ec0, hshape]
    rfl
  obtain ⟨T, hT0, hTb, hpen⟩ := pencil_of_shape hb0 hγ
    (irreducible_chi (a := 1) (d := 1 + b ^ 2) hb0 hG) hPGd
    (fun j => (natDegree_coeff_chi_le 1 b (1 + b ^ 2) G j).trans hw.le) hg
  -- the cofactors
  obtain ⟨J, hJ⟩ := hG2
  obtain ⟨L, hL⟩ := hGf
  have hf0 : fr 1 b (1 + b ^ 2) B Cq r ≠ 0 := fr_ne_zero ha hΔ (fun h => hb0 h.1)
  have hG0 : G ≠ 0 := hG.ne_zero
  have hL0 : L ≠ 0 := by
    rintro rfl
    exact hf0 (by rw [hL, mul_zero])
  have dL1 : MvPolynomial.degreeOf 1 L ≤ 2 := by
    have e := degreeOf_one_mul hG0 hL0
    rw [← hL] at e
    have := (deg_fr 1 b (1 + b ^ 2) B Cq r).2
    omega
  have dJ1 : MvPolynomial.degreeOf 1 J ≤ 3 := by
    by_cases hJ0 : J = 0
    · rw [hJ0, MvPolynomial.degreeOf_zero]
      exact Nat.zero_le _
    · have e1 := degreeOf_one_mul hG0 hJ0
      rw [← hJ] at e1
      have := (deg_sigma2 1 b (1 + b ^ 2) B Cq r).2
      omega
  have hLd := (natDegree_chi_le 1 b (1 + b ^ 2) L).trans dL1
  have hJd := (natDegree_chi_le 1 b (1 + b ^ 2) J).trans dJ1
  have eL : chi 1 b (1 + b ^ 2) (fr 1 b (1 + b ^ 2) B Cq r) =
      chi 1 b (1 + b ^ 2) G * chi 1 b (1 + b ^ 2) L := by
    rw [hL, map_mul]
  have eJ : chi 1 b (1 + b ^ 2) (sigma2 1 b (1 + b ^ 2) B Cq r) =
      chi 1 b (1 + b ^ 2) G * chi 1 b (1 + b ^ 2) J := by
    rw [hJ, map_mul]
  -- `f_r` on the pencil member
  have e3 : hom2 3 (C (b ^ 2) - C T * (C b * X + 1)) (C (b ^ 2) * X)
      (chi 1 b (1 + b ^ 2) G * chi 1 b (1 + b ^ 2) L) =
      hom2 1 (C (b ^ 2) - C T * (C b * X + 1)) (C (b ^ 2) * X) (chi 1 b (1 + b ^ 2) G) *
        hom2 2 (C (b ^ 2) - C T * (C b * X + 1)) (C (b ^ 2) * X) (chi 1 b (1 + b ^ 2) L) :=
    hom2_mul (M := 1) (N := 2) hGd hLd
  have k3 := end_hom2 b B Cq r T
  rw [eL, e3, hpen, zero_mul] at k3
  obtain ⟨hA0, hA1, hA2⟩ := coeffs3_zero k3.symm
  -- `σ₂` on the pencil member
  have e4 : hom2 4 (C (b ^ 2) - C T * (C b * X + 1)) (C (b ^ 2) * X)
      (chi 1 b (1 + b ^ 2) G * chi 1 b (1 + b ^ 2) J) =
      hom2 1 (C (b ^ 2) - C T * (C b * X + 1)) (C (b ^ 2) * X) (chi 1 b (1 + b ^ 2) G) *
        hom2 3 (C (b ^ 2) - C T * (C b * X + 1)) (C (b ^ 2) * X) (chi 1 b (1 + b ^ 2) J) :=
    hom2_mul (M := 1) (N := 3) hGd hJd
  have k4 := end_hom2_s2 b B Cq r T
  rw [eJ, e4, hpen, zero_mul] at k4
  obtain ⟨hS0, hS1, hS2, hS3, hS4⟩ := coeffs5_zero k4.symm
  have hS0' : QPoly.eval (nT b B Cq r 0 T) endS0K = 0 := hS0
  have hS1' : QPoly.eval (nT b B Cq r 0 T) endS1K = 0 := hS1
  have hS2' : QPoly.eval (nT b B Cq r 0 T) endS2K = 0 := hS2
  have hS3' : QPoly.eval (nT b B Cq r 0 T) endS3K = 0 := hS3
  have hS4' : QPoly.eval (nT b B Cq r 0 T) endS4K = 0 := hS4
  have hK : T - b ^ 2 ≠ 0 := sub_ne_zero.mpr hTb
  -- the base point `κ = 0`
  have m1 : endP1 (-b) (T - b ^ 2) (1 / 2 - B) = 0 := by
    have e : endA0 b B T = b ^ 5 / 24 * (T - b ^ 2) * endP1 (-b) (T - b ^ 2) (1 / 2 - B) := by
      unfold endA0 endP1 mP1
      ring
    rw [e] at hA0
    exact (mul_eq_zero.mp hA0).resolve_left
      (mul_ne_zero (div_ne_zero (pow_ne_zero 5 hb0) (by norm_num)) hK)
  have m2 : endP2 (-b) (T - b ^ 2) (1 / 2 - B) = 0 := by
    have key := eval_eq_of_eqOK endM2_ok (nT b B Cq r 0 T)
    simp only [endKq, QPoly.eval_smul, QPoly.eval_mul, QPoly.eval_add, QPoly.eval_sub,
      QPoly.eval_pow, QPoly.eval_var, nT_28, nT_31, eval_endP1mK, eval_endP2mK,
      Algebra.algebraMap_self_apply] at key
    have h6 : b ^ 6 * (T - b ^ 2) ^ 2 * 5 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hb0) (pow_ne_zero 2 hK)) (by norm_num)
    have h0 : b ^ 6 * (T - b ^ 2) ^ 2 * 5 * endP2 (-b) (T - b ^ 2) (1 / 2 - B) = 0 := by
      linear_combination (-1 : ℚ) * key + 240 * T ^ 2 * hS0' -
        b ^ 6 * (T - b ^ 2) ^ 2 * QPoly.eval (nT b B Cq r 0 T) endCofMK * m1
    exact (mul_eq_zero.mp h0).resolve_left h6
  -- the base point `κ = -1/b`
  have p1 : endP1 b (T - b ^ 2) (1 / 2 - Cq + b * B) = 0 := by
    have e : endA0 b B T * b ^ 2 - endA1 b B Cq r T * b + endA2 b Cq r T =
        -(b ^ 7 / 24) * endP1 b (T - b ^ 2) (1 / 2 - Cq + b * B) := by
      unfold endA0 endA1 endA2 endP1 mP1
      ring
    have h7 : -(b ^ 7 / 24) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 7 hb0) (by norm_num))
    have h0 : -(b ^ 7 / 24) * endP1 b (T - b ^ 2) (1 / 2 - Cq + b * B) = 0 := by
      linear_combination (-1 : ℚ) * e + b ^ 2 * hA0 - b * hA1 + hA2
    exact (mul_eq_zero.mp h0).resolve_left h7
  have p2 : endP2 b (T - b ^ 2) (1 / 2 - Cq + b * B) = 0 := by
    have key := eval_eq_of_eqOK endP2_ok (nT b B Cq r 0 T)
    simp only [endSX0K, QPoly.eval_smul, QPoly.eval_mul, QPoly.eval_add, QPoly.eval_sub,
      QPoly.eval_pow, QPoly.eval_var, nT_28, nT_31, eval_endP1pK, eval_endP2pK,
      Algebra.algebraMap_self_apply] at key
    have h0 : b ^ 10 * endP2 b (T - b ^ 2) (1 / 2 - Cq + b * B) = 0 := by
      linear_combination (-1 : ℚ) * key +
        48 * T ^ 2 * (b ^ 4 * hS0' - b ^ 3 * hS1' + b ^ 2 * hS2' - b * hS3' + hS4') -
        b ^ 10 * QPoly.eval (nT b B Cq r 0 T) endCofPK * p1
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 10 hb0)
  -- the two resultants
  have hTK : b ^ 2 + (T - b ^ 2) ≠ 0 := by
    have e : b ^ 2 + (T - b ^ 2) = T := by ring
    rw [e]
    exact hT0
  exact endpoint_resultant hb0 hTK p1 p2 m1 m2

/-- **Theorem 4.1** of "A complete classification of modular Nahm sums of rank two": the degree-`24`
bound for `m = 1`. -/
theorem initial_bound : InitialBoundStatement :=
  initial_bound_of_endpoint bilEndpoint

end NahmDR.D24
