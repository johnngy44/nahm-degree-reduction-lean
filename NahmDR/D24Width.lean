import NahmDR.D24Rk1
import NahmDR.D24J3
import NahmDR.D24Decoupled

/-!
# The width lemma (Lemma 4.13) and the case `j = 3` of Theorem 4.1

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4.

* `toJ0, toJ1 : ℚ[X, Y] → ℚ[Z][T]` send `X`, resp. `Y`, to `T` and the other variable to `Z`;
  the degree in `T` is at most the degree in that variable (`natDegree_toJ0_le`,
  `natDegree_toJ1_le`), and a polynomial free of the other variable has constant coefficients
  (`toJ0_const`, `toJ1_const`).
* The edges of `f_r` and `Ψ₂` (`topY_fr`, `botY_fr`, `topY_S2`, `botY_S2` and the same for `X`),
  from the compiled checks of `D24Rk1Data`:
  `[Y³] f_r = N₁(a, B; X) - (r - 1/24)(a + X)³`,
  `d f_r(X, 0) = d⁴ (N₁(A_b, β_b; X) - ρ_b (A_b + X)³)`, `[Y⁶] Ψ₂ = N₂(a, B; X)`,
  `Ψ₂(X, 0) = d⁶ N₂(A_b, β_b; X)`, with `A_b = Δ/d`, `β_b = (dB - bC)/d`, `ρ_b = r - C²/(2d)`.
* `core_edges`: if `G ∣ f`, `G ∣ Ψ` and `G` has the full degree `3` of `f` in one variable, the
  bottom and top edges of `f` divide those of `Ψ` (proof of Lemma 4.13).
* `widthJ2` (**Lemma 4.13** in the form `WidthJ2`): a component `G` of `f_r` through the point
  dividing `Ψ₂` has degree at most `2` in `X` and in `Y`, unless `b = 0` and `a = 1` or `d = 1`.
  If the degree in `X` is `3`, Lemma 4.12 (`edgediv`) applied to the top and bottom edges gives
  `a = 1` and `A_b = 1`, so `b = 0`; the case of `Y` is the same with `toJ0`.
* `caseJ3`: the case `j = 3` of Theorem 4.1 (`CaseJ3`).
-/

noncomputable section

namespace NahmDR.D24

open MvPolynomial

/-! ## `ℚ[X, Y]` as polynomials in one variable over `ℚ[Z]` -/

/-- `X ↦ T`, `Y ↦ Z`: `ℚ[X, Y] → ℚ[Z][T]`. -/
def toJ0 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ) :=
  aeval ![Polynomial.X, Polynomial.C Polynomial.X]

/-- `X ↦ Z`, `Y ↦ T`: `ℚ[X, Y] → ℚ[Z][T]`. -/
def toJ1 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ) :=
  aeval ![Polynomial.C Polynomial.X, Polynomial.X]

theorem toJ0_monomial (m : Fin 2 →₀ ℕ) (c : ℚ) :
    toJ0 (monomial m c) =
      Polynomial.C (Polynomial.C c * Polynomial.X ^ m 1) * Polynomial.X ^ m 0 := by
  rw [toJ0, aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply, map_mul, map_pow]
    ring
  · intro i
    simp

theorem toJ1_monomial (m : Fin 2 →₀ ℕ) (c : ℚ) :
    toJ1 (monomial m c) =
      Polynomial.C (Polynomial.C c * Polynomial.X ^ m 0) * Polynomial.X ^ m 1 := by
  rw [toJ1, aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply, map_mul, map_pow]
    ring
  · intro i
    simp

theorem natDegree_toJ0_le (p : MvPolynomial (Fin 2) ℚ) : (toJ0 p).natDegree ≤ degreeOf 0 p := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [toJ0_monomial]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (monomial_le_degreeOf 0 hm)

theorem natDegree_toJ1_le (p : MvPolynomial (Fin 2) ℚ) : (toJ1 p).natDegree ≤ degreeOf 1 p := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [toJ1_monomial]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (monomial_le_degreeOf 1 hm)

/-- A polynomial free of `Y` has constant coefficients in `ℚ[Z][T]` under `toJ0`. -/
theorem toJ0_const (Q : MvPolynomial (Fin 2) ℚ) (hQ : degreeOf 1 Q = 0) (k : ℕ) :
    ∃ c : ℚ, (toJ0 Q).coeff k = Polynomial.C c := by
  refine ⟨∑ m ∈ Q.support, if m 0 = k then coeff m Q else 0, ?_⟩
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, map_sum, Polynomial.finset_sum_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : m 1 = 0 := by
    have := monomial_le_degreeOf 1 hm
    omega
  rw [toJ0_monomial, hm1, pow_zero, mul_one, Polynomial.coeff_C_mul_X_pow]
  split_ifs <;> simp_all

/-- A polynomial free of `X` has constant coefficients in `ℚ[Z][T]` under `toJ1`. -/
theorem toJ1_const (Q : MvPolynomial (Fin 2) ℚ) (hQ : degreeOf 0 Q = 0) (k : ℕ) :
    ∃ c : ℚ, (toJ1 Q).coeff k = Polynomial.C c := by
  refine ⟨∑ m ∈ Q.support, if m 1 = k then coeff m Q else 0, ?_⟩
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, map_sum, Polynomial.finset_sum_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm0 : m 0 = 0 := by
    have := monomial_le_degreeOf 0 hm
    omega
  rw [toJ1_monomial, hm0, pow_zero, mul_one, Polynomial.coeff_C_mul_X_pow]
  split_ifs <;> simp_all

/-- Coefficients of the image of an evaluation under an algebra map to `ℚ[Z][T]`. -/
theorem coeff_toJ (φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ))
    {v : ℕ → MvPolynomial (Fin 2) ℚ} {w : ℕ → Polynomial ℚ} {z : ℕ} (hz : φ (v z) = Polynomial.X)
    (hv : ∀ i, i ≠ z → φ (v i) = Polynomial.C (w i)) (q : QPoly) (k : ℕ) :
    (φ (QPoly.eval v q)).coeff k = QPoly.eval w (Univ.groupAt z k q) := by
  rw [eval_algHom]
  exact coeff_eval (v := ⇑φ ∘ v) (w := w) (z := z) hz hv q k

/-! ## The point with `r` -/

/-- `vXY` with `r` in the slot `29`. -/
def vXYr (a b d B Cq r : ℚ) (i : ℕ) : MvPolynomial (Fin 2) ℚ :=
  if i = 29 then MvPolynomial.C r else vXY a b d B Cq i

/-- The constants of `vXYr` in `ℚ[Z]`, and `Z` in the slot `z`. -/
def wZ (a b d B Cq r : ℚ) (z i : ℕ) : Polynomial ℚ :=
  if i = 29 then Polynomial.C r else if i = 30 then Polynomial.C a else
    if i = 31 then Polynomial.C b else if i = 32 then Polynomial.C d else
      if i = 33 then Polynomial.C B else if i = 34 then Polynomial.C Cq else
        if i = z then Polynomial.X else 0

section Point

variable (a b d B Cq r : ℚ)

theorem hzY : toJ1 (vXYr a b d B Cq r 36) = Polynomial.X := by
  simp [vXYr, vXY, toJ1]

theorem hzX : toJ0 (vXYr a b d B Cq r 35) = Polynomial.X := by
  simp [vXYr, vXY, toJ0]

theorem toJ1_vXYr :
    ∀ i, i ≠ 36 → toJ1 (vXYr a b d B Cq r i) = Polynomial.C (wZ a b d B Cq r 35 i) := by
  intro i hi
  unfold vXYr wZ vXY
  split_ifs <;> simp_all [toJ1, Polynomial.algebraMap_apply]

theorem toJ0_vXYr :
    ∀ i, i ≠ 35 → toJ0 (vXYr a b d B Cq r i) = Polynomial.C (wZ a b d B Cq r 36 i) := by
  intro i hi
  unfold vXYr wZ vXY
  split_ifs <;> simp_all [toJ0, Polynomial.algebraMap_apply]

theorem vXYr_slots {k : ℕ} (hk : k ∈ [30, 31, 32, 33, 34, 35, 36]) :
    vXYr a b d B Cq r k = vXY a b d B Cq k := by
  have h29 : k ≠ 29 := by
    rintro rfl
    simp at hk
  simp [vXYr, h29]

/-- `f_r` as an evaluation. -/
theorem fr_eq_eval : fr a b d B Cq r = QPoly.eval (vXYr a b d B Cq r) frq := by
  have h1 : QPoly.eval (vXYr a b d B Cq r) Div14.R1 = R1xy a b d B Cq :=
    eval_congr_usesOnly R1_uses fun _ hk => vXYr_slots a b d B Cq r hk
  have h2 : QPoly.eval (vXYr a b d B Cq r) Div14.Dq = Dxy a b d B Cq :=
    eval_congr_usesOnly Dq_uses fun _ hk => vXYr_slots a b d B Cq r hk
  simp only [frq, QPoly.eval_sub, QPoly.eval_mul, QPoly.eval_pow, QPoly.eval_var, h1, h2, fr]
  simp [vXYr]

theorem vXYr_zero : vXYr a b d B Cq 0 = vXY a b d B Cq := by
  funext i
  unfold vXYr
  split_ifs with h
  · subst h
    simp [vXY]
  · rfl

/-- `Ψ₂` as an evaluation. -/
theorem Psixy_vXYr : Psixy 2 a b d B Cq = QPoly.eval (vXYr a b d B Cq 0) Div14.S2 := by
  rw [vXYr_zero]
  exact Psixy_two a b d B Cq

theorem deg_Psi2 :
    degreeOf 0 (Psixy 2 a b d B Cq) ≤ 6 ∧ degreeOf 1 (Psixy 2 a b d B Cq) ≤ 6 := by
  have key : ∀ j : Fin 2, degreeOf j (R1xy a b d B Cq) ≤ 3 → degreeOf j (Dxy a b d B Cq) ≤ 1 →
      degreeOf j (AGxy a b d B Cq) ≤ 2 → degreeOf j (J2xy a b d B Cq) ≤ 4 →
      degreeOf j (Psixy 2 a b d B Cq) ≤ 6 := by
    intro j hR hD hA hJ
    rw [Psixy_two, Psi2xy_div]
    refine (degreeOf_add_le _ _ _).trans
      (max_le ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_)) ?_)
    · refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_pow_le _ _ _).trans ?_)
      omega
    · have h1 := degreeOf_mul_le j (Dxy a b d B Cq * R1xy a b d B Cq) (AGxy a b d B Cq)
      have h2 := degreeOf_mul_le j (Dxy a b d B Cq) (R1xy a b d B Cq)
      omega
    · have h1 := degreeOf_mul_le j (Dxy a b d B Cq ^ 2) (J2xy a b d B Cq)
      have h2 := degreeOf_pow_le j (Dxy a b d B Cq) 2
      omega
  exact ⟨key 0 (deg_R1xy a b d B Cq).1 (deg_Dxy a b d B Cq).1 (deg_AGxy a b d B Cq).1
      (deg_J2xy a b d B Cq).1,
    key 1 (deg_R1xy a b d B Cq).2 (deg_Dxy a b d B Cq).2 (deg_AGxy a b d B Cq).2
      (deg_J2xy a b d B Cq).2⟩

end Point

/-! ## The edges -/

theorem frEdges_parts :
    eqOK (Univ.groupAt 36 3 frq) (Univ.substAll subsTopYr Hq) = true ∧
    eqOK (QPoly.mul (QPoly.var 37 32) (Univ.groupAt 36 0 frq))
      (Univ.substAll subsBotYr Hhq) = true ∧
    eqOK (Univ.groupAt 35 3 frq) (Univ.substAll subsTopXr Hq) = true ∧
    eqOK (QPoly.mul (QPoly.var 37 30) (Univ.groupAt 35 0 frq))
      (Univ.substAll subsBotXr Hhq) = true := by
  have h := frEdges_ok
  simp only [frEdges, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem S2edges_parts :
    eqOK (Univ.groupAt 36 6 Div14.S2) (Univ.substAll subsTopY N2q) = true ∧
    eqOK (Univ.groupAt 36 0 Div14.S2) (Univ.substAll subsBotY N2hq) = true ∧
    eqOK (Univ.groupAt 35 6 Div14.S2) (Univ.substAll subsTopX N2q) = true ∧
    eqOK (Univ.groupAt 35 0 Div14.S2) (Univ.substAll subsBotX N2hq) = true := by
  have h := S2edges_ok
  simp only [S2edges, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

section Edges

variable (a b d B Cq r : ℚ)

/-- `[Y³] f_r = N₁(a, B; X) - (r - 1/24)(a + X)³`. -/
theorem topY_fr : (toJ1 (fr a b d B Cq r)).coeff 3 = Hp a B (r - 1 / 24) := by
  rw [fr_eq_eval, coeff_toJ toJ1 (v := vXYr a b d B Cq r) (w := wZ a b d B Cq r 35) (z := 36)
      (hzY a b d B Cq r) (toJ1_vXYr a b d B Cq r),
    eval_eq_of_eqOK frEdges_parts.1 (wZ a b d B Cq r 35),
    Univ.eval_substAll _ _ _ (substOK_spec subsTopYr_ok)]
  exact eval_Hq_of (by simp [Univ.applyAll, subsTopYr, QPoly.eval_var, wZ])
    (by simp [Univ.applyAll, subsTopYr, QPoly.eval_var, wZ])
    (by simp [Univ.applyAll, subsTopYr, QPoly.eval_var, QPoly.eval_sub,
        QPoly.eval_const, wZ])
    (by simp [Univ.applyAll, subsTopYr, QPoly.eval_var, wZ])

/-- `[X³] f_r = N₁(d, C; Y) - (r - 1/24)(d + Y)³`. -/
theorem topX_fr : (toJ0 (fr a b d B Cq r)).coeff 3 = Hp d Cq (r - 1 / 24) := by
  rw [fr_eq_eval, coeff_toJ toJ0 (v := vXYr a b d B Cq r) (w := wZ a b d B Cq r 36) (z := 35)
      (hzX a b d B Cq r) (toJ0_vXYr a b d B Cq r),
    eval_eq_of_eqOK frEdges_parts.2.2.1 (wZ a b d B Cq r 36),
    Univ.eval_substAll _ _ _ (substOK_spec subsTopXr_ok)]
  exact eval_Hq_of (by simp [Univ.applyAll, subsTopXr, QPoly.eval_var, wZ])
    (by simp [Univ.applyAll, subsTopXr, QPoly.eval_var, wZ])
    (by simp [Univ.applyAll, subsTopXr, QPoly.eval_var, QPoly.eval_sub,
        QPoly.eval_const, wZ])
    (by simp [Univ.applyAll, subsTopXr, QPoly.eval_var, wZ])

/-- `d f_r(X, 0) = d⁴ (N₁(A_b, β_b; X) - ρ_b (A_b + X)³)`. -/
theorem botY_fr (hd : d ≠ 0) :
    Polynomial.C d * (toJ1 (fr a b d B Cq r)).coeff 0 = Polynomial.C (d ^ 4) *
      Hp ((a * d - b ^ 2) / d) ((d * B - b * Cq) / d) (r - Cq ^ 2 / (2 * d)) := by
  have e1 := eval_eq_of_eqOK frEdges_parts.2.1 (wZ a b d B Cq r 35)
  rw [QPoly.eval_mul, QPoly.eval_var,
    ← coeff_toJ toJ1 (v := vXYr a b d B Cq r) (w := wZ a b d B Cq r 35) (z := 36)
      (hzY a b d B Cq r) (toJ1_vXYr a b d B Cq r), ← fr_eq_eval,
    Univ.eval_substAll _ _ _ (substOK_spec subsBotYr_ok)] at e1
  have hw : wZ a b d B Cq r 35 32 = Polynomial.C d := by simp [wZ]
  rw [hw] at e1
  rw [e1]
  apply eval_Hhq_of
  · rw [div_mul_cancel₀ _ hd]
    simp [Univ.applyAll, subsBotYr, Δq, QPoly.eval_sub, QPoly.eval_mul,
        QPoly.eval_var, wZ]
    ring
  · rw [div_mul_cancel₀ _ hd]
    simp [Univ.applyAll, subsBotYr, βbq, QPoly.eval_sub, QPoly.eval_mul,
        QPoly.eval_var, wZ]
  · rw [show (r - Cq ^ 2 / (2 * d)) * d = d * r - 1 / 2 * Cq ^ 2 by field_simp]
    simp [Univ.applyAll, subsBotYr, QPoly.eval_sub, QPoly.eval_mul,
        QPoly.eval_smul, QPoly.eval_pow, QPoly.eval_var, wZ]
  · simp [Univ.applyAll, subsBotYr, QPoly.eval_var, wZ]
  · simp [Univ.applyAll, subsBotYr, QPoly.eval_var, wZ]

/-- `a f_r(0, Y) = a⁴ (N₁(A_l, β_l; Y) - ρ_l (A_l + Y)³)`. -/
theorem botX_fr (ha : a ≠ 0) :
    Polynomial.C a * (toJ0 (fr a b d B Cq r)).coeff 0 = Polynomial.C (a ^ 4) *
      Hp ((a * d - b ^ 2) / a) ((a * Cq - b * B) / a) (r - B ^ 2 / (2 * a)) := by
  have e1 := eval_eq_of_eqOK frEdges_parts.2.2.2 (wZ a b d B Cq r 36)
  rw [QPoly.eval_mul, QPoly.eval_var,
    ← coeff_toJ toJ0 (v := vXYr a b d B Cq r) (w := wZ a b d B Cq r 36) (z := 35)
      (hzX a b d B Cq r) (toJ0_vXYr a b d B Cq r), ← fr_eq_eval,
    Univ.eval_substAll _ _ _ (substOK_spec subsBotXr_ok)] at e1
  have hw : wZ a b d B Cq r 36 30 = Polynomial.C a := by simp [wZ]
  rw [hw] at e1
  rw [e1]
  apply eval_Hhq_of
  · rw [div_mul_cancel₀ _ ha]
    simp [Univ.applyAll, subsBotXr, Δq, QPoly.eval_sub, QPoly.eval_mul,
        QPoly.eval_var, wZ]
    ring
  · rw [div_mul_cancel₀ _ ha]
    simp [Univ.applyAll, subsBotXr, βlq, QPoly.eval_sub, QPoly.eval_mul,
        QPoly.eval_var, wZ]
  · rw [show (r - B ^ 2 / (2 * a)) * a = a * r - 1 / 2 * B ^ 2 by field_simp]
    simp [Univ.applyAll, subsBotXr, QPoly.eval_sub, QPoly.eval_mul,
        QPoly.eval_smul, QPoly.eval_pow, QPoly.eval_var, wZ]
  · simp [Univ.applyAll, subsBotXr, QPoly.eval_var, wZ]
  · simp [Univ.applyAll, subsBotXr, QPoly.eval_var, wZ]

/-- `[Y⁶] Ψ₂ = N₂(a, B; X)`. -/
theorem topY_S2 : (toJ1 (Psixy 2 a b d B Cq)).coeff 6 = N2p a B := by
  rw [Psixy_vXYr, coeff_toJ toJ1 (v := vXYr a b d B Cq 0) (w := wZ a b d B Cq 0 35) (z := 36)
      (hzY a b d B Cq 0) (toJ1_vXYr a b d B Cq 0),
    eval_eq_of_eqOK S2edges_parts.1 (wZ a b d B Cq 0 35),
    Univ.eval_substAll _ _ _ (substOK_spec subsTopY_ok)]
  exact eval_N2q_of (by simp [Univ.applyAll, subsTopY, QPoly.eval_var, wZ])
    (by simp [Univ.applyAll, subsTopY, QPoly.eval_var, wZ])
    (by simp [Univ.applyAll, subsTopY, QPoly.eval_var, wZ])

/-- `[X⁶] Ψ₂ = N₂(d, C; Y)`. -/
theorem topX_S2 : (toJ0 (Psixy 2 a b d B Cq)).coeff 6 = N2p d Cq := by
  rw [Psixy_vXYr, coeff_toJ toJ0 (v := vXYr a b d B Cq 0) (w := wZ a b d B Cq 0 36) (z := 35)
      (hzX a b d B Cq 0) (toJ0_vXYr a b d B Cq 0),
    eval_eq_of_eqOK S2edges_parts.2.2.1 (wZ a b d B Cq 0 36),
    Univ.eval_substAll _ _ _ (substOK_spec subsTopX_ok)]
  exact eval_N2q_of (by simp [Univ.applyAll, subsTopX, QPoly.eval_var, wZ])
    (by simp [Univ.applyAll, subsTopX, QPoly.eval_var, wZ])
    (by simp [Univ.applyAll, subsTopX, QPoly.eval_var, wZ])

/-- `Ψ₂(X, 0) = d⁶ N₂(A_b, β_b; X)`. -/
theorem botY_S2 (hd : d ≠ 0) : (toJ1 (Psixy 2 a b d B Cq)).coeff 0 =
    Polynomial.C (d ^ 6) * N2p ((a * d - b ^ 2) / d) ((d * B - b * Cq) / d) := by
  rw [Psixy_vXYr, coeff_toJ toJ1 (v := vXYr a b d B Cq 0) (w := wZ a b d B Cq 0 35) (z := 36)
      (hzY a b d B Cq 0) (toJ1_vXYr a b d B Cq 0),
    eval_eq_of_eqOK S2edges_parts.2.1 (wZ a b d B Cq 0 35),
    Univ.eval_substAll _ _ _ (substOK_spec subsBotY_ok)]
  apply eval_N2hq_of
  · rw [div_mul_cancel₀ _ hd]
    simp [Univ.applyAll, subsBotY, Δq, QPoly.eval_sub, QPoly.eval_mul,
        QPoly.eval_var, wZ]
    ring
  · rw [div_mul_cancel₀ _ hd]
    simp [Univ.applyAll, subsBotY, βbq, QPoly.eval_sub, QPoly.eval_mul,
        QPoly.eval_var, wZ]
  · simp [Univ.applyAll, subsBotY, QPoly.eval_var, wZ]
  · simp [Univ.applyAll, subsBotY, QPoly.eval_var, wZ]

/-- `Ψ₂(0, Y) = a⁶ N₂(A_l, β_l; Y)`. -/
theorem botX_S2 (ha : a ≠ 0) : (toJ0 (Psixy 2 a b d B Cq)).coeff 0 =
    Polynomial.C (a ^ 6) * N2p ((a * d - b ^ 2) / a) ((a * Cq - b * B) / a) := by
  rw [Psixy_vXYr, coeff_toJ toJ0 (v := vXYr a b d B Cq 0) (w := wZ a b d B Cq 0 36) (z := 35)
      (hzX a b d B Cq 0) (toJ0_vXYr a b d B Cq 0),
    eval_eq_of_eqOK S2edges_parts.2.2.2 (wZ a b d B Cq 0 36),
    Univ.eval_substAll _ _ _ (substOK_spec subsBotX_ok)]
  apply eval_N2hq_of
  · rw [div_mul_cancel₀ _ ha]
    simp [Univ.applyAll, subsBotX, Δq, QPoly.eval_sub, QPoly.eval_mul,
        QPoly.eval_var, wZ]
    ring
  · rw [div_mul_cancel₀ _ ha]
    simp [Univ.applyAll, subsBotX, βlq, QPoly.eval_sub, QPoly.eval_mul,
        QPoly.eval_var, wZ]
  · simp [Univ.applyAll, subsBotX, QPoly.eval_var, wZ]
  · simp [Univ.applyAll, subsBotX, QPoly.eval_var, wZ]

end Edges

/-! ## Edges of a divisor of full degree -/

/-- **Edges of a common divisor of full degree** (proof of Lemma 4.13). If `G ∣ f`, `G ∣ Ψ` and
`G` has the degree `3 ≥ deg f` in the variable `i`, then, for `φ` sending the other variable to
`T`, the bottom and top edges of `f` divide those of `Ψ` (`T`-degrees `3` and `6`). -/
theorem core_edges (φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ)) (i : Fin 2)
    (hconst : ∀ Q, degreeOf i Q = 0 → ∀ k, ∃ c : ℚ, (φ Q).coeff k = Polynomial.C c)
    (hdegi : ∀ p q : MvPolynomial (Fin 2) ℚ, p ≠ 0 → q ≠ 0 →
      degreeOf i (p * q) = degreeOf i p + degreeOf i q)
    {f Ψ G : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) (hfi : degreeOf i f ≤ 3)
    (hGf : G ∣ f) (hGΨ : G ∣ Ψ) (hG3 : degreeOf i G = 3)
    (hφf : (φ f).natDegree ≤ 3) (hφΨ : (φ Ψ).natDegree ≤ 6)
    {δ : ℚ} (hδ : δ ≠ 0) {H0 H3 N0 N3 : Polynomial ℚ} (hH0 : H0 ≠ 0) (hH3 : H3 ≠ 0)
    (eF0 : Polynomial.C δ * (φ f).coeff 0 = Polynomial.C (δ ^ 4) * H0)
    (eF3 : (φ f).coeff 3 = H3) (eP0 : (φ Ψ).coeff 0 = Polynomial.C (δ ^ 6) * N0)
    (eP6 : (φ Ψ).coeff 6 = N3) : H0 ∣ N0 ∧ H3 ∣ N3 := by
  obtain ⟨Q, hQ⟩ := hGf
  obtain ⟨K, hK⟩ := hGΨ
  have hG0 : G ≠ 0 := by
    rintro rfl
    exact hf (by rw [hQ, zero_mul])
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact hf (by rw [hQ, mul_zero])
  have hQi : degreeOf i Q = 0 := by
    have h := hdegi G Q hG0 hQ0
    rw [← hQ, hG3] at h
    omega
  have hfm : φ f = φ G * φ Q := by rw [hQ, map_mul]
  have hΨm : φ Ψ = φ G * φ K := by rw [hK, map_mul]
  constructor
  · -- the bottom edges
    obtain ⟨c0, hc0⟩ := hconst Q hQi 0
    have hf0 : (φ f).coeff 0 = (φ G).coeff 0 * Polynomial.C c0 := by
      rw [hfm, Polynomial.mul_coeff_zero, hc0]
    have hΨ0 : (φ Ψ).coeff 0 = (φ G).coeff 0 * (φ K).coeff 0 := by
      rw [hΨm, Polynomial.mul_coeff_zero]
    have hδ4 : (Polynomial.C (δ ^ 4) : Polynomial ℚ) ≠ 0 := by
      rw [Ne, Polynomial.C_eq_zero]
      exact pow_ne_zero 4 hδ
    have hc0ne : c0 ≠ 0 := by
      rintro rfl
      rw [map_zero, mul_zero] at hf0
      rw [hf0, mul_zero] at eF0
      exact hH0 ((mul_eq_zero.mp eF0.symm).resolve_left hδ4)
    have e : Polynomial.C (δ ^ 4) * H0 = (φ G).coeff 0 * Polynomial.C (δ * c0) := by
      rw [← eF0, hf0, Polynomial.C_mul]
      ring
    have hu : IsUnit (Polynomial.C (δ * c0) : Polynomial ℚ) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero hδ hc0ne))
    have hu6 : IsUnit (Polynomial.C (δ ^ 6) : Polynomial ℚ) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero 6 hδ))
    have hHG : H0 ∣ (φ G).coeff 0 := by
      have h : H0 ∣ (φ G).coeff 0 * Polynomial.C (δ * c0) := by
        rw [← e]
        exact dvd_mul_left H0 _
      exact hu.dvd_mul_right.mp h
    have h : H0 ∣ Polynomial.C (δ ^ 6) * N0 := by
      rw [← eP0, hΨ0]
      exact hHG.mul_right _
    exact hu6.dvd_mul_left.mp h
  · -- the top edges
    have hφf0 : φ f ≠ 0 := by
      intro h
      rw [h, Polynomial.coeff_zero] at eF3
      exact hH3 eF3.symm
    have hnf : (φ f).natDegree = 3 :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hφf (by rw [eF3]; exact hH3)
    have hlf : (φ f).leadingCoeff = H3 := by
      rw [Polynomial.leadingCoeff, hnf, eF3]
    have hQ0' : φ Q ≠ 0 := by
      intro h
      apply hφf0
      rw [hfm, h, mul_zero]
    obtain ⟨cl, hcl⟩ := hconst Q hQi (φ Q).natDegree
    have hlQ : (φ Q).leadingCoeff = Polynomial.C cl := hcl
    have hcl0 : cl ≠ 0 := by
      rintro rfl
      apply hQ0'
      rw [← Polynomial.leadingCoeff_eq_zero, hlQ, map_zero]
    have hu : IsUnit (Polynomial.C cl : Polynomial ℚ) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcl0)
    have e : H3 = (φ G).leadingCoeff * Polynomial.C cl := by
      rw [← hlf, hfm, Polynomial.leadingCoeff_mul, hlQ]
    have hHG : H3 ∣ (φ G).leadingCoeff := hu.dvd_mul_right.mp (dvd_of_eq e)
    by_cases hN3 : N3 = 0
    · rw [hN3]
      exact dvd_zero _
    · have hnΨ : (φ Ψ).natDegree = 6 :=
        Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hφΨ (by rw [eP6]; exact hN3)
      have hlΨ : (φ Ψ).leadingCoeff = N3 := by
        rw [Polynomial.leadingCoeff, hnΨ, eP6]
      rw [← hlΨ, hΨm, Polynomial.leadingCoeff_mul]
      exact hHG.mul_right _

/-! ## Lemma 4.13 -/

/-- Degree `3` in `X` is impossible unless `b = 0` and `a = 1`. -/
theorem width_X {a b d B Cq r : ℚ} (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2)
    (hnd : ¬ (b = 0 ∧ a = 1)) (hfr : fr a b d B Cq r ≠ 0) {G : MvPolynomial (Fin 2) ℚ}
    (hGf : G ∣ fr a b d B Cq r) (hGΨ : G ∣ Psixy 2 a b d B Cq) (h3 : degreeOf 0 G = 3) :
    False := by
  have hd : 0 < d := by nlinarith [sq_nonneg b]
  have hd0 : d ≠ 0 := hd.ne'
  obtain ⟨hbot, htop⟩ := core_edges toJ1 0 toJ1_const
    (fun p q hp hq => degreeOf_zero_mul' hp hq) hfr (deg_fr a b d B Cq r).1 hGf hGΨ h3
    ((natDegree_toJ1_le _).trans (deg_fr a b d B Cq r).2)
    ((natDegree_toJ1_le _).trans (deg_Psi2 a b d B Cq).2) hd0 (Hp_ne_zero _ _ _)
    (Hp_ne_zero _ _ _) (botY_fr a b d B Cq r hd0) (topY_fr a b d B Cq r)
    (botY_S2 a b d B Cq hd0) (topY_S2 a b d B Cq)
  have hA1 : a = 1 := edgediv ha htop
  have hAb : (a * d - b ^ 2) / d = 1 := edgediv (div_pos hΔ hd) hbot
  rw [div_eq_one_iff_eq hd0, hA1] at hAb
  exact hnd ⟨(pow_eq_zero_iff two_ne_zero).mp (by linarith), hA1⟩

/-- Degree `3` in `Y` is impossible unless `b = 0` and `d = 1`. -/
theorem width_Y {a b d B Cq r : ℚ} (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2)
    (hnd : ¬ (b = 0 ∧ d = 1)) (hfr : fr a b d B Cq r ≠ 0) {G : MvPolynomial (Fin 2) ℚ}
    (hGf : G ∣ fr a b d B Cq r) (hGΨ : G ∣ Psixy 2 a b d B Cq) (h3 : degreeOf 1 G = 3) :
    False := by
  have hd : 0 < d := by nlinarith [sq_nonneg b]
  obtain ⟨hbot, htop⟩ := core_edges toJ0 1 toJ0_const
    (fun p q hp hq => degreeOf_one_mul hp hq) hfr (deg_fr a b d B Cq r).2 hGf hGΨ h3
    ((natDegree_toJ0_le _).trans (deg_fr a b d B Cq r).1)
    ((natDegree_toJ0_le _).trans (deg_Psi2 a b d B Cq).1) ha.ne' (Hp_ne_zero _ _ _)
    (Hp_ne_zero _ _ _) (botX_fr a b d B Cq r ha.ne') (topX_fr a b d B Cq r)
    (botX_S2 a b d B Cq ha.ne') (topX_S2 a b d B Cq)
  have hD1 : d = 1 := edgediv hd htop
  have hAl : (a * d - b ^ 2) / a = 1 := edgediv (div_pos hΔ ha) hbot
  rw [div_eq_one_iff_eq ha.ne', hD1] at hAl
  exact hnd ⟨(pow_eq_zero_iff two_ne_zero).mp (by linarith), hD1⟩

/-- **Lemma 4.13 (width).** -/
theorem widthJ2 : WidthJ2 := by
  intro a b d B Cq r x y G hyp hnd hGΨ
  obtain ⟨ha, hΔ, hne, -, -, -, -, -, -, -, -, -, hGf, -⟩ := hyp
  have hfr : fr a b d B Cq r ≠ 0 := fr_ne_zero ha hΔ hne
  obtain ⟨hG0, hG1⟩ := degreeOf_le_of_dvd hfr hGf
  obtain ⟨hf0, hf1⟩ := deg_fr a b d B Cq r
  refine ⟨?_, ?_⟩
  · by_contra h
    exact width_X ha hΔ (fun h' => hnd ⟨h'.1, Or.inl h'.2⟩) hfr hGf hGΨ (by omega)
  · by_contra h
    exact width_Y ha hΔ (fun h' => hnd ⟨h'.1, Or.inr h'.2⟩) hfr hGf hGΨ (by omega)

/-- **The case `j = 3` of Theorem 4.1.** -/
theorem caseJ3 : CaseJ3 := caseJ3_of widthJ2 decoupled_bound

end NahmDR.D24
