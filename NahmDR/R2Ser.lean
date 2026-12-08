import NahmDR.Soft22
import NahmDR.Geom7
import NahmDR.Coefficients

/-!
# Row R2 (Section 23): the cyclotomic branch series

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23
(Lemma 23.3 and Theorem 23.4), in the coordinate `u = x/ξ - 1` of Lemma 23.3.

Let `ω ∈ ℤ₇` with `ω² + ω + 1 = 0` and `ξ = ω/(1 + ω)`, a sixth root of unity with
`ξ/(1 - ξ) = ω`. Write `x = ξ(1 + u)`, `y = ξ(1 + v)` with `‖u‖, ‖v‖ < 1`. If `(x, y)` solves
the Nahm equations `(1 - x)^m = x^α y^β`, `(1 - y)^m = x^β y^δ`, then after raising to the sixth
power (the cyclotomic point solves the powered equations) `Soft22.soft_eq` gives
`1 + v = (1 - ωu)^{e₁}(1 + u)^{e₂}` and `1 - ωv = (1 - ωu)^{e₃}(1 + u)^{e₄}`, with
`e₁ = 1/b`, `e₂ = -a/b`, `e₃ = d/b`, `e₄ = (b² - ad)/b`. Hence `u` is a zero of

  `Φ = (1 + ω) S₁ - ω S₁ Z - 1`,   `S₁ = (1 - ωX)^{-e₃}(1 + X)^{-e₄}`,
  `Z = (1 - ωX)^{e₁}(1 + X)^{e₂}`,

a power series over `ℤ₇` (`point_eqs`), and the Hessian determinant at the point is
`D = b(1 + u) Φ'(u)` (`point_det`), from the formal identity `deriv_identity`

  `b (1 + X)(1 - ωX) Φ' = S₁ ((a(1 - ωX) + ω(1 + X))(dW + ωZ) - b²(1 - ωX) W)`,
  `W = (1 + ω) - ωZ`.

The same statements with `ω' = -1 - ω` describe the opposite (fold) cyclotomic point.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Soft22

namespace NahmDR.R2

/-! ## Binomial coefficients -/

/-- `(n + 1) C(r, n + 1) = C(r, n)(r - n)`. -/
theorem choose_step (r : ℤ_[7]) (n : ℕ) :
    ((n : ℤ_[7]) + 1) * Ring.choose r (n + 1) = Ring.choose r n * (r - n) := by
  have h := Ring.choose_smul_choose r (n := n + 1) (k := n) (Nat.le_succ n)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    nsmul_eq_mul] at h
  push_cast at h
  exact h

/-! ## The series `(1 + κX)^c` over `ℤ₇` -/

/-- `(1 + κX)^c`. -/
def bR (κ c : ℤ_[7]) : PowerSeries ℤ_[7] := rescale κ (binomialSeries ℤ_[7] c)

theorem coeff_bR (κ c : ℤ_[7]) (n : ℕ) : coeff n (bR κ c) = κ ^ n * Ring.choose c n := by
  rw [bR, coeff_rescale, binomialSeries_coeff, smul_eq_mul, mul_one]

theorem bR_add (κ c c' : ℤ_[7]) : bR κ (c + c') = bR κ c * bR κ c' := by
  rw [bR, bR, bR, binomialSeries_add, map_mul]

theorem constantCoeff_bR (κ c : ℤ_[7]) : constantCoeff (bR κ c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_bR, pow_zero, Ring.choose_zero_right, one_mul]

/-- `(1 + κX) d/dX (1 + κX)^c = κc (1 + κX)^c`. -/
theorem bR_deriv (κ c : ℤ_[7]) :
    (1 + C κ * X) * d⁄dX ℤ_[7] (bR κ c) = C (κ * c) * bR κ c := by
  ext n
  rw [add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_C_mul]
  cases n with
  | zero =>
    simp only [coeff_zero_X_mul, mul_zero, add_zero, coeff_derivative, coeff_bR, zero_add,
      pow_one, pow_zero, Ring.choose_one_right, Ring.choose_zero_right, Nat.cast_zero, one_mul,
      mul_one] <;> ring
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative, coeff_bR, coeff_bR]
    have h := choose_step c (k + 1)
    push_cast at h ⊢
    linear_combination κ ^ (k + 2) * h

/-! ## The series of the cyclotomic chart -/

section Cyc

variable (ω : ℤ_[7])

/-- `Z = (1 - ωX)^{e₁}(1 + X)^{e₂}`: the series of `1 + v`. -/
def Zs (e1 e2 : ℤ_[7]) : PowerSeries ℤ_[7] := bR (-ω) e1 * bR 1 e2

/-- `S₁ = (1 - ωX)^{-e₃}(1 + X)^{-e₄}`. -/
def S1 (e3 e4 : ℤ_[7]) : PowerSeries ℤ_[7] := bR (-ω) (-e3) * bR 1 (-e4)

/-- `Φ = (1 + ω) S₁ - ω S₁ Z - 1`. -/
def Phi (e1 e2 e3 e4 : ℤ_[7]) : PowerSeries ℤ_[7] :=
  C (1 + ω) * S1 ω e3 e4 - C ω * (S1 ω e3 e4 * Zs ω e1 e2) - 1

theorem S1_mul_Zs (e1 e2 e3 e4 : ℤ_[7]) :
    S1 ω e3 e4 * Zs ω e1 e2 = bR (-ω) (e1 - e3) * bR 1 (e2 - e4) := by
  rw [S1, Zs, sub_eq_neg_add e1 e3, sub_eq_neg_add e2 e4, bR_add, bR_add]
  ring

theorem coeff_Phi_succ (e1 e2 e3 e4 : ℤ_[7]) (n : ℕ) :
    coeff (n + 1) (Phi ω e1 e2 e3 e4) =
      (1 + ω) * coeff (n + 1) (bR (-ω) (-e3) * bR 1 (-e4)) -
        ω * coeff (n + 1) (bR (-ω) (e1 - e3) * bR 1 (e2 - e4)) := by
  rw [Phi, S1_mul_Zs, map_sub, map_sub, coeff_C_mul, coeff_C_mul, coeff_one,
    if_neg (show n + 1 ≠ 0 by omega), sub_zero, S1]

theorem constantCoeff_Phi (e1 e2 e3 e4 : ℤ_[7]) : constantCoeff (Phi ω e1 e2 e3 e4) = 0 := by
  simp only [Phi, S1, Zs, map_sub, map_mul, constantCoeff_C, constantCoeff_bR, map_one] <;> ring

/-- `R = Φ/X`. -/
def Rser (e1 e2 e3 e4 : ℤ_[7]) : PowerSeries ℤ_[7] :=
  PowerSeries.mk fun n => coeff (n + 1) (Phi ω e1 e2 e3 e4)

theorem coeff_Rser (e1 e2 e3 e4 : ℤ_[7]) (n : ℕ) :
    coeff n (Rser ω e1 e2 e3 e4) = coeff (n + 1) (Phi ω e1 e2 e3 e4) := by
  rw [Rser, coeff_mk]

theorem Phi_eq_X_mul (e1 e2 e3 e4 : ℤ_[7]) : Phi ω e1 e2 e3 e4 = X * Rser ω e1 e2 e3 e4 := by
  ext n
  cases n with
  | zero => rw [coeff_zero_X_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_Phi]
  | succ k => rw [coeff_succ_X_mul, coeff_Rser]

/-- **The derivative identity.** With `W = (1 + ω) - ωZ`,
`b (1 + X)(1 - ωX) Φ' = S₁ ((a(1 - ωX) + ω(1 + X))(dW + ωZ) - b²(1 - ωX) W)`. -/
theorem deriv_identity {e1 e2 e3 e4 a b d : ℤ_[7]} (r1 : b * e1 = 1) (r2 : b * e2 = -a)
    (r3 : b * e3 = d) (r4 : b * e4 = b ^ 2 - a * d) :
    C b * ((1 + X) * ((1 - C ω * X) * d⁄dX ℤ_[7] (Phi ω e1 e2 e3 e4))) =
      S1 ω e3 e4 * ((C a * (1 - C ω * X) + C ω * (1 + X)) *
          (C d * (C (1 + ω) - C ω * Zs ω e1 e2) + C ω * Zs ω e1 e2) -
        C (b ^ 2) * (1 - C ω * X) * (C (1 + ω) - C ω * Zs ω e1 e2)) := by
  have hA2 : (1 : PowerSeries ℤ_[7]) + C (-ω) * X = 1 - C ω * X := by
    rw [map_neg, neg_mul, ← sub_eq_add_neg]
  have hA1 : (1 : PowerSeries ℤ_[7]) + C 1 * X = 1 + X := by rw [map_one, one_mul]
  have hP : (1 - C ω * X) * d⁄dX ℤ_[7] (bR (-ω) e1) = -(C ω * C e1) * bR (-ω) e1 := by
    have h := bR_deriv (-ω) e1
    rw [hA2, map_mul, map_neg, neg_mul] at h
    exact h
  have hQ : (1 + X) * d⁄dX ℤ_[7] (bR 1 e2) = C e2 * bR 1 e2 := by
    have h := bR_deriv 1 e2
    rw [hA1, one_mul] at h
    exact h
  have hPp : (1 - C ω * X) * d⁄dX ℤ_[7] (bR (-ω) (-e3)) = C ω * C e3 * bR (-ω) (-e3) := by
    have h := bR_deriv (-ω) (-e3)
    rw [hA2, neg_mul_neg, map_mul] at h
    exact h
  have hQp : (1 + X) * d⁄dX ℤ_[7] (bR 1 (-e4)) = -C e4 * bR 1 (-e4) := by
    have h := bR_deriv 1 (-e4)
    rw [hA1, one_mul, map_neg] at h
    exact h
  have s1 : C b * C e1 = (1 : PowerSeries ℤ_[7]) := by rw [← map_mul, r1, map_one]
  have s2 : C b * C e2 = -C a := by rw [← map_mul, r2, map_neg]
  have s3 : C b * C e3 = C d := by rw [← map_mul, r3]
  have s4 : C b * C e4 = C b ^ 2 - C a * C d := by
    rw [← map_mul, r4, map_sub, map_pow, map_mul]
  have hD : d⁄dX ℤ_[7] (Phi ω e1 e2 e3 e4) =
      C (1 + ω) * (bR (-ω) (-e3) * d⁄dX ℤ_[7] (bR 1 (-e4)) +
          bR 1 (-e4) * d⁄dX ℤ_[7] (bR (-ω) (-e3))) -
        C ω * (bR (-ω) (-e3) * bR 1 (-e4) * (bR (-ω) e1 * d⁄dX ℤ_[7] (bR 1 e2) +
            bR 1 e2 * d⁄dX ℤ_[7] (bR (-ω) e1)) +
          bR (-ω) e1 * bR 1 e2 * (bR (-ω) (-e3) * d⁄dX ℤ_[7] (bR 1 (-e4)) +
            bR 1 (-e4) * d⁄dX ℤ_[7] (bR (-ω) (-e3)))) := by
    simp only [Phi, S1, Zs, map_sub, Derivation.leibniz, smul_eq_mul, derivative_C, mul_zero,
      add_zero, Derivation.map_one_eq_zero, sub_zero] <;> ring
  rw [hD, S1, Zs, map_add, map_one, map_pow]
  linear_combination
    C b * (1 + C ω - C ω * (bR (-ω) e1 * bR 1 e2)) * bR (-ω) (-e3) * (1 - C ω * X) * hQp +
    C b * (1 + C ω - C ω * (bR (-ω) e1 * bR 1 e2)) * bR 1 (-e4) * (1 + X) * hPp -
    C b * C ω * (bR (-ω) (-e3) * bR 1 (-e4)) * bR (-ω) e1 * (1 - C ω * X) * hQ -
    C b * C ω * (bR (-ω) (-e3) * bR 1 (-e4)) * bR 1 e2 * (1 + X) * hP -
    (bR (-ω) (-e3) * bR 1 (-e4)) * (1 + C ω - C ω * (bR (-ω) e1 * bR 1 e2)) *
      (1 - C ω * X) * s4 +
    (bR (-ω) (-e3) * bR 1 (-e4)) * (1 + C ω - C ω * (bR (-ω) e1 * bR 1 e2)) * C ω *
      (1 + X) * s3 -
    C ω * (bR (-ω) (-e3) * bR 1 (-e4)) * (bR (-ω) e1 * bR 1 e2) * (1 - C ω * X) * s2 +
    C ω ^ 2 * (bR (-ω) (-e3) * bR 1 (-e4)) * (bR (-ω) e1 * bR 1 e2) * (1 + X) * s1

end Cyc

/-! ## Values on the open unit disc -/

theorem coe_ιZ (c : ℤ_[7]) : ((ιZ c : O7) : C7) = ιC c := rfl

section Values

variable {u : O7} (hu : ‖(u : C7)‖ < 1)

/-- Evaluation at `u`, a ring map `ℤ₇⟦X⟧ → O7`. -/
def evU : PowerSeries ℤ_[7] →+* O7 := PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hu)

theorem evU_C (c : ℤ_[7]) : evU hu (C c) = ιZ c := by
  rw [evU, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]

theorem evU_X : evU hu X = u := by
  rw [evU, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

theorem coe_evU (g : PowerSeries ℤ_[7]) :
    ((evU hu g : O7) : C7) = StrassmannC.ev (fun n => ιC (coeff n g)) (u : C7) :=
  coe_eval₂Hom_eq_ev g hu

/-- The value of `(1 + κX)^c` at `u` is the branch value at `t = κu`. -/
theorem coe_evU_bR (κ c : ℤ_[7]) {t : O7} (ht : ‖(t : C7)‖ < 1) (e : (t : C7) = ιC κ * (u : C7)) :
    ((evU hu (bR κ c) : O7) : C7) = cbr c ht := by
  rw [coe_evU, cbr, br, coe_eval₂Hom_eq_ev _ ht, StrassmannC.ev, StrassmannC.ev, e]
  refine tsum_congr fun n => ?_
  rw [coeff_bR, binomialSeries_coeff, smul_eq_mul, mul_one, map_mul, map_pow, mul_pow]
  ring

end Values

/-! ## The cyclotomic point -/

section Point

variable {ω : ℤ_[7]} (hω : ω ^ 2 + ω + 1 = 0)

/-- `ξ = ω/(1 + ω)`. -/
def xiC (ω : ℤ_[7]) : C7 := ιC ω / (1 + ιC ω)

include hω in
theorem w_rel : ιC ω ^ 2 + ιC ω + 1 = 0 := by
  have h := congrArg ιC hω
  rwa [map_add, map_add, map_pow, map_one, map_zero] at h

include hω in
theorem one_add_w_mul : (1 + ιC ω) * -ιC ω = 1 := by
  linear_combination -(w_rel hω)

include hω in
theorem one_add_w_ne : 1 + ιC ω ≠ 0 := by
  intro h
  have := one_add_w_mul hω
  rw [h, zero_mul] at this
  exact zero_ne_one this

include hω in
theorem norm_w : ‖ιC ω‖ = 1 := by
  have h3 : ιC ω ^ 3 = 1 := by linear_combination (ιC ω - 1) * w_rel hω
  have := congrArg norm h3
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this

include hω in
theorem xiC_eq : xiC ω = -(ιC ω) ^ 2 := by
  rw [xiC, div_eq_iff (one_add_w_ne hω)]
  linear_combination (ιC ω) * w_rel hω

include hω in
theorem xiC_pow_six : xiC ω ^ 6 = 1 := by
  rw [xiC_eq hω]
  have h3 : ιC ω ^ 3 = 1 := by linear_combination (ιC ω - 1) * w_rel hω
  calc (-(ιC ω) ^ 2) ^ 6 = (ιC ω ^ 3) ^ 4 := by ring
    _ = 1 := by rw [h3, one_pow]

include hω in
theorem one_sub_xiC : 1 - xiC ω = -ιC ω := by
  rw [xiC_eq hω]
  linear_combination w_rel hω

include hω in
theorem one_sub_xiC_pow_six : (1 - xiC ω) ^ 6 = 1 := by
  rw [one_sub_xiC hω]
  have h3 : ιC ω ^ 3 = 1 := by linear_combination (ιC ω - 1) * w_rel hω
  calc (-ιC ω) ^ 6 = (ιC ω ^ 3) ^ 2 := by ring
    _ = 1 := by rw [h3, one_pow]

include hω in
/-- `1 - ξ(1 + s) = (1 - ξ)(1 - ωs)`. -/
theorem one_sub_xi_mul (s : C7) : 1 - xiC ω * (1 + s) = (1 - xiC ω) * (1 - ιC ω * s) := by
  rw [one_sub_xiC hω, xiC_eq hω]
  linear_combination w_rel hω

/-- A sixth root of unity disappears from sixfold powers. -/
theorem zpow_six_mul {z : C7} (hz : z ^ 6 = 1) (k : ℤ) : z ^ (6 * k) = 1 := by
  rw [zpow_mul, zpow_ofNat, hz, one_zpow]

include hω in
/-- The sixfold Nahm equation at `x = ξ(1 + s)`, `y = ξ(1 + t)`. -/
theorem six_eq {m : ℕ} {α β : ℤ} {x y s t : C7} (hx : x = xiC ω * (1 + s))
    (hy : y = xiC ω * (1 + t)) (E : (1 - x) ^ m = x ^ α * y ^ β) :
    (1 - ιC ω * s) ^ (6 * m) = (1 + s) ^ (6 * α) * (1 + t) ^ (6 * β) := by
  have h6 : ((1 - x) ^ m) ^ 6 = (x ^ α * y ^ β) ^ 6 := by rw [E]
  have eL : ((1 - x) ^ m) ^ 6 = (1 - ιC ω * s) ^ (6 * m) := by
    rw [hx, one_sub_xi_mul hω, ← pow_mul, mul_pow, mul_comm m 6, pow_mul (1 - xiC ω) 6 m,
      one_sub_xiC_pow_six hω, one_pow, one_mul]
  have hpow : ∀ (z : C7) (k : ℤ), ((xiC ω * z) ^ k) ^ 6 = z ^ (6 * k) := by
    intro z k
    rw [← zpow_natCast, ← zpow_mul, mul_zpow, mul_comm k, Nat.cast_ofNat,
      zpow_six_mul (xiC_pow_six hω), one_mul]
  have eR : (x ^ α * y ^ β) ^ 6 = (1 + s) ^ (6 * α) * (1 + t) ^ (6 * β) := by
    rw [hx, hy, mul_pow, hpow, hpow]
  exact eL.symm.trans (h6.trans eR)

include hω in
/-- **The point equations.** If `x = ξ(1 + u)` and `y = ξ(1 + v)` solve the Nahm equations,
then `1 + v = Z(u)` and `Φ(u) = 0`. -/
theorem point_eqs {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (hβ : ‖(β : C7)‖ = 1)
    {e1 e2 e3 e4 : ℤ_[7]} (r1 : (β : ℤ_[7]) * e1 = (m : ℤ_[7]))
    (r2 : (β : ℤ_[7]) * e2 = -(α : ℤ_[7])) (r3 : (m : ℤ_[7]) * e3 = (δ : ℤ_[7]) * e1)
    (r4 : (m : ℤ_[7]) * e4 = (β : ℤ_[7]) + (δ : ℤ_[7]) * e2)
    {u : O7} (hu : ‖(u : C7)‖ < 1) {x y v : C7} (hv : ‖v‖ < 1)
    (hx : x = xiC ω * (1 + (u : C7))) (hy : y = xiC ω * (1 + v))
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ) :
    1 + v = ((evU hu (Zs ω e1 e2) : O7) : C7) ∧
      1 - ιC ω * v = (((evU hu (S1 ω e3 e4) : O7) : C7))⁻¹ ∧ evU hu (Phi ω e1 e2 e3 e4) = 0 := by
  have nw := norm_w hω
  -- the point `-ωu` of the disc
  have hξ : ‖((ιZ (-ω) * u : O7) : C7)‖ < 1 := by
    show ‖ιC (-ω) * (u : C7)‖ < 1
    rw [norm_mul, map_neg, norm_neg, nw, one_mul]
    exact hu
  have eξ : ((ιZ (-ω) * u : O7) : C7) = ιC (-ω) * (u : C7) := rfl
  have e1u : (u : C7) = ιC 1 * (u : C7) := by rw [map_one, one_mul]
  -- the sixfold equations in the form of `soft_eq`
  have k1 : (1 + ((ιZ (-ω) * u : O7) : C7)) ^ (6 * m) =
      (1 + (u : C7)) ^ (6 * α) * (1 + v) ^ (6 * β) := by
    rw [eξ, map_neg, neg_mul, ← sub_eq_add_neg]
    exact six_eq hω hx hy E1
  have E2' : (1 - y) ^ m = y ^ δ * x ^ β := by rw [E2, mul_comm]
  have k2 : (1 + -(ιC ω * v)) ^ (6 * m) = (1 + v) ^ (6 * δ) * (1 + (u : C7)) ^ (6 * β) := by
    rw [← sub_eq_add_neg]
    exact six_eq hω hy hx E2'
  have hm6 : Nat.Coprime 7 (6 * m) := Nat.Coprime.mul_right (by norm_num) hm
  have hβ6 : ‖((6 * β : ℤ) : C7)‖ = 1 := by
    push_cast
    rw [norm_mul, hβ, mul_one]
    exact_mod_cast C7.norm_natCast_eq_one (N := 6) (by norm_num)
  have r1' : ((6 * β : ℤ) : ℤ_[7]) * e1 = ((6 * m : ℕ) : ℤ_[7]) := by
    push_cast; linear_combination 6 * r1
  have r2' : ((6 * β : ℤ) : ℤ_[7]) * e2 = -((6 * α : ℤ) : ℤ_[7]) := by
    push_cast; linear_combination 6 * r2
  have r3' : ((6 * m : ℕ) : ℤ_[7]) * e3 = ((6 * δ : ℤ) : ℤ_[7]) * e1 := by
    push_cast; linear_combination 6 * r3
  have r4' : ((6 * m : ℕ) : ℤ_[7]) * e4 = ((6 * β : ℤ) : ℤ_[7]) + ((6 * δ : ℤ) : ℤ_[7]) * e2 := by
    push_cast; linear_combination 6 * r4
  have hY : ‖ιC ω‖ ≤ 1 := nw.le
  obtain ⟨b1, b2⟩ := soft_eq hm6 hβ6 r1' r2' r3' r4' hξ hu hY hv k1 k2
  -- the values of the series
  have vZ : ((evU hu (Zs ω e1 e2) : O7) : C7) = cbr e1 hξ * cbr e2 hu := by
    rw [Zs, map_mul, MulMemClass.coe_mul, coe_evU_bR hu (-ω) e1 hξ eξ,
      coe_evU_bR hu 1 e2 hu e1u]
  have vS : ((evU hu (S1 ω e3 e4) : O7) : C7) = cbr (-e3) hξ * cbr (-e4) hu := by
    rw [S1, map_mul, MulMemClass.coe_mul, coe_evU_bR hu (-ω) (-e3) hξ eξ,
      coe_evU_bR hu 1 (-e4) hu e1u]
  have hSW : ((evU hu (S1 ω e3 e4) : O7) : C7) * (1 - ιC ω * v) = 1 := by
    rw [vS, sub_eq_add_neg, b2, cbr_neg, cbr_neg]
    have n3 : cbr e3 hξ ≠ 0 := by
      intro h0
      have := cbr_pu e3 hξ
      rw [h0, zero_sub, norm_neg, norm_one] at this
      exact lt_irrefl _ this
    have n4 : cbr e4 hu ≠ 0 := by
      intro h0
      have := cbr_pu e4 hu
      rw [h0, zero_sub, norm_neg, norm_one] at this
      exact lt_irrefl _ this
    rw [mul_mul_mul_comm, inv_mul_cancel₀ n3, inv_mul_cancel₀ n4, one_mul]
  refine ⟨b1.trans vZ.symm, eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hSW), ?_⟩
  · apply Subtype.ext
    have e : ((evU hu (Phi ω e1 e2 e3 e4) : O7) : C7) =
        (1 + ιC ω) * ((evU hu (S1 ω e3 e4) : O7) : C7) -
          ιC ω * (((evU hu (S1 ω e3 e4) : O7) : C7) * ((evU hu (Zs ω e1 e2) : O7) : C7)) - 1 := by
      simp only [Phi, map_sub, map_mul, map_one, evU_C, map_add, AddSubgroupClass.coe_sub,
        MulMemClass.coe_mul, AddMemClass.coe_add, OneMemClass.coe_one, coe_ιZ] <;> ring
    rw [e, ← b1.trans vZ.symm, ZeroMemClass.coe_zero]
    linear_combination hSW

include hω in
/-- **The determinant at the point.** `D = b(1 + u) Φ'(u)`. -/
theorem point_det {e1 e2 e3 e4 a b d : ℤ_[7]} (r1 : b * e1 = 1) (r2 : b * e2 = -a)
    (r3 : b * e3 = d) (r4 : b * e4 = b ^ 2 - a * d)
    {u : O7} (hu : ‖(u : C7)‖ < 1) {x y v : C7} (hv : ‖v‖ < 1)
    (hx : x = xiC ω * (1 + (u : C7))) (hy : y = xiC ω * (1 + v))
    (hZ : 1 + v = ((evU hu (Zs ω e1 e2) : O7) : C7))
    (hS : 1 - ιC ω * v = (((evU hu (S1 ω e3 e4) : O7) : C7))⁻¹) :
    hessDet (ιC a) (ιC b) (ιC d) (x / (1 - x)) (y / (1 - y)) =
      ιC b * (1 + (u : C7)) * ((evU hu (d⁄dX ℤ_[7] (Phi ω e1 e2 e3 e4)) : O7) : C7) := by
  have nw := norm_w hω
  have hw0 : ιC ω ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at nw
    exact zero_ne_one nw
  -- `1 - ωu` and `1 - ωv` are units
  have hu1 : 1 - ιC ω * (u : C7) ≠ 0 := by
    intro h0
    have h1 : ιC ω * (u : C7) = 1 := by linear_combination -h0
    have h2 := congrArg norm h1
    rw [norm_mul, nw, one_mul, norm_one] at h2
    rw [h2] at hu
    exact lt_irrefl _ hu
  have hv1 : 1 - ιC ω * v ≠ 0 := by
    intro h0
    have h1 : ιC ω * v = 1 := by linear_combination -h0
    have h2 := congrArg norm h1
    rw [norm_mul, nw, one_mul, norm_one] at h2
    rw [h2] at hv
    exact lt_irrefl _ hv
  have hS0 : ((evU hu (S1 ω e3 e4) : O7) : C7) ≠ 0 := by
    intro h0
    rw [h0, inv_zero] at hS
    exact hv1 hS
  have hSW : ((evU hu (S1 ω e3 e4) : O7) : C7) * (1 - ιC ω * v) = 1 := by
    rw [hS, mul_inv_cancel₀ hS0]
  -- the evaluated identity
  have hid := congrArg (fun g => ((evU hu g : O7) : C7)) (deriv_identity ω r1 r2 r3 r4)
  simp only [map_mul, map_add, map_sub, map_one, map_pow, evU_C, evU_X, MulMemClass.coe_mul,
    AddMemClass.coe_add, AddSubgroupClass.coe_sub, OneMemClass.coe_one, SubmonoidClass.coe_pow,
    coe_ιZ] at hid
  rw [← hZ] at hid
  -- the coordinates `X`, `Y`
  have hX : x / (1 - x) = ιC ω * (1 + (u : C7)) / (1 - ιC ω * (u : C7)) := by
    have hd1 : -ιC ω * (1 - ιC ω * (u : C7)) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hw0) hu1
    rw [hx, one_sub_xi_mul hω, one_sub_xiC hω, xiC_eq hω, div_eq_div_iff hd1 hu1]
    ring
  have hY : y / (1 - y) = ιC ω * (1 + v) / (1 - ιC ω * v) := by
    have hd1 : -ιC ω * (1 - ιC ω * v) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hw0) hv1
    rw [hy, one_sub_xi_mul hω, one_sub_xiC hω, xiC_eq hω, div_eq_div_iff hd1 hv1]
    ring
  have hXa : ιC a + ιC ω * (1 + (u : C7)) / (1 - ιC ω * (u : C7)) =
      (ιC a * (1 - ιC ω * (u : C7)) + ιC ω * (1 + (u : C7))) / (1 - ιC ω * (u : C7)) := by
    rw [eq_div_iff hu1, add_mul, div_mul_cancel₀ _ hu1]
  have hYd : ιC d + ιC ω * (1 + v) / (1 - ιC ω * v) =
      (ιC d * (1 - ιC ω * v) + ιC ω * (1 + v)) / (1 - ιC ω * v) := by
    rw [eq_div_iff hv1, add_mul, div_mul_cancel₀ _ hv1]
  rw [hX, hY, hessDet, hXa, hYd, div_mul_div_comm, sub_eq_iff_eq_add,
    div_eq_iff (mul_ne_zero hu1 hv1)]
  linear_combination (-(1 - ιC ω * v)) * hid -
    ((ιC a * (1 - ιC ω * (u : C7)) + ιC ω * (1 + (u : C7))) *
        (ιC d * (1 - ιC ω * v) + ιC ω * (1 + v)) -
      ιC b ^ 2 * (1 - ιC ω * (u : C7)) * (1 - ιC ω * v)) * hSW

end Point

/-! ## The cube root of unity in `ℤ₇` -/

/-- **Hensel.** There is `w ∈ ℤ₇` with `w² + w + 1 = 0` and `w ≡ 2 (mod 7)`. -/
theorem exists_w7 : ∃ w : ℤ_[7], w ^ 2 + w + 1 = 0 ∧ ‖w - 2‖ < 1 := by
  set F : Polynomial ℤ := Polynomial.X ^ 2 + Polynomial.X + 1 with hF
  have e1 : Polynomial.aeval (2 : ℤ_[7]) F = 7 := by
    rw [hF]
    simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
    norm_num
  have e2 : Polynomial.aeval (2 : ℤ_[7]) (Polynomial.derivative F) = 5 := by
    rw [hF]
    simp only [Polynomial.derivative_add, Polynomial.derivative_X_sq, Polynomial.derivative_X,
      Polynomial.derivative_one, map_add, map_mul, Polynomial.aeval_X, map_one, map_zero,
      map_ofNat, Polynomial.aeval_C]
    norm_num
  have n7 : ‖(7 : ℤ_[7])‖ = 7⁻¹ := by
    rw [← norm_ιC, map_ofNat]
    exact NahmDR.Gauss7.C7.norm_seven
  have n5 : ‖(5 : ℤ_[7])‖ = 1 := by
    rw [← norm_ιC, map_ofNat]
    exact_mod_cast C7.norm_natCast_eq_one (N := 5) (by norm_num)
  have hnorm : ‖Polynomial.aeval (2 : ℤ_[7]) F‖ <
      ‖Polynomial.aeval (2 : ℤ_[7]) (Polynomial.derivative F)‖ ^ 2 := by
    rw [e1, e2, n7, n5]
    norm_num
  obtain ⟨z, hz, hz2, -, -⟩ := hensels_lemma hnorm
  refine ⟨z, ?_, ?_⟩
  · rw [hF] at hz
    simpa only [map_add, map_pow, Polynomial.aeval_X, map_one] using hz
  · rw [e2, n5] at hz2
    exact hz2

end NahmDR.R2
