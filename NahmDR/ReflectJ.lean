import NahmDR.Series

/-!
# Transport under the reflection `J` (Proposition 19.1)

`J` (the reflection `q ↦ q⁻¹`) sends the datum `(a, b, d, B, C, X, Y)` to
`(1 - a, -b, 1 - d, 1/2 - B, 1/2 - C, -1 - X, -1 - Y)`. The paper checks the transport
identities for `j ≤ 5` by expanding `Ψ_j`. Here they are proved for every `j` (`lam_reflect`):

  `λ_j(J D) = (-1)^j λ_j(D) + [j = 1] / 6`,

that is, `λ₁(J D) = 1/6 - λ₁(D)` and `λ_j(J D) = (-1)^j λ_j(D)` for `j ≥ 2`.

The proof, with `κ² = -1` in an extension field:

1. `P_k(-1 - u) = (-1)^{k+1} P_k(u)` for `k ≥ 1` (`evalP_reflect`).
2. Hence `U_n(J D; z) = κⁿ U_n(D; κ z) + [n = 2] / 6` (`U_reflect`): for `n ≥ 3` from step 1; for
   `n = 1, 2` from the closed forms, where the shift `1/2` in `B, C` absorbs the exceptional term
   `P₀` at `n = 1`, and leaves the constant `1/6` at `n = 2`.
3. The covariance of `J D` is minus that of `D`, and `z ↦ κ z` turns it back (`wick_twist`).
   With `exp (f + g) = exp f · exp g` this gives `T(J D)(t) = e^{t/6} T(D)(-t)` (`Tcoeff_J`).
4. Taking logarithms (`logSeq_mul`, `logSeq_scale`, `logSeq_exp`) gives the statement over the
   extension field (`lam_J`); naturality (`map_lam`) brings it back to `F`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NahmDR

/-! ## The polynomials `P_k` under `u ↦ -1 - u` -/

section Reflect

open Polynomial

theorem derivative_Pn_comp (k : ℕ) :
    (derivative (Pn k)).comp (-1 - X) = C ((-1 : ℤ) ^ k) * derivative (Pn k) := by
  induction k with
  | zero => simp [Pn]
  | succ k ih =>
    have hP : (Pn (k + 1)).comp (-1 - X) = C ((-1 : ℤ) ^ k) * Pn (k + 1) := by
      simp only [Pn, mul_comp, X_comp, add_comp, one_comp, ih]
      ring
    have hd : derivative ((Pn (k + 1)).comp (-1 - X)) =
        derivative (C ((-1 : ℤ) ^ k) * Pn (k + 1)) := by rw [hP]
    rw [derivative_comp, derivative_C_mul] at hd
    have hρ : derivative ((-1 : ℤ[X]) - X) = -1 := by simp
    rw [hρ, neg_one_mul] at hd
    rw [neg_eq_iff_eq_neg.mp hd, pow_succ, map_mul, map_neg, map_one]
    ring

theorem Pn_comp_reflect (k : ℕ) :
    (Pn (k + 1)).comp (-1 - X) = C ((-1 : ℤ) ^ k) * Pn (k + 1) := by
  simp only [Pn, mul_comp, X_comp, add_comp, one_comp, derivative_Pn_comp]
  ring

end Reflect

variable {K : Type*} [Field K] [CharZero K]

/-- `P_{k+1}(-1 - u) = (-1)^k P_{k+1}(u)`. -/
theorem evalP_reflect (k : ℕ) (u : K) :
    evalP (k + 1) (-1 - u) = (-1) ^ k * evalP (k + 1) u := by
  have h : (-1 - u : K) = ((-1 : Polynomial ℤ) - Polynomial.X).eval₂ (Int.castRingHom K) u := by
    simp
  unfold evalP
  rw [h, ← Polynomial.eval₂_comp, Pn_comp_reflect, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  simp

/-- The form used for `U_n`: the sign `(-1)^{n-j+1}` is `κ^{n + (n+2-2j)}` when `κ² = -1`. -/
theorem evalP_reflect_kappa {κ : K} (hκ : κ ^ 2 = -1) {n j : ℕ} (h1 : j < n) (h2 : 2 * j ≤ n + 2)
    (u : K) : evalP (n - j) (-1 - u) = κ ^ (n + (n + 2 - 2 * j)) * evalP (n - j) u := by
  obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - j - 1, by omega⟩
  have he : n + (n + 2 - 2 * j) = 2 * (k + 2) := by omega
  rw [hk, he, pow_mul, hκ, evalP_reflect]
  ring

/-! ## `U_n` under `J` -/

theorem eval_twist (κ : K) (v : Fin 2 → K) (p : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval v (twist κ p) = MvPolynomial.eval (fun i => κ * v i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [twist_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [twist_X, hp]

set_option maxHeartbeats 1000000 in
theorem U_reflect_one {κ : K} (hκ : κ ^ 2 = -1) (B C X Y : K) :
    U (1 / 2 - B) (1 / 2 - C) (-1 - X) (-1 - Y) 1 = MvPolynomial.C κ * twist κ (U B C X Y 1) := by
  haveI : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [U_one, U_one]
  apply MvPolynomial.funext
  intro v
  simp only [mon, map_add, map_mul, map_pow, eval_twist, MvPolynomial.eval_C, MvPolynomial.eval_X]
  linear_combination ((1 - κ ^ 2) * (X * (1 + X) / 6 * v 0 ^ 3 + Y * (1 + Y) / 6 * v 1 ^ 3) +
    (B + X / 2) * v 0 + (C + Y / 2) * v 1) * hκ

set_option maxHeartbeats 1000000 in
theorem U_reflect_two {κ : K} (hκ : κ ^ 2 = -1) (B C X Y : K) :
    U (1 / 2 - B) (1 / 2 - C) (-1 - X) (-1 - Y) 2 =
      MvPolynomial.C κ ^ 2 * twist κ (U B C X Y 2) + MvPolynomial.C (1 / 6 : K) := by
  haveI : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [U_two, U_two]
  apply MvPolynomial.funext
  intro v
  simp only [mon, map_add, map_mul, map_pow, eval_twist, MvPolynomial.eval_C, MvPolynomial.eval_X]
  linear_combination ((1 - κ ^ 2 + κ ^ 4) *
      (X * (1 + X) * (1 + 2 * X) * v 0 ^ 4 + Y * (1 + Y) * (1 + 2 * Y) * v 1 ^ 4) / 24 +
    (1 - κ ^ 2) * (X * (1 + X) * v 0 ^ 2 + Y * (1 + Y) * v 1 ^ 2) / 4 + (X + Y) / 12) * hκ

theorem U_reflect_ge {κ : K} (hκ : κ ^ 2 = -1) (B C X Y : K) {n : ℕ} (hn : 3 ≤ n) :
    U (1 / 2 - B) (1 / 2 - C) (-1 - X) (-1 - Y) n = MvPolynomial.C κ ^ n * twist κ (U B C X Y n) := by
  have h1 : n ≠ 1 := by omega
  unfold U
  rw [if_neg h1, if_neg h1, sub_zero, sub_zero, map_neg, map_sum, mul_neg, Finset.mul_sum, neg_inj]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < (n + 2) / 2 + 1 := Finset.mem_range.mp hj
  have hjn : j < n := by omega
  have hj2 : 2 * j ≤ n + 2 := by omega
  rw [evalP_reflect_kappa hκ hjn hj2 X, evalP_reflect_kappa hκ hjn hj2 Y]
  simp only [map_mul, map_add, map_pow, twist_C, twist_X]
  ring

/-- **`U_n` under `J`.** `U_n(J D; z) = κⁿ U_n(D; κ z) + [n = 2] / 6` for `n ≥ 1`. -/
theorem U_reflect {κ : K} (hκ : κ ^ 2 = -1) (B C X Y : K) {n : ℕ} (hn : n ≠ 0) :
    U (1 / 2 - B) (1 / 2 - C) (-1 - X) (-1 - Y) n =
      MvPolynomial.C κ ^ n * twist κ (U B C X Y n) +
        (if n = 2 then MvPolynomial.C (1 / 6 : K) else 0) := by
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h
  · rw [U_reflect_one hκ, pow_one, if_neg (show (1 : ℕ) ≠ 2 by decide), add_zero]
  · rw [U_reflect_two hκ, if_pos (rfl : (2 : ℕ) = 2)]
  · rw [U_reflect_ge hκ B C X Y h, if_neg (show n ≠ 2 by omega), add_zero]

theorem fJ_eq {κ : K} (hκ : κ ^ 2 = -1) (B C X Y : K) :
    (fun n => if n = 0 then (0 : MvPolynomial (Fin 2) K)
      else U (1 / 2 - B) (1 / 2 - C) (-1 - X) (-1 - Y) n) =
      fun n => MvPolynomial.C κ ^ n * twist κ (if n = 0 then 0 else U B C X Y n) +
        sqSeq (1 / 6 : K) n := by
  funext n
  by_cases hn : n = 0
  · subst hn
    simp [sqSeq]
  · rw [if_neg hn, if_neg hn, U_reflect hκ B C X Y hn]
    simp only [sqSeq]

/-- `exp (∑ U_n(J D) sⁿ) = exp (∑ κⁿ U_n(D; κ z) sⁿ) · exp (s²/6)`. -/
theorem expSeq_J {κ : K} (hκ : κ ^ 2 = -1) (B C X Y : K) (N : ℕ) :
    expSeq (fun n => if n = 0 then 0 else U (1 / 2 - B) (1 / 2 - C) (-1 - X) (-1 - Y) n) N =
      cauchy (fun m => MvPolynomial.C κ ^ m *
          twist κ (expSeq (fun n => if n = 0 then 0 else U B C X Y n) m))
        (fun m => MvPolynomial.C (sqCoeff (1 / 6 : K) m)) N := by
  rw [fJ_eq hκ B C X Y, expSeq_add
    (fun k => MvPolynomial.C κ ^ k * twist κ (if k = 0 then 0 else U B C X Y k))
    (sqSeq (1 / 6 : K)) (by simp) (by simp [sqSeq])]
  have h1 : expSeq (fun k => MvPolynomial.C κ ^ k * twist κ (if k = 0 then 0 else U B C X Y k)) =
      fun m => MvPolynomial.C κ ^ m *
        twist κ (expSeq (fun n => if n = 0 then 0 else U B C X Y n) m) := by
    funext m
    rw [expSeq_scale, ← expSeq_algHom]
  have h2 : expSeq (sqSeq (1 / 6 : K)) = fun m => MvPolynomial.C (sqCoeff (1 / 6 : K) m) := by
    funext m
    exact expSeq_sqSeq _ m
  rw [h1, h2]

/-! ## `T_j` and `λ_j` under `J` -/

theorem wick_sum {ι : Type*} (s11 s12 s22 : K) (S : Finset ι) (p : ι → MvPolynomial (Fin 2) K) :
    wick s11 s12 s22 (∑ i ∈ S, p i) = ∑ i ∈ S, wick s11 s12 s22 (p i) :=
  map_sum
    ({ toFun := wick s11 s12 s22
       map_zero' := wick_zero s11 s12 s22
       map_add' := wick_add s11 s12 s22 } : MvPolynomial (Fin 2) K →+ K) p S

theorem wick_C_pow_mul_twist_mul_C (s11 s12 s22 κ c : K) (m : ℕ) (p : MvPolynomial (Fin 2) K) :
    wick s11 s12 s22 (MvPolynomial.C κ ^ m * twist κ p * MvPolynomial.C c) =
      c * κ ^ m * wick (κ ^ 2 * s11) (κ ^ 2 * s12) (κ ^ 2 * s22) p := by
  have h : MvPolynomial.C κ ^ m * twist κ p * MvPolynomial.C c =
      MvPolynomial.C (c * κ ^ m) * twist κ p := by
    rw [map_mul, map_pow]
    ring
  rw [h, wick_C_mul, wick_twist]

/-- **`T(J D)(t) = e^{t/6} T(D)(-t)`.** -/
theorem Tcoeff_J {κ : K} (hκ : κ ^ 2 = -1) (a b d B C X Y : K) (j : ℕ) :
    Tcoeff (1 - a) (-b) (1 - d) (1 / 2 - B) (1 / 2 - C) (-1 - X) (-1 - Y) j =
      cauchy (fun i => (-1) ^ i * Tcoeff a b d B C X Y i)
        (fun l => (1 / 6 : K) ^ l / (Nat.factorial l : K)) j := by
  have hD : hessDet (1 - a) (-b) (1 - d) (-1 - X) (-1 - Y) = hessDet a b d X Y := by
    unfold hessDet
    ring
  have e1 : κ ^ 2 * ((1 - d + (-1 - Y)) / hessDet a b d X Y) = (d + Y) / hessDet a b d X Y := by
    rw [hκ]
    ring
  have e2 : κ ^ 2 * (-(-b) / hessDet a b d X Y) = -b / hessDet a b d X Y := by
    rw [hκ]
    ring
  have e3 : κ ^ 2 * ((1 - a + (-1 - X)) / hessDet a b d X Y) = (a + X) / hessDet a b d X Y := by
    rw [hκ]
    ring
  simp only [Tcoeff]
  rw [hD, expSeq_J hκ B C X Y (2 * j)]
  simp only [cauchy]
  rw [wick_sum, sum_range_two_mul _ j]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hii : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hev : (2 * j - 2 * i) % 2 = 0 := by omega
    have hsq : sqCoeff (1 / 6 : K) (2 * j - 2 * i) =
        (1 / 6 : K) ^ (j - i) / (Nat.factorial (j - i) : K) := by
      unfold sqCoeff
      rw [if_pos hev, show (2 * j - 2 * i) / 2 = j - i by omega]
    have hκi : κ ^ (2 * i) = (-1) ^ i := by rw [pow_mul, hκ]
    rw [wick_C_pow_mul_twist_mul_C, e1, e2, e3, hsq, hκi]
    ring
  · intro i hi
    have hodd : ¬ (2 * j - (2 * i + 1)) % 2 = 0 := by omega
    have hz : sqCoeff (1 / 6 : K) (2 * j - (2 * i + 1)) = 0 := by
      unfold sqCoeff
      rw [if_neg hodd]
    rw [hz, map_zero, mul_zero, wick_zero]

/-- **`J` over a field containing `√-1`.** -/
theorem lam_J {κ : K} (hκ : κ ^ 2 = -1) (a b d B C X Y : K) (j : ℕ) :
    lam (1 - a) (-b) (1 - d) (1 / 2 - B) (1 / 2 - C) (-1 - X) (-1 - Y) j =
      (-1) ^ j * lam a b d B C X Y j + if j = 1 then 1 / 6 else 0 := by
  have hprod : 1 + PowerSeries.mk (fun k => if k = 0 then (0 : K) else
        Tcoeff (1 - a) (-b) (1 - d) (1 / 2 - B) (1 / 2 - C) (-1 - X) (-1 - Y) k) =
      (1 + PowerSeries.mk (fun k => if k = 0 then (0 : K) else
        (-1) ^ k * Tcoeff a b d B C X Y k)) *
      (1 + PowerSeries.mk (fun k => if k = 0 then (0 : K) else
        (1 / 6 : K) ^ k / (Nat.factorial k : K))) := by
    rw [one_add_mk_ite
        (fun k => Tcoeff (1 - a) (-b) (1 - d) (1 / 2 - B) (1 / 2 - C) (-1 - X) (-1 - Y) k)
        (Tcoeff_zero _ _ _ _ _ _ _),
      one_add_mk_ite (fun k => (-1) ^ k * Tcoeff a b d B C X Y k) (by simp [Tcoeff_zero]),
      one_add_mk_ite (fun k => (1 / 6 : K) ^ k / (Nat.factorial k : K)) (by simp)]
    refine PowerSeries.ext fun k => ?_
    rw [PowerSeries.coeff_mk, Tcoeff_J hκ, cauchy_eq_coeff]
  have h := logSeq_mul (by simp) (by simp) hprod j
  rw [logSeq_exp] at h
  have hscale : (fun k => if k = 0 then (0 : K) else (-1) ^ k * Tcoeff a b d B C X Y k) =
      fun k => (-1 : K) ^ k * (if k = 0 then 0 else Tcoeff a b d B C X Y k) := by
    funext k
    split_ifs <;> simp
  rw [hscale, logSeq_scale] at h
  unfold lam
  exact h

/-! ## The statement over `F` -/

variable {F : Type*} [Field F] [CharZero F]

/-- **Transport under `J`, all orders.** `λ_j(J D) = (-1)^j λ_j(D) + [j = 1]/6`. -/
theorem lam_reflect (a b d B C X Y : F) (j : ℕ) :
    lam (1 - a) (-b) (1 - d) (1 / 2 - B) (1 / 2 - C) (-1 - X) (-1 - Y) j =
      (-1) ^ j * lam a b d B C X Y j + if j = 1 then 1 / 6 else 0 := by
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure F) (by norm_num : 0 < 2)
  haveI : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  apply (algebraMap F (AlgebraicClosure F)).injective
  rw [map_lam]
  simp only [map_sub, map_one, map_neg, map_div₀, map_ofNat]
  rw [lam_J hκ, map_add, map_mul, map_pow, map_neg, map_one, map_lam]
  have h6 : algebraMap F (AlgebraicClosure F) 6 = 6 := by
    simpa using map_natCast (algebraMap F (AlgebraicClosure F)) 6
  split_ifs
  · rw [map_div₀, map_one, h6]
  · rw [map_zero]

/-- `λ₁(J D) = 1/6 - λ₁(D)`. -/
theorem lam_reflect_one (a b d B C X Y : F) :
    lam (1 - a) (-b) (1 - d) (1 / 2 - B) (1 / 2 - C) (-1 - X) (-1 - Y) 1 =
      1 / 6 - lam a b d B C X Y 1 := by
  rw [lam_reflect, if_pos rfl]
  ring

/-- `λ_j(J D) = (-1)^j λ_j(D)` for `j ≠ 1`. -/
theorem lam_reflect_ne_one {j : ℕ} (hj : j ≠ 1) (a b d B C X Y : F) :
    lam (1 - a) (-b) (1 - d) (1 / 2 - B) (1 / 2 - C) (-1 - X) (-1 - Y) j =
      (-1) ^ j * lam a b d B C X Y j := by
  rw [lam_reflect, if_neg hj, add_zero]

/-- `Ψ_j(J D) = (-1)^j Ψ_j(D)` for `j ≠ 1`. -/
theorem Psi_reflect {j : ℕ} (hj : j ≠ 1) (a b d B C X Y : F) :
    Psi (1 - a) (-b) (1 - d) (1 / 2 - B) (1 / 2 - C) (-1 - X) (-1 - Y) j =
      (-1) ^ j * Psi a b d B C X Y j := by
  have hD : hessDet (1 - a) (-b) (1 - d) (-1 - X) (-1 - Y) = hessDet a b d X Y := by
    unfold hessDet
    ring
  unfold Psi
  rw [hD, lam_reflect_ne_one hj]
  ring

end NahmDR
