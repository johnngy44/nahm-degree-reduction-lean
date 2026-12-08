import Mathlib

/-!
# The determinant conic: polynomial algebra

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4, the case of a component of degree `(2, 2)`. This file depends only on Mathlib.

In the coordinates `X = -a - b κ`, `Y = -d - b μ` the determinant is `D = b² (κ μ - 1)`. A
polynomial `P = ∑ⱼ Pⱼ(κ) μʲ` of degree at most `N` in `μ` has, along the conic `κ μ = 1 + w`,
the expansion `κᴺ P = ∑ⱼ κᴺ⁻ʲ (1 + w)ʲ Pⱼ`, whose terms of order `0` and `1` in `w` are

* `con0 N P = ∑ⱼ κᴺ⁻ʲ Pⱼ` and `con1 N P = ∑ⱼ j κᴺ⁻ʲ Pⱼ`.

They satisfy `con0 (M + N) (P Q) = con0 M P · con0 N Q` and the Leibniz rule for `con1`
(`con0_mul`, `con1_mul`; through `Polynomial.reflect_mul`).

The rest of the file is elementary algebra over `ℚ` used at a point `κ = k` of the conic:

* `vanish8`: a polynomial function of degree at most `8` that vanishes on `ℚ` has zero
  coefficients (nine evaluations).
* `exists_shift2`, `exists_shift4`: the expansion of `A(s + k)` for `A` of degree at most `2`, `4`.
* `cubic_repeated_root`, `cubic_isCoprime`: a cubic with zero discriminant has a rational repeated
  root; otherwise it is coprime to its derivative (explicit Bézout identity).
* `conic_coeffs`: the coefficient equations at `κ = k` of the four product identities
  `g₀ ℓ₀ = c Q²`, `g₁ ℓ₀ + g₀ ℓ₁ = F₁`, `g₀ j₀ = P₂₀`, `g₁ j₀ + g₀ j₁ = P₂₁`.
* `double_root_arith`, `triple_root_arith`: these equations are contradictory at a repeated root
  of `Q` under the stated nonvanishing conditions.
-/

noncomputable section

namespace NahmDR.D24

open Polynomial

/-! ## Order `0` and order `1` along the conic -/

section Con

variable {R : Type*} [CommRing R]

/-- `∑ⱼ κᴺ⁻ʲ Pⱼ` for `P = ∑ⱼ Pⱼ μʲ`. -/
def con0 (N : ℕ) (P : R[X][X]) : R[X] :=
  ∑ i ∈ Finset.range (N + 1), P.coeff (N - i) * X ^ i

/-- `∑ⱼ j κᴺ⁻ʲ Pⱼ`. -/
def con1 (N : ℕ) (P : R[X][X]) : R[X] := con0 N (X * derivative P)

theorem con0_eq_eval_reflect {N : ℕ} {P : R[X][X]} (hP : P.natDegree ≤ N) :
    con0 N P = (reflect N P).eval X := by
  have hdeg : (reflect N P).natDegree < N + 1 := by
    rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_reflect, revAt_eq_self_of_lt hi]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hi)
  rw [con0, eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_reflect, revAt_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

theorem con0_mul {M N : ℕ} {P Q : R[X][X]} (hP : P.natDegree ≤ M) (hQ : Q.natDegree ≤ N) :
    con0 (M + N) (P * Q) = con0 M P * con0 N Q := by
  rw [con0_eq_eval_reflect (natDegree_mul_le_of_le hP hQ), con0_eq_eval_reflect hP,
    con0_eq_eval_reflect hQ, reflect_mul P Q hP hQ, eval_mul]

theorem con0_add (N : ℕ) (P Q : R[X][X]) : con0 N (P + Q) = con0 N P + con0 N Q := by
  simp only [con0, coeff_add, add_mul, Finset.sum_add_distrib]

theorem natDegree_X_mul_derivative_le {S : Type*} [CommRing S] (P : S[X]) :
    (X * derivative P).natDegree ≤ P.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  cases n with
  | zero => exact absurd hn (Nat.not_lt_zero _)
  | succ m =>
    rw [coeff_X_mul, coeff_derivative, coeff_eq_zero_of_natDegree_lt hn, zero_mul]

theorem coeff_X_mul_derivative {S : Type*} [CommRing S] (P : S[X]) (j : ℕ) :
    (X * derivative P).coeff j = (j : S) * P.coeff j := by
  cases j with
  | zero => simp
  | succ m =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

theorem con1_mul {M N : ℕ} {P Q : R[X][X]} (hP : P.natDegree ≤ M) (hQ : Q.natDegree ≤ N) :
    con1 (M + N) (P * Q) = con1 M P * con0 N Q + con0 M P * con1 N Q := by
  have e : X * derivative (P * Q) = X * derivative P * Q + P * (X * derivative Q) := by
    rw [derivative_mul]
    ring
  rw [con1, e, con0_add, con0_mul ((natDegree_X_mul_derivative_le P).trans hP) hQ,
    con0_mul hP ((natDegree_X_mul_derivative_le Q).trans hQ)]
  rfl

theorem con1_eq_sum (N : ℕ) (P : R[X][X]) :
    con1 N P = ∑ i ∈ Finset.range (N + 1), ((N - i : ℕ) : R[X]) * P.coeff (N - i) * X ^ i := by
  simp only [con1, con0, coeff_X_mul_derivative]

theorem natDegree_con0_le {N D : ℕ} {P : R[X][X]} (hc : ∀ j, (P.coeff j).natDegree ≤ D) :
    (con0 N P).natDegree ≤ D + N := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact (natDegree_mul_le_of_le (hc _) (natDegree_X_pow_le i)).trans (Nat.add_le_add_left hi' D)

theorem natDegree_con1_le {N D : ℕ} {P : R[X][X]} (hc : ∀ j, (P.coeff j).natDegree ≤ D) :
    (con1 N P).natDegree ≤ D + N := by
  refine natDegree_con0_le fun j => ?_
  rw [coeff_X_mul_derivative]
  exact (natDegree_mul_le_of_le (natDegree_natCast j).le (hc j)).trans (Nat.zero_add D).le

end Con

/-! ## Polynomial functions on `ℚ` -/

/-- A polynomial function of degree at most `8` that vanishes on `ℚ` has zero coefficients. -/
theorem vanish8 {c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℚ}
    (h : ∀ s : ℚ, c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4 + c5 * s ^ 5 + c6 * s ^ 6 +
      c7 * s ^ 7 + c8 * s ^ 8 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 ∧ c6 = 0 ∧ c7 = 0 ∧ c8 = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  have hm2 := h (-2)
  have h3 := h 3
  have hm3 := h (-3)
  have h4 := h 4
  have hm4 := h (-4)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h0
  · linear_combination (4 / 5) * h1 + (-4 / 5) * hm1 + (-1 / 5) * h2 + (1 / 5) * hm2 +
      (4 / 105) * h3 + (-4 / 105) * hm3 + (-1 / 280) * h4 + (1 / 280) * hm4
  · linear_combination (-205 / 144) * h0 + (4 / 5) * h1 + (4 / 5) * hm1 + (-1 / 10) * h2 +
      (-1 / 10) * hm2 + (4 / 315) * h3 + (4 / 315) * hm3 + (-1 / 1120) * h4 + (-1 / 1120) * hm4
  · linear_combination (-61 / 180) * h1 + (61 / 180) * hm1 + (169 / 720) * h2 +
      (-169 / 720) * hm2 + (-1 / 20) * h3 + (1 / 20) * hm3 + (7 / 1440) * h4 + (-7 / 1440) * hm4
  · linear_combination (91 / 192) * h0 + (-61 / 180) * h1 + (-61 / 180) * hm1 +
      (169 / 1440) * h2 + (169 / 1440) * hm2 + (-1 / 60) * h3 + (-1 / 60) * hm3 +
      (7 / 5760) * h4 + (7 / 5760) * hm4
  · linear_combination (29 / 720) * h1 + (-29 / 720) * hm1 + (-13 / 360) * h2 +
      (13 / 360) * hm2 + (1 / 80) * h3 + (-1 / 80) * hm3 + (-1 / 720) * h4 + (1 / 720) * hm4
  · linear_combination (-5 / 96) * h0 + (29 / 720) * h1 + (29 / 720) * hm1 + (-13 / 720) * h2 +
      (-13 / 720) * hm2 + (1 / 240) * h3 + (1 / 240) * hm3 + (-1 / 2880) * h4 + (-1 / 2880) * hm4
  · linear_combination (-1 / 720) * h1 + (1 / 720) * hm1 + (1 / 720) * h2 + (-1 / 720) * hm2 +
      (-1 / 1680) * h3 + (1 / 1680) * hm3 + (1 / 10080) * h4 + (-1 / 10080) * hm4
  · linear_combination (1 / 576) * h0 + (-1 / 720) * h1 + (-1 / 720) * hm1 + (1 / 1440) * h2 +
      (1 / 1440) * hm2 + (-1 / 5040) * h3 + (-1 / 5040) * hm3 + (1 / 40320) * h4 +
      (1 / 40320) * hm4

/-- The expansion of `A(s + k)` in powers of `s`. -/
theorem eval_shift {A : ℚ[X]} {n : ℕ} (h : A.natDegree ≤ n) (k s : ℚ) :
    A.eval (s + k) = ∑ i ∈ Finset.range (n + 1), (A.comp (X + C k)).coeff i * s ^ i := by
  have h' : (A.comp (X + C k)).natDegree ≤ n := by
    refine natDegree_comp_le.trans ?_
    rw [natDegree_X_add_C, mul_one]
    exact h
  have h'' : (A.comp (X + C k)).natDegree < n + 1 := Nat.lt_succ_of_le h'
  rw [← eval_eq_sum_range' h'' s, eval_comp, eval_add, eval_X, eval_C]

theorem exists_shift2 {A : ℚ[X]} (h : A.natDegree ≤ 2) (k : ℚ) :
    ∃ c0 c1 c2 : ℚ, ∀ s : ℚ, A.eval (s + k) = c0 + c1 * s + c2 * s ^ 2 := by
  refine ⟨(A.comp (X + C k)).coeff 0, (A.comp (X + C k)).coeff 1, (A.comp (X + C k)).coeff 2,
    fun s => ?_⟩
  rw [eval_shift h k s]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  ring

theorem exists_shift4 {A : ℚ[X]} (h : A.natDegree ≤ 4) (k : ℚ) :
    ∃ c0 c1 c2 c3 c4 : ℚ, ∀ s : ℚ,
      A.eval (s + k) = c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4 := by
  refine ⟨(A.comp (X + C k)).coeff 0, (A.comp (X + C k)).coeff 1, (A.comp (X + C k)).coeff 2,
    (A.comp (X + C k)).coeff 3, (A.comp (X + C k)).coeff 4, fun s => ?_⟩
  rw [eval_shift h k s]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  ring

/-! ## Cubics -/

/-- The discriminant of `c₃ x³ + c₂ x² + c₁ x + c₀`. -/
def disc3 (c0 c1 c2 c3 : ℚ) : ℚ :=
  18 * c0 * c1 * c2 * c3 - 4 * c0 * c2 ^ 3 + c1 ^ 2 * c2 ^ 2 - 4 * c1 ^ 3 * c3 -
    27 * c0 ^ 2 * c3 ^ 2

/-- A rational cubic with zero discriminant has a rational repeated root. -/
theorem cubic_repeated_root {c0 c1 c2 c3 : ℚ} (h3 : c3 ≠ 0) (hd : disc3 c0 c1 c2 c3 = 0) :
    ∃ k : ℚ, c3 * k ^ 3 + c2 * k ^ 2 + c1 * k + c0 = 0 ∧ 3 * c3 * k ^ 2 + 2 * c2 * k + c1 = 0 := by
  unfold disc3 at hd
  have h3' : (3 : ℚ) * c3 ≠ 0 := mul_ne_zero (by norm_num) h3
  by_cases h0 : c2 ^ 2 - 3 * c1 * c3 = 0
  · obtain ⟨k, hk⟩ : ∃ k : ℚ, 3 * c3 * k = -c2 :=
      ⟨(3 * c3)⁻¹ * (-c2), by rw [← mul_assoc, mul_inv_cancel₀ h3', one_mul]⟩
    have hW : (27 * c0 * c3 ^ 2 - 9 * c1 * c2 * c3 + 2 * c2 ^ 3) ^ 2 = 0 := by
      linear_combination (-27 * c3 ^ 2) * hd + 4 * (c2 ^ 2 - 3 * c1 * c3) ^ 2 * h0
    have hW' : 27 * c0 * c3 ^ 2 - 9 * c1 * c2 * c3 + 2 * c2 ^ 3 = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp hW
    refine ⟨k, ?_, ?_⟩
    · have e : 27 * c3 ^ 2 * (c3 * k ^ 3 + c2 * k ^ 2 + c1 * k + c0) = 0 := by
        linear_combination hW' + ((3 * c3 * k) ^ 2 - 3 * c3 * k * c2 + c2 ^ 2 +
          3 * c2 * (3 * c3 * k - c2) + 9 * c1 * c3) * hk
      exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 h3))
    · have e : 3 * c3 * (3 * c3 * k ^ 2 + 2 * c2 * k + c1) = 0 := by
        linear_combination (3 * c3 * k + c2) * hk - h0
      exact (mul_eq_zero.mp e).resolve_left h3'
  · have h0' : (2 : ℚ) * (c2 ^ 2 - 3 * c1 * c3) ≠ 0 := mul_ne_zero (by norm_num) h0
    obtain ⟨k, hk⟩ : ∃ k : ℚ, 2 * (c2 ^ 2 - 3 * c1 * c3) * k = 9 * c3 * c0 - c2 * c1 :=
      ⟨(2 * (c2 ^ 2 - 3 * c1 * c3))⁻¹ * (9 * c3 * c0 - c2 * c1), by
        rw [← mul_assoc, mul_inv_cancel₀ h0', one_mul]⟩
    refine ⟨k, ?_, ?_⟩
    · have e : (2 * (c2 ^ 2 - 3 * c1 * c3)) ^ 3 * (c3 * k ^ 3 + c2 * k ^ 2 + c1 * k + c0) = 0 := by
        linear_combination (c3 * ((2 * (c2 ^ 2 - 3 * c1 * c3) * k) ^ 2 +
          2 * (c2 ^ 2 - 3 * c1 * c3) * k * (9 * c3 * c0 - c2 * c1) +
          (9 * c3 * c0 - c2 * c1) ^ 2) +
          2 * c2 * (c2 ^ 2 - 3 * c1 * c3) *
            (2 * (c2 ^ 2 - 3 * c1 * c3) * k + (9 * c3 * c0 - c2 * c1)) +
          4 * c1 * (c2 ^ 2 - 3 * c1 * c3) ^ 2) * hk +
          (-27 * c0 * c3 ^ 2 + 9 * c1 * c2 * c3 - 2 * c2 ^ 3) * hd
      exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 3 h0')
    · have e : (2 * (c2 ^ 2 - 3 * c1 * c3)) ^ 2 * (3 * c3 * k ^ 2 + 2 * c2 * k + c1) = 0 := by
        linear_combination (3 * c3 * (2 * (c2 ^ 2 - 3 * c1 * c3) * k + (9 * c3 * c0 - c2 * c1)) +
          4 * c2 * (c2 ^ 2 - 3 * c1 * c3)) * hk + (-9 * c3) * hd
      exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 h0')

/-- A rational cubic with nonzero discriminant is coprime to its derivative. -/
theorem cubic_isCoprime {c0 c1 c2 c3 : ℚ} (hd : disc3 c0 c1 c2 c3 ≠ 0) :
    IsCoprime (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 : ℚ[X])
      (C (3 * c3) * X ^ 2 + C (2 * c2) * X + C c1) := by
  have key : (C (6 * c3 * (3 * c1 * c3 - c2 ^ 2)) * X +
        C (-(27 * c0 * c3 ^ 2 - 15 * c1 * c2 * c3 + 4 * c2 ^ 3))) *
        (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0) +
      (C (-2 * c3 * (3 * c1 * c3 - c2 ^ 2)) * X ^ 2 +
        C (9 * c0 * c3 ^ 2 - 7 * c1 * c2 * c3 + 2 * c2 ^ 3) * X +
        C (3 * c0 * c2 * c3 - 4 * c1 ^ 2 * c3 + c1 * c2 ^ 2)) *
        (C (3 * c3) * X ^ 2 + C (2 * c2) * X + C c1) = (C (disc3 c0 c1 c2 c3) : ℚ[X]) := by
    apply Polynomial.funext
    intro x
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, disc3]
    ring
  refine ⟨C (disc3 c0 c1 c2 c3)⁻¹ * (C (6 * c3 * (3 * c1 * c3 - c2 ^ 2)) * X +
      C (-(27 * c0 * c3 ^ 2 - 15 * c1 * c2 * c3 + 4 * c2 ^ 3))),
    C (disc3 c0 c1 c2 c3)⁻¹ * (C (-2 * c3 * (3 * c1 * c3 - c2 ^ 2)) * X ^ 2 +
      C (9 * c0 * c3 ^ 2 - 7 * c1 * c2 * c3 + 2 * c2 ^ 3) * X +
      C (3 * c0 * c2 * c3 - 4 * c1 ^ 2 * c3 + c1 * c2 ^ 2)), ?_⟩
  rw [mul_assoc, mul_assoc (C _), ← mul_add, key, ← C_mul, inv_mul_cancel₀ hd, C_1]

/-! ## The coefficient equations at a point of the conic -/

/-- **The coefficient equations at `κ = k`** of the four product identities along the conic. The
polynomials `g₀, g₁, j₀, j₁` have degree at most `4` and `ℓ₀, ℓ₁` degree at most `2`; their
coefficients at `k` are `Aᵢ, Bᵢ, Iᵢ, Jᵢ` and `Lᵢ, Mᵢ`. -/
theorem conic_coeffs {g0 g1 l0 l1 j0 j1 Q F P R : ℚ[X]} {c k q0 q1 q2 q3 : ℚ}
    {F0 F1 F2 F3 F4 F5 F6 F7 F8 P0 P1 P2 P3 P4 P5 P6 P7 P8 R0 R1 R2 R3 R4 R5 R6 R7 R8 : ℚ}
    (hg0 : g0.natDegree ≤ 4) (hg1 : g1.natDegree ≤ 4) (hl0 : l0.natDegree ≤ 2)
    (hl1 : l1.natDegree ≤ 2) (hj0 : j0.natDegree ≤ 4) (hj1 : j1.natDegree ≤ 4)
    (h1 : g0 * l0 = C c * Q ^ 2) (h2 : g1 * l0 + g0 * l1 = F) (h3 : g0 * j0 = P)
    (h4 : g1 * j0 + g0 * j1 = R)
    (hQ : ∀ s : ℚ, Q.eval (s + k) = q0 + q1 * s + q2 * s ^ 2 + q3 * s ^ 3)
    (hF : ∀ s : ℚ, F.eval (s + k) = F0 + F1 * s + F2 * s ^ 2 + F3 * s ^ 3 + F4 * s ^ 4 +
      F5 * s ^ 5 + F6 * s ^ 6 + F7 * s ^ 7 + F8 * s ^ 8)
    (hP : ∀ s : ℚ, P.eval (s + k) = P0 + P1 * s + P2 * s ^ 2 + P3 * s ^ 3 + P4 * s ^ 4 +
      P5 * s ^ 5 + P6 * s ^ 6 + P7 * s ^ 7 + P8 * s ^ 8)
    (hR : ∀ s : ℚ, R.eval (s + k) = R0 + R1 * s + R2 * s ^ 2 + R3 * s ^ 3 + R4 * s ^ 4 +
      R5 * s ^ 5 + R6 * s ^ 6 + R7 * s ^ 7 + R8 * s ^ 8) :
    ∃ A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 L0 L1 L2 M0 M1 M2 I0 I1 I2 I3 I4 J0 J1 J2 J3 J4 : ℚ,
      A0 * L0 = c * q0 ^ 2 ∧
      A0 * L1 + A1 * L0 = 2 * c * q0 * q1 ∧
      A0 * L2 + A1 * L1 + A2 * L0 = c * (q1 ^ 2 + 2 * q0 * q2) ∧
      A1 * L2 + A2 * L1 + A3 * L0 = 2 * c * (q0 * q3 + q1 * q2) ∧
      A2 * L2 + A3 * L1 + A4 * L0 = c * (q2 ^ 2 + 2 * q1 * q3) ∧
      A3 * L2 + A4 * L1 = 2 * c * q2 * q3 ∧
      A4 * L2 = c * q3 ^ 2 ∧
      B0 * L0 + A0 * M0 = F0 ∧
      B0 * L1 + B1 * L0 + A0 * M1 + A1 * M0 = F1 ∧
      B0 * L2 + B1 * L1 + B2 * L0 + A0 * M2 + A1 * M1 + A2 * M0 = F2 ∧
      A0 * I0 = P0 ∧
      A0 * I1 + A1 * I0 = P1 ∧
      A0 * I2 + A1 * I1 + A2 * I0 = P2 ∧
      A0 * I3 + A1 * I2 + A2 * I1 + A3 * I0 = P3 ∧
      A0 * I4 + A1 * I3 + A2 * I2 + A3 * I1 + A4 * I0 = P4 ∧
      B0 * I0 + A0 * J0 = R0 := by
  obtain ⟨A0, A1, A2, A3, A4, hA⟩ := exists_shift4 hg0 k
  obtain ⟨B0, B1, B2, B3, B4, hB⟩ := exists_shift4 hg1 k
  obtain ⟨L0, L1, L2, hL⟩ := exists_shift2 hl0 k
  obtain ⟨M0, M1, M2, hM⟩ := exists_shift2 hl1 k
  obtain ⟨I0, I1, I2, I3, I4, hI⟩ := exists_shift4 hj0 k
  obtain ⟨J0, J1, J2, J3, J4, hJ⟩ := exists_shift4 hj1 k
  have e1 : ∀ s : ℚ, g0.eval (s + k) * l0.eval (s + k) = c * Q.eval (s + k) ^ 2 := by
    intro s
    rw [← eval_mul, h1, eval_mul, eval_pow, eval_C]
  have e2 : ∀ s : ℚ, g1.eval (s + k) * l0.eval (s + k) + g0.eval (s + k) * l1.eval (s + k) =
      F.eval (s + k) := by
    intro s
    rw [← eval_mul, ← eval_mul, ← eval_add, h2]
  have e3 : ∀ s : ℚ, g0.eval (s + k) * j0.eval (s + k) = P.eval (s + k) := by
    intro s
    rw [← eval_mul, h3]
  have e4 : ∀ s : ℚ, g1.eval (s + k) * j0.eval (s + k) + g0.eval (s + k) * j1.eval (s + k) =
      R.eval (s + k) := by
    intro s
    rw [← eval_mul, ← eval_mul, ← eval_add, h4]
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, -, -⟩ := vanish8
    (c0 := A0 * L0 - (c * q0 ^ 2))
    (c1 := A0 * L1 + A1 * L0 - (2 * c * q0 * q1))
    (c2 := A0 * L2 + A1 * L1 + A2 * L0 - (c * (q1 ^ 2 + 2 * q0 * q2)))
    (c3 := A1 * L2 + A2 * L1 + A3 * L0 - (2 * c * (q0 * q3 + q1 * q2)))
    (c4 := A2 * L2 + A3 * L1 + A4 * L0 - (c * (q2 ^ 2 + 2 * q1 * q3)))
    (c5 := A3 * L2 + A4 * L1 - (2 * c * q2 * q3))
    (c6 := A4 * L2 - (c * q3 ^ 2))
    (c7 := 0)
    (c8 := 0)
    (fun s => by
      linear_combination e1 s - l0.eval (s + k) * hA s -
        (A0 + A1 * s + A2 * s ^ 2 + A3 * s ^ 3 + A4 * s ^ 4) * hL s +
        c * (Q.eval (s + k) + (q0 + q1 * s + q2 * s ^ 2 + q3 * s ^ 3)) * hQ s)
  obtain ⟨b0, b1, b2, -, -, -, -, -, -⟩ := vanish8
    (c0 := B0 * L0 + A0 * M0 - F0)
    (c1 := B0 * L1 + B1 * L0 + A0 * M1 + A1 * M0 - F1)
    (c2 := B0 * L2 + B1 * L1 + B2 * L0 + A0 * M2 + A1 * M1 + A2 * M0 - F2)
    (c3 := B1 * L2 + B2 * L1 + B3 * L0 + A1 * M2 + A2 * M1 + A3 * M0 - F3)
    (c4 := B2 * L2 + B3 * L1 + B4 * L0 + A2 * M2 + A3 * M1 + A4 * M0 - F4)
    (c5 := B3 * L2 + B4 * L1 + A3 * M2 + A4 * M1 - F5)
    (c6 := B4 * L2 + A4 * M2 - F6)
    (c7 := -F7)
    (c8 := -F8)
    (fun s => by
      linear_combination e2 s - l0.eval (s + k) * hB s -
        (B0 + B1 * s + B2 * s ^ 2 + B3 * s ^ 3 + B4 * s ^ 4) * hL s - l1.eval (s + k) * hA s -
        (A0 + A1 * s + A2 * s ^ 2 + A3 * s ^ 3 + A4 * s ^ 4) * hM s + hF s)
  obtain ⟨p0, p1, p2, p3, p4, -, -, -, -⟩ := vanish8
    (c0 := A0 * I0 - P0)
    (c1 := A0 * I1 + A1 * I0 - P1)
    (c2 := A0 * I2 + A1 * I1 + A2 * I0 - P2)
    (c3 := A0 * I3 + A1 * I2 + A2 * I1 + A3 * I0 - P3)
    (c4 := A0 * I4 + A1 * I3 + A2 * I2 + A3 * I1 + A4 * I0 - P4)
    (c5 := A1 * I4 + A2 * I3 + A3 * I2 + A4 * I1 - P5)
    (c6 := A2 * I4 + A3 * I3 + A4 * I2 - P6)
    (c7 := A3 * I4 + A4 * I3 - P7)
    (c8 := A4 * I4 - P8)
    (fun s => by
      linear_combination e3 s - j0.eval (s + k) * hA s -
        (A0 + A1 * s + A2 * s ^ 2 + A3 * s ^ 3 + A4 * s ^ 4) * hI s + hP s)
  obtain ⟨r0, -, -, -, -, -, -, -, -⟩ := vanish8
    (c0 := B0 * I0 + A0 * J0 - R0)
    (c1 := B0 * I1 + B1 * I0 + A0 * J1 + A1 * J0 - R1)
    (c2 := B0 * I2 + B1 * I1 + B2 * I0 + A0 * J2 + A1 * J1 + A2 * J0 - R2)
    (c3 := B0 * I3 + B1 * I2 + B2 * I1 + B3 * I0 + A0 * J3 + A1 * J2 + A2 * J1 + A3 * J0 - R3)
    (c4 := B0 * I4 + B1 * I3 + B2 * I2 + B3 * I1 + B4 * I0 + A0 * J4 + A1 * J3 + A2 * J2 + A3 * J1
      + A4 * J0 - R4)
    (c5 := B1 * I4 + B2 * I3 + B3 * I2 + B4 * I1 + A1 * J4 + A2 * J3 + A3 * J2 + A4 * J1 - R5)
    (c6 := B2 * I4 + B3 * I3 + B4 * I2 + A2 * J4 + A3 * J3 + A4 * J2 - R6)
    (c7 := B3 * I4 + B4 * I3 + A3 * J4 + A4 * J3 - R7)
    (c8 := B4 * I4 + A4 * J4 - R8)
    (fun s => by
      linear_combination e4 s - j0.eval (s + k) * hB s -
        (B0 + B1 * s + B2 * s ^ 2 + B3 * s ^ 3 + B4 * s ^ 4) * hI s - j1.eval (s + k) * hA s -
        (A0 + A1 * s + A2 * s ^ 2 + A3 * s ^ 3 + A4 * s ^ 4) * hJ s + hR s)
  refine ⟨A0, A1, A2, A3, A4, B0, B1, B2, B3, B4, L0, L1, L2, M0, M1, M2, I0, I1, I2, I3, I4,
    J0, J1, J2, J3, J4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination a0
  · linear_combination a1
  · linear_combination a2
  · linear_combination a3
  · linear_combination a4
  · linear_combination a5
  · linear_combination a6
  · linear_combination b0
  · linear_combination b1
  · linear_combination b2
  · linear_combination p0
  · linear_combination p1
  · linear_combination p2
  · linear_combination p3
  · linear_combination p4
  · linear_combination r0

/-! ## Repeated roots -/

/-- **A double root that is not a grid point is impossible.** -/
theorem double_root_arith {A0 A1 A2 A3 A4 B0 B1 L0 L1 L2 M0 M1 I0 I1 I2 c q2 F1 P2 : ℚ}
    (e0 : A0 * L0 = 0) (e1 : A0 * L1 + A1 * L0 = 0) (e2 : A0 * L2 + A1 * L1 + A2 * L0 = 0)
    (e3 : A1 * L2 + A2 * L1 + A3 * L0 = 0) (e4 : A2 * L2 + A3 * L1 + A4 * L0 = c * q2 ^ 2)
    (f1 : B0 * L1 + B1 * L0 + A0 * M1 + A1 * M0 = F1)
    (p2 : A0 * I2 + A1 * I1 + A2 * I0 = P2)
    (hc : c ≠ 0) (hq : q2 ≠ 0) (hP : P2 ≠ 0) (hF : F1 ≠ 0) : False := by
  have hcq : c * q2 ^ 2 ≠ 0 := mul_ne_zero hc (pow_ne_zero 2 hq)
  have key : A0 = 0 ∧ A1 = 0 ∧ (A2 = 0 ∨ (L0 = 0 ∧ L1 = 0)) := by
    by_cases hL0 : L0 = 0
    · by_cases hL1 : L1 = 0
      · have hL2 : L2 ≠ 0 := by
          intro h
          apply hcq
          linear_combination (-1 : ℚ) * e4 + A2 * h + A3 * hL1 + A4 * hL0
        have hA0 : A0 = 0 := by
          have h : A0 * L2 = 0 := by linear_combination e2 - A1 * hL1 - A2 * hL0
          exact (mul_eq_zero.mp h).resolve_right hL2
        have hA1 : A1 = 0 := by
          have h : A1 * L2 = 0 := by linear_combination e3 - A2 * hL1 - A3 * hL0
          exact (mul_eq_zero.mp h).resolve_right hL2
        exact ⟨hA0, hA1, Or.inr ⟨hL0, hL1⟩⟩
      · have hA0 : A0 = 0 := by
          have h : A0 * L1 = 0 := by linear_combination e1 - A1 * hL0
          exact (mul_eq_zero.mp h).resolve_right hL1
        have hA1 : A1 = 0 := by
          have h : A1 * L1 = 0 := by linear_combination e2 - L2 * hA0 - A2 * hL0
          exact (mul_eq_zero.mp h).resolve_right hL1
        have hA2 : A2 = 0 := by
          have h : A2 * L1 = 0 := by linear_combination e3 - L2 * hA1 - A3 * hL0
          exact (mul_eq_zero.mp h).resolve_right hL1
        exact ⟨hA0, hA1, Or.inl hA2⟩
    · have hA0 : A0 = 0 := (mul_eq_zero.mp e0).resolve_right hL0
      have hA1 : A1 = 0 := by
        have h : A1 * L0 = 0 := by linear_combination e1 - L1 * hA0
        exact (mul_eq_zero.mp h).resolve_right hL0
      have hA2 : A2 = 0 := by
        have h : A2 * L0 = 0 := by linear_combination e2 - L2 * hA0 - L1 * hA1
        exact (mul_eq_zero.mp h).resolve_right hL0
      exact ⟨hA0, hA1, Or.inl hA2⟩
  obtain ⟨hA0, hA1, h2⟩ := key
  have hA2 : A2 ≠ 0 := by
    intro h
    apply hP
    linear_combination (-1 : ℚ) * p2 + I2 * hA0 + I1 * hA1 + I0 * h
  rcases h2 with h2 | ⟨hL0, hL1⟩
  · exact hA2 h2
  · apply hF
    linear_combination (-1 : ℚ) * f1 + B0 * hL1 + B1 * hL0 + M1 * hA0 + M0 * hA1

/-- **A triple root that is not a grid point is impossible.** -/
theorem triple_root_arith {A0 A1 A2 A3 A4 B0 B1 B2 L0 L1 L2 M0 M1 M2 I0 I1 I2 I3 I4 J0 c q3
    F2 P4 R0 : ℚ}
    (e0 : A0 * L0 = 0) (e1 : A0 * L1 + A1 * L0 = 0) (e2 : A0 * L2 + A1 * L1 + A2 * L0 = 0)
    (e3 : A1 * L2 + A2 * L1 + A3 * L0 = 0) (e4 : A2 * L2 + A3 * L1 + A4 * L0 = 0)
    (e5 : A3 * L2 + A4 * L1 = 0) (e6 : A4 * L2 = c * q3 ^ 2)
    (f2 : B0 * L2 + B1 * L1 + B2 * L0 + A0 * M2 + A1 * M1 + A2 * M0 = F2)
    (p4 : A0 * I4 + A1 * I3 + A2 * I2 + A3 * I1 + A4 * I0 = P4)
    (r0 : B0 * I0 + A0 * J0 = R0)
    (hc : c ≠ 0) (hq : q3 ≠ 0) (hne : F2 * P4 ≠ c * q3 ^ 2 * R0) : False := by
  have hcq : c * q3 ^ 2 ≠ 0 := mul_ne_zero hc (pow_ne_zero 2 hq)
  have hA4 : A4 ≠ 0 := by
    intro h
    apply hcq
    linear_combination (-1 : ℚ) * e6 + L2 * h
  have hL2 : L2 ≠ 0 := by
    intro h
    apply hcq
    linear_combination (-1 : ℚ) * e6 + A4 * h
  have hL0 : L0 = 0 := by
    by_contra hL0
    have hA0 : A0 = 0 := (mul_eq_zero.mp e0).resolve_right hL0
    have hA1 : A1 = 0 := by
      have h : A1 * L0 = 0 := by linear_combination e1 - L1 * hA0
      exact (mul_eq_zero.mp h).resolve_right hL0
    have hA2 : A2 = 0 := by
      have h : A2 * L0 = 0 := by linear_combination e2 - L2 * hA0 - L1 * hA1
      exact (mul_eq_zero.mp h).resolve_right hL0
    have hA3 : A3 = 0 := by
      have h : A3 * L0 = 0 := by linear_combination e3 - L2 * hA1 - L1 * hA2
      exact (mul_eq_zero.mp h).resolve_right hL0
    have h4 : A4 * L0 = 0 := by linear_combination e4 - L2 * hA2 - L1 * hA3
    exact hA4 ((mul_eq_zero.mp h4).resolve_right hL0)
  have hL1 : L1 = 0 := by
    by_contra hL1
    have hA0 : A0 = 0 := by
      have h : A0 * L1 = 0 := by linear_combination e1 - A1 * hL0
      exact (mul_eq_zero.mp h).resolve_right hL1
    have hA1 : A1 = 0 := by
      have h : A1 * L1 = 0 := by linear_combination e2 - L2 * hA0 - A2 * hL0
      exact (mul_eq_zero.mp h).resolve_right hL1
    have hA2 : A2 = 0 := by
      have h : A2 * L1 = 0 := by linear_combination e3 - L2 * hA1 - A3 * hL0
      exact (mul_eq_zero.mp h).resolve_right hL1
    have hA3 : A3 = 0 := by
      have h : A3 * L1 = 0 := by linear_combination e4 - L2 * hA2 - A4 * hL0
      exact (mul_eq_zero.mp h).resolve_right hL1
    have h4 : A4 * L1 = 0 := by linear_combination e5 - L2 * hA3
    exact hA4 ((mul_eq_zero.mp h4).resolve_right hL1)
  have hA0 : A0 = 0 := by
    have h : A0 * L2 = 0 := by linear_combination e2 - A1 * hL1 - A2 * hL0
    exact (mul_eq_zero.mp h).resolve_right hL2
  have hA1 : A1 = 0 := by
    have h : A1 * L2 = 0 := by linear_combination e3 - A2 * hL1 - A3 * hL0
    exact (mul_eq_zero.mp h).resolve_right hL2
  have hA2 : A2 = 0 := by
    have h : A2 * L2 = 0 := by linear_combination e4 - A3 * hL1 - A4 * hL0
    exact (mul_eq_zero.mp h).resolve_right hL2
  have hA3 : A3 = 0 := by
    have h : A3 * L2 = 0 := by linear_combination e5 - A4 * hL1
    exact (mul_eq_zero.mp h).resolve_right hL2
  have hF : F2 = B0 * L2 := by
    linear_combination (-1 : ℚ) * f2 + B1 * hL1 + B2 * hL0 + M2 * hA0 + M1 * hA1 + M0 * hA2
  have hP : P4 = A4 * I0 := by
    linear_combination (-1 : ℚ) * p4 + I4 * hA0 + I3 * hA1 + I2 * hA2 + I1 * hA3
  have hR : R0 = B0 * I0 := by
    linear_combination (-1 : ℚ) * r0 + J0 * hA0
  apply hne
  rw [hF, hP, hR]
  linear_combination B0 * I0 * e6

end NahmDR.D24
