import NahmDR.D24Roots

/-!
# Components of degree `(2, 1)`, `(1, 2)`, `(w, 0)`: polynomial lemmas over `ℚ[κ]`

"Classification of symmetric rank-two modular Nahm sums" (arXiv:2611.12868, second version),
Section 4, the common components of low degree. Notation: `Q = cub c0 c1 c2 c3`, `Q' = cub1`,
`Q'' = cub2`, `β = b`; `g₀, g₁`, `ℓ₀, ℓ₁`, `m₀` are the conic coefficients `con0`, `con1` of the
factors in `f_r = G L` and `σ₂ = G M`.

* `prim_layout1`, `prim_layout2`: primitivity of `(g₀, g₁)` for a component of degree `1` in `μ`
  with coprime coefficients, and of degree `2` in `μ` and `1` in `κ` with coprime coefficients;
* `thin_master`: the three product identities, the degree bounds and primitivity force a repeated
  rational root `k` of the cubic with `p(k) = 0`;
* `axis_master`: an irreducible `g` of degree at most `2` that divides the conic coefficients of
  `f_r`, `σ₂`, `σ₃` and does not divide `κ` or `p` forces the cubic to vanish identically.

The proofs were written and compiled by ChatGPT (Lean 4.24.0, Mathlib `f897ebcf`) from the
statements; the definitions `con0`, `con1`, `cub`, `cub1`, `cub2` are those of the project.
-/

noncomputable section

namespace NahmDR.D24

open Polynomial

lemma prim_square_dvd_derivative {q f : ℚ[X]} (h : q ^ 2 ∣ f) :
    q ∣ derivative f := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨2 * derivative q * u + q * derivative u, ?_⟩
  simp only [pow_two, derivative_mul]
  ring

lemma prim_con0_two (P : ℚ[X][X]) :
    con0 2 P = P.coeff 2 + P.coeff 1 * X + P.coeff 0 * X ^ 2 := by
  simp [con0, Finset.sum_range_succ]

lemma prim_con1_two (P : ℚ[X][X]) :
    con1 2 P = P.coeff 1 * X + 2 * P.coeff 2 := by
  simp [con1, prim_con0_two, coeff_derivative]
  ring

lemma prim_quad_degree (a0 a1 a2 : ℚ) :
    (C a0 + C a1 * X + C a2 * X ^ 2 : ℚ[X]).natDegree ≤ 2 := by
  compute_degree

lemma prim_quad_reflect (a0 a1 a2 : ℚ) :
    reflect 2 (C a0 + C a1 * X + C a2 * X ^ 2 : ℚ[X]) =
      C a0 * X ^ 2 + C a1 * X + C a2 := by
  have hx : reflect 2 (X : ℚ[X]) = X := by
    simpa [revAt_le] using (reflect_monomial 2 1 (R := ℚ))
  simp [reflect_add, reflect_C_mul, hx, reflect_monomial, revAt_le]

lemma prim_reflect_coprime {A B q : ℚ[X]} (h : IsCoprime A B)
    (hA : A.natDegree ≤ 2) (hB : B.natDegree ≤ 2)
    (hq : Irreducible q) (hqx : ¬ Associated q X)
    (ha : q ∣ reflect 2 A) (hb : q ∣ reflect 2 B) : False := by
  obtain ⟨U, V, huv⟩ := h
  let n := max U.natDegree V.natDegree
  have hu : U.natDegree ≤ n := le_max_left _ _
  have hv : V.natDegree ≤ n := le_max_right _ _
  have he := congrArg (reflect (n + 2)) huv
  rw [reflect_add, reflect_mul U A hu hA, reflect_mul V B hv hB,
    reflect_one] at he
  have hh : q ∣ (X : ℚ[X]) ^ (n + 2) := by
    rw [← he]
    exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)
  exact hqx (hq.associated_of_dvd irreducible_X (hq.prime.dvd_of_dvd_pow hh))

/-- Primitivity, layout h = 1 (bidegree (2,1)): G = G0 + G1 mu with coprime coefficients,
g0 = kappa G0 + G1, g1 = G1 (your (22), (23), (27)). -/
theorem prim_layout1 {G0 G1 : ℚ[X]} (h : IsCoprime G0 G1) :
    (∀ q : ℚ[X], Irreducible q → ¬ Associated q X → q ^ 2 ∣ X * G0 + G1 → ¬ q ∣ G1) ∧
      (X ^ 2 ∣ X * G0 + G1 → ¬ X ^ 2 ∣ G1) := by
  constructor
  · intro q hq hqx hsum hq1
    have hqsum : q ∣ X * G0 + G1 :=
      dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hsum
    have hmul : q ∣ X * G0 := by
      simpa only [add_sub_cancel_right] using dvd_sub hqsum hq1
    rcases hq.prime.dvd_or_dvd hmul with hx | h0
    · exact hqx (hq.associated_of_dvd irreducible_X hx)
    · exact hq.not_isUnit (h.isUnit_of_dvd' h0 hq1)
  · intro hsum h1
    have hmul : X ^ 2 ∣ X * G0 := by
      simpa only [add_sub_cancel_right] using dvd_sub hsum h1
    have h0 : X ∣ G0 := by
      rw [pow_two] at hmul
      exact (mul_dvd_mul_iff_left (X_ne_zero : (X : ℚ[X]) ≠ 0)).mp hmul
    have h1' : X ∣ G1 := dvd_trans (dvd_pow_self X (by decide : 2 ≠ 0)) h1
    exact not_isUnit_X (h.isUnit_of_dvd' h0 h1')

lemma prim_layout2_coefficients {a0 a1 a2 b0 b1 b2 : ℚ}
    (h2 : (C a2 * X + C b2 : ℚ[X]) ≠ 0)
    (hcop : IsCoprime
      (C a0 + C a1 * X + C a2 * X ^ 2 : ℚ[X])
      (C b0 + C b1 * X + C b2 * X ^ 2)) :
    (∀ q : ℚ[X], Irreducible q → ¬ Associated q X →
      q ^ 2 ∣ (C a2 * X + C b2) + (C a1 * X + C b1) * X +
        (C a0 * X + C b0) * X ^ 2 →
      ¬ q ∣ (C a1 * X + C b1) * X + 2 * (C a2 * X + C b2)) ∧
      (X ^ 2 ∣ (C a2 * X + C b2) + (C a1 * X + C b1) * X +
        (C a0 * X + C b0) * X ^ 2 →
      ¬ X ^ 2 ∣ (C a1 * X + C b1) * X + 2 * (C a2 * X + C b2)) := by
  let f : ℚ[X] := (C a2 * X + C b2) + (C a1 * X + C b1) * X +
    (C a0 * X + C b0) * X ^ 2
  let f1 : ℚ[X] := (C a1 * X + C b1) * X + 2 * (C a2 * X + C b2)
  let A : ℚ[X] := C a0 * X ^ 2 + C a1 * X + C a2
  let B : ℚ[X] := C b0 * X ^ 2 + C b1 * X + C b2
  change (∀ q : ℚ[X], Irreducible q → ¬ Associated q X →
    q ^ 2 ∣ f → ¬ q ∣ f1) ∧ (X ^ 2 ∣ f → ¬ X ^ 2 ∣ f1)
  have hid : X * derivative f - 2 * f + f1 = X * A := by
    dsimp [f, f1, A]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X,
      derivative_pow, zero_mul, add_zero, zero_add, mul_one]
    have hC2 : (C (2 : ℚ) : ℚ[X]) = 2 := by
      calc
        C (2 : ℚ) = C (1 + 1) := by norm_num
        _ = C 1 + C 1 := C_add
        _ = 2 := by simp only [C_1]; ring
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [hC2]
    ring
  have hab : f = X * A + B := by dsimp [f, A, B]; ring
  constructor
  · intro q hq hqx hqf hqf1
    have hqf0 : q ∣ f := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hqf
    have hqd : q ∣ derivative f := prim_square_dvd_derivative hqf
    have hqaX : q ∣ X * A := by
      rw [← hid]
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hqd _)
        (dvd_mul_of_dvd_right hqf0 _)) hqf1
    have hqa : q ∣ A := by
      rcases hq.prime.dvd_or_dvd hqaX with hx | ha
      · exact False.elim (hqx (hq.associated_of_dvd irreducible_X hx))
      · exact ha
    have hqb : q ∣ B := by
      have hh := dvd_sub hqf0 hqaX
      rw [hab, add_sub_cancel_left] at hh
      exact hh
    apply prim_reflect_coprime hcop (prim_quad_degree _ _ _)
      (prim_quad_degree _ _ _) hq hqx
    · simpa only [prim_quad_reflect] using hqa
    · simpa only [prim_quad_reflect] using hqb
  · intro hf hf1
    have hzero := (X_pow_dvd_iff.mp hf) 0 (by decide)
    have hone := (X_pow_dvd_iff.mp hf) 1 (by decide)
    have hone1 := (X_pow_dvd_iff.mp hf1) 1 (by decide)
    have hb : b2 = 0 := by simpa [f, coeff_mul_X_pow'] using hzero
    have hab1 : a2 + b1 = 0 := by simpa [f, coeff_mul_X_pow'] using hone
    have hab2 : b1 + 2 * a2 = 0 := by simpa [f1] using hone1
    have ha : a2 = 0 := by linarith
    apply h2
    simp only [ha, hb, map_zero, zero_mul, add_zero]

/-- Primitivity, layout h = 2 (bidegree (1,2)): P = G0 + G1 mu + G2 mu^2 with G_j = alpha_j kappa
+ beta_j, G2 ≠ 0, and A = sum alpha_j mu^j coprime to B = sum beta_j mu^j (your (24)-(27)). -/
theorem prim_layout2 {P : ℚ[X][X]} (hP : P.natDegree ≤ 2) (hc : ∀ j, (P.coeff j).natDegree ≤ 1)
    (h2 : P.coeff 2 ≠ 0)
    (hcop : IsCoprime
      (C ((P.coeff 0).coeff 1) + C ((P.coeff 1).coeff 1) * X +
        C ((P.coeff 2).coeff 1) * X ^ 2 : ℚ[X])
      (C ((P.coeff 0).coeff 0) + C ((P.coeff 1).coeff 0) * X + C ((P.coeff 2).coeff 0) * X ^ 2)) :
    (∀ q : ℚ[X], Irreducible q → ¬ Associated q X → q ^ 2 ∣ con0 2 P → ¬ q ∣ con1 2 P) ∧
      (X ^ 2 ∣ con0 2 P → ¬ X ^ 2 ∣ con1 2 P) := by
  have _hP := hP
  have hj (j : ℕ) := eq_X_add_C_of_natDegree_le_one (hc j)
  have h2' : C ((P.coeff 2).coeff 1) * X + C ((P.coeff 2).coeff 0) ≠ 0 := by
    rwa [← hj 2]
  rw [prim_con0_two, prim_con1_two, hj 0, hj 1, hj 2]
  exact prim_layout2_coefficients h2' hcop

def thin_disc3 (c0 c1 c2 c3 : ℚ) : ℚ :=
  18 * c0 * c1 * c2 * c3 - 4 * c0 * c2 ^ 3 + c1 ^ 2 * c2 ^ 2 - 4 * c1 ^ 3 * c3 -
    27 * c0 ^ 2 * c3 ^ 2

/-- A rational cubic with zero discriminant has a rational repeated root. -/
theorem thin_cubic_repeated_root {c0 c1 c2 c3 : ℚ} (h3 : c3 ≠ 0) (hd : thin_disc3 c0 c1 c2 c3 = 0) :
    ∃ k : ℚ, c3 * k ^ 3 + c2 * k ^ 2 + c1 * k + c0 = 0 ∧ 3 * c3 * k ^ 2 + 2 * c2 * k + c1 = 0 := by
  unfold thin_disc3 at hd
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
theorem thin_cubic_isCoprime {c0 c1 c2 c3 : ℚ} (hd : thin_disc3 c0 c1 c2 c3 ≠ 0) :
    IsCoprime (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 : ℚ[X])
      (C (3 * c3) * X ^ 2 + C (2 * c2) * X + C c1) := by
  have key : (C (6 * c3 * (3 * c1 * c3 - c2 ^ 2)) * X +
        C (-(27 * c0 * c3 ^ 2 - 15 * c1 * c2 * c3 + 4 * c2 ^ 3))) *
        (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0) +
      (C (-2 * c3 * (3 * c1 * c3 - c2 ^ 2)) * X ^ 2 +
        C (9 * c0 * c3 ^ 2 - 7 * c1 * c2 * c3 + 2 * c2 ^ 3) * X +
        C (3 * c0 * c2 * c3 - 4 * c1 ^ 2 * c3 + c1 * c2 ^ 2)) *
        (C (3 * c3) * X ^ 2 + C (2 * c2) * X + C c1) = (C (thin_disc3 c0 c1 c2 c3) : ℚ[X]) := by
    apply Polynomial.funext
    intro x
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, thin_disc3]
    ring
  refine ⟨C (thin_disc3 c0 c1 c2 c3)⁻¹ * (C (6 * c3 * (3 * c1 * c3 - c2 ^ 2)) * X +
      C (-(27 * c0 * c3 ^ 2 - 15 * c1 * c2 * c3 + 4 * c2 ^ 3))),
    C (thin_disc3 c0 c1 c2 c3)⁻¹ * (C (-2 * c3 * (3 * c1 * c3 - c2 ^ 2)) * X ^ 2 +
      C (9 * c0 * c3 ^ 2 - 7 * c1 * c2 * c3 + 2 * c2 ^ 3) * X +
      C (3 * c0 * c2 * c3 - 4 * c1 ^ 2 * c3 + c1 * c2 ^ 2)), ?_⟩
  rw [mul_assoc, mul_assoc (C _), ← mul_add, key, ← C_mul, inv_mul_cancel₀ hd, C_1]


lemma thin_cub_derivative (c0 c1 c2 c3 : ℚ) :
    (cub c0 c1 c2 c3).derivative = cub1 c1 c2 c3 := by
  simp only [cub, cub1, derivative_add, derivative_C_mul_X_pow, derivative_C_mul_X,
    derivative_C, Nat.cast_ofNat, Nat.reduceSub, pow_one, add_zero,
    mul_comm c3 3, mul_comm c2 2]

lemma thin_cubic_squarefree_or_root {c0 c1 c2 c3 : ℚ} (hc3 : c3 ≠ 0) :
    Squarefree (cub c0 c1 c2 c3) ∨
      ∃ k : ℚ, c3 * k ^ 3 + c2 * k ^ 2 + c1 * k + c0 = 0 ∧
        3 * c3 * k ^ 2 + 2 * c2 * k + c1 = 0 := by
  by_cases hd : thin_disc3 c0 c1 c2 c3 = 0
  · exact Or.inr (thin_cubic_repeated_root hc3 hd)
  · apply Or.inl
    apply Polynomial.Separable.squarefree
    change IsCoprime (cub c0 c1 c2 c3) (cub c0 c1 c2 c3).derivative
    rw [thin_cub_derivative]
    exact thin_cubic_isCoprime hd

lemma thin_cubic_factor_of_root {c0 c1 c2 c3 k : ℚ}
    (h0 : c3 * k ^ 3 + c2 * k ^ 2 + c1 * k + c0 = 0)
    (h1 : 3 * c3 * k ^ 2 + 2 * c2 * k + c1 = 0) :
    cub c0 c1 c2 c3 = (X - C k) ^ 2 * (C c3 * X + C (c2 + 2 * c3 * k)) := by
  apply Polynomial.funext
  intro x
  simp only [cub, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  linear_combination h0 + (x - k) * h1

lemma thin_cubic_trichotomy {c0 c1 c2 c3 : ℚ} (hc3 : c3 ≠ 0) :
    Squarefree (cub c0 c1 c2 c3) ∨
      ∃ k l : ℚ, cub c0 c1 c2 c3 = C c3 * (X - C k) ^ 2 * (X - C l) := by
  rcases thin_cubic_squarefree_or_root hc3 with hs | ⟨k, h0, h1⟩
  · exact Or.inl hs
  · refine Or.inr ⟨k, -(c2 + 2 * c3 * k) / c3, ?_⟩
    rw [thin_cubic_factor_of_root h0 h1]
    apply Polynomial.funext
    intro x
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    field_simp
    ring

lemma thin_factor_dvd_Q {g0 l0 Q q : ℚ[X]} {β : ℚ}
    (h1 : g0 * l0 = C (-5 / 24 * β ^ 3) * Q ^ 2)
    (hβ : β ≠ 0) (hq : Irreducible q) (hqg : q ∣ g0) : q ∣ Q := by
  have ha : (-5 / 24 * β ^ 3 : ℚ) ≠ 0 :=
    mul_ne_zero (by norm_num : (-5 / 24 : ℚ) ≠ 0) (pow_ne_zero 3 hβ)
  have hu : IsUnit (C (-5 / 24 * β ^ 3) : ℚ[X]) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)
  have hd : q ∣ C (-5 / 24 * β ^ 3) * Q ^ 2 :=
    h1 ▸ dvd_mul_of_dvd_left hqg l0
  exact hq.prime.dvd_of_dvd_pow (hu.dvd_mul_left.mp hd)

lemma thin_simple_factor {Q Q' g0 g1 l0 l1 m0 p e J0 U : ℚ[X]} {β : ℚ}
    (hder : Q.derivative = Q')
    (h1 : g0 * l0 = C (-5 / 24 * β ^ 3) * Q ^ 2)
    (h2 : g1 * l0 + g0 * l1 =
      C (β ^ 3 / 8) * X * p * Q' - C (β ^ 3 / 24) * Q * J0)
    (h3 : g0 * m0 = C (-5 / 21) * (C (7 * β / 10) * (p * Q' - e * Q)) ^ 2 + Q * U)
    (hβ : β ≠ 0) (hp0 : p.eval 0 = Q.eval 0) (hJ0 : J0.eval 0 = 15 * Q.eval 0)
    (prim : ∀ q : ℚ[X], Irreducible q → ¬ Associated q X → q ^ 2 ∣ g0 → ¬ q ∣ g1)
    (prim0 : X ^ 2 ∣ g0 → ¬ X ^ 2 ∣ g1)
    {q : ℚ[X]} (hq : Irreducible q) (hqg : q ∣ g0) (hqQ' : ¬ q ∣ Q') :
    q ∣ p ∧ ¬ q ^ 2 ∣ g0 := by
  have hqQ : q ∣ Q := thin_factor_dvd_Q h1 hβ hq hqg
  have ha : (-5 / 24 * β ^ 3 : ℚ) ≠ 0 :=
    mul_ne_zero (by norm_num : (-5 / 24 : ℚ) ≠ 0) (pow_ne_zero 3 hβ)
  have hu : IsUnit (C (-5 / 24 * β ^ 3) : ℚ[X]) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)
  have hu0 : IsUnit (C (-5 / 21 : ℚ)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num : (-5 / 21 : ℚ) ≠ 0))
  have hb : (7 * β / 10 : ℚ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num : (7 : ℚ) ≠ 0) hβ) (by norm_num)
  have hu1 : IsUnit (C (7 * β / 10) : ℚ[X]) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb)
  have hd := dvd_mul_of_dvd_left hqg m0
  rw [h3, dvd_add_left (dvd_mul_of_dvd_left hqQ U)] at hd
  have hs : q ∣ p * Q' - e * Q :=
    hu1.dvd_mul_left.mp (hq.prime.dvd_of_dvd_pow (hu0.dvd_mul_left.mp hd))
  have hpQ : q ∣ p * Q' := by
    simpa only [sub_add_cancel] using dvd_add hs (dvd_mul_of_dvd_right hqQ e)
  have hqp : q ∣ p := (hq.prime.dvd_mul.mp hpQ).resolve_right hqQ'
  refine ⟨hqp, ?_⟩
  intro hq2
  obtain ⟨H, hQ⟩ := hqQ
  have hqH : ¬ q ∣ H := by
    intro hH
    apply hqQ'
    rw [← hder, hQ, derivative_mul]
    exact dvd_add (dvd_mul_of_dvd_right hH q.derivative) (dvd_mul_right q H.derivative)
  obtain ⟨G, hG⟩ := hq2
  have he : G * l0 = C (-5 / 24 * β ^ 3) * H ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hq.ne_zero)
    calc
      q ^ 2 * (G * l0) = g0 * l0 := by rw [hG]; ring
      _ = C (-5 / 24 * β ^ 3) * Q ^ 2 := h1
      _ = q ^ 2 * (C (-5 / 24 * β ^ 3) * H ^ 2) := by rw [hQ]; ring
  have hql : ¬ q ∣ l0 := by
    intro hl
    have ht : q ∣ C (-5 / 24 * β ^ 3) * H ^ 2 :=
      he ▸ dvd_mul_of_dvd_right hl G
    exact hqH (hq.prime.dvd_of_dvd_pow (hu.dvd_mul_left.mp ht))
  by_cases hqX : Associated q (X : ℚ[X])
  · have hXQ : (X : ℚ[X]) ∣ Q := hqX.dvd'.trans ⟨H, hQ⟩
    have hQ0 : Q.eval 0 = 0 := by
      rw [← coeff_zero_eq_eval_zero]
      exact X_dvd_iff.mp hXQ
    have hXp : (X : ℚ[X]) ∣ p := X_dvd_iff.mpr (by
      rw [coeff_zero_eq_eval_zero]
      exact hp0.trans hQ0)
    have hXJ : (X : ℚ[X]) ∣ J0 := X_dvd_iff.mpr (by
      rw [coeff_zero_eq_eval_zero]
      simpa only [hQ0, mul_zero] using hJ0)
    have hXg : (X : ℚ[X]) ^ 2 ∣ g0 := hqX.pow_pow.dvd'.trans ⟨G, hG⟩
    have hXl : ¬ (X : ℚ[X]) ∣ l0 := fun hh => hql (hqX.dvd.trans hh)
    have hXF : (X : ℚ[X]) ^ 2 ∣ g1 * l0 + g0 * l1 := by
      rw [h2]
      apply dvd_sub
      · have ht : (X : ℚ[X]) ^ 2 ∣ X * p := by
          simpa only [sq] using mul_dvd_mul (dvd_refl (X : ℚ[X])) hXp
        simpa only [mul_assoc] using
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht (C (β ^ 3 / 8))) Q'
      · have ht : (X : ℚ[X]) ^ 2 ∣ Q * J0 := by
          simpa only [sq] using mul_dvd_mul hXQ hXJ
        simpa only [mul_assoc] using dvd_mul_of_dvd_right ht (C (β ^ 3 / 24))
    have hprod : (X : ℚ[X]) ^ 2 ∣ g1 * l0 :=
      (dvd_add_left (dvd_mul_of_dvd_left hXg l1)).mp hXF
    have hcop : IsCoprime (X : ℚ[X]) l0 :=
      (prime_X.irreducible.isCoprime_or_dvd l0).resolve_right hXl
    exact prim0 hXg (hcop.pow_left.dvd_of_dvd_mul_right hprod)
  · apply prim q hq hqX ⟨G, hG⟩
    have hqF : q ∣ g1 * l0 + g0 * l1 := by
      rw [h2]
      exact dvd_sub
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqp (C (β ^ 3 / 8) * X)) Q')
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨H, hQ⟩ (C (β ^ 3 / 24))) J0)
    have ht : q ∣ g1 * l0 :=
      (dvd_add_left (dvd_mul_of_dvd_left hqg l1)).mp hqF
    exact (hq.prime.dvd_mul.mp ht).resolve_right hql

lemma thin_cub_natDegree {c0 c1 c2 c3 : ℚ} (hc3 : c3 ≠ 0) :
    (cub c0 c1 c2 c3).natDegree = 3 := by
  unfold cub
  compute_degree!

lemma thin_factor_degrees {g0 l0 Q : ℚ[X]} {α : ℚ}
    (hg0 : g0.natDegree ≤ 3) (hl0 : l0.natDegree ≤ 3)
    (hQ : Q.natDegree = 3) (hα : α ≠ 0)
    (hprod : g0 * l0 = C α * Q ^ 2) :
    g0 ≠ 0 ∧ l0 ≠ 0 ∧ g0.natDegree = 3 ∧ l0.natDegree = 3 := by
  have hQne : Q ≠ 0 := by
    intro hz
    simp only [hz, natDegree_zero] at hQ
    omega
  have hprodne : g0 * l0 ≠ 0 := by
    rw [hprod]
    exact mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero _ hQne)
  have hg0ne := left_ne_zero_of_mul hprodne
  have hl0ne := right_ne_zero_of_mul hprodne
  have hdeg := congrArg natDegree hprod
  rw [natDegree_mul hg0ne hl0ne, natDegree_C_mul hα, natDegree_pow, hQ] at hdeg
  exact ⟨hg0ne, hl0ne, by omega, by omega⟩


lemma thin_degree_contradiction_of_capacity {g0 p : ℚ[X]}
    (hg0 : g0.natDegree = 3) (hp : p.natDegree ≤ 2) (hpne : p ≠ 0)
    (cap : ∀ q : ℚ[X], Irreducible q → q ∣ g0 → q ∣ p ∧ ¬ q ^ 2 ∣ g0) :
    False := by
  classical
  have hg0ne : g0 ≠ 0 := by
    intro hz
    simp only [hz, natDegree_zero] at hg0
    omega
  have hsq : Squarefree g0 := (squarefree_iff_no_irreducibles hg0ne).mpr (by
    intro q hq hd
    have hqg : q ∣ g0 := (dvd_mul_left q q).trans hd
    exact (cap q hq hqg).2 (by simpa only [pow_two] using hd))
  have hsub : UniqueFactorizationMonoid.primeFactors g0 ⊆
      UniqueFactorizationMonoid.primeFactors p := by
    intro q hq
    have hqf := UniqueFactorizationMonoid.mem_primeFactors.mp hq
    have hh := (UniqueFactorizationMonoid.mem_normalizedFactors_iff' hg0ne).mp hqf
    apply UniqueFactorizationMonoid.mem_primeFactors.mpr
    exact (UniqueFactorizationMonoid.mem_normalizedFactors_iff' hpne).mpr
      ⟨hh.1, hh.2.1, (cap q hh.1 hh.2.2).1⟩
  have hradp : UniqueFactorizationMonoid.radical g0 ∣ p :=
    (UniqueFactorizationMonoid.radical_dvd_iff_primeFactors_subset hpne).mpr hsub
  have hdiv : g0 ∣ p := (hsq.isRadical.dvd_radical hg0ne).trans hradp
  have hdeg := natDegree_le_of_dvd hdiv hpne
  omega

lemma thin_squarefree_contradiction {g0 p Q Qp : ℚ[X]}
    (hg0 : g0.natDegree = 3) (hp : p.natDegree ≤ 2) (hpne : p ≠ 0)
    (hsq : Squarefree Q) (hder : derivative Q = Qp) (hgQ : g0 ∣ Q ^ 2)
    (cap : ∀ q : ℚ[X], Irreducible q → q ∣ g0 → ¬ q ∣ Qp →
      q ∣ p ∧ ¬ q ^ 2 ∣ g0) : False := by
  have hcop : IsCoprime Q Qp := by
    simpa only [Separable, hder] using
      (PerfectField.separable_iff_squarefree.mpr hsq)
  apply thin_degree_contradiction_of_capacity hg0 hp hpne
  intro q hq hd
  have hqQ : q ∣ Q := hq.prime.dvd_of_dvd_pow (hd.trans hgQ)
  exact cap q hq hd (fun hqQp => hq.not_isUnit (hcop.isUnit_of_dvd' hqQ hqQp))

lemma thin_jet_cub1_derivative (c1 c2 c3 : ℚ) :
    derivative (cub1 c1 c2 c3) = cub2 c2 c3 := by
  apply Polynomial.funext
  intro x
  simp only [cub1, cub2, derivative_add, derivative_C_mul_X_pow,
    derivative_C_mul_X, derivative_C, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    eval_add, eval_mul, eval_C, eval_X, eval_zero]
  ring

lemma thin_jet_cub2_derivative (c2 c3 : ℚ) :
    derivative (cub2 c2 c3) = C (6 * c3) := by
  simp only [cub2, derivative_add, derivative_C_mul_X, derivative_C, add_zero]

lemma thin_jet_first {p J0 : ℚ[X]} {c0 c1 c2 c3 β k : ℚ}
    (h0 : (cub c0 c1 c2 c3).eval k = 0)
    (h1 : (cub1 c1 c2 c3).eval k = 0) :
    (C (β ^ 3 / 8) * X * p * cub1 c1 c2 c3 -
      C (β ^ 3 / 24) * cub c0 c1 c2 c3 * J0).derivative.eval k =
      β ^ 3 / 8 * k * p.eval k * (cub2 c2 c3).eval k := by
  simp only [derivative_sub, derivative_mul, derivative_C, derivative_X,
    thin_cub_derivative, thin_jet_cub1_derivative, eval_sub, eval_add, eval_mul,
    eval_C, eval_X, h0, h1, zero_mul, mul_zero, zero_add, add_zero, mul_one, sub_zero]

lemma thin_jet_first_second {p J0 : ℚ[X]} {c0 c1 c2 c3 β k : ℚ}
    (h0 : (cub c0 c1 c2 c3).eval k = 0)
    (h1 : (cub1 c1 c2 c3).eval k = 0)
    (h2 : (cub2 c2 c3).eval k = 0) :
    (C (β ^ 3 / 8) * X * p * cub1 c1 c2 c3 -
      C (β ^ 3 / 24) * cub c0 c1 c2 c3 * J0).derivative.derivative.eval k =
      3 / 4 * β ^ 3 * c3 * k * p.eval k := by
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_C,
    derivative_X, thin_cub_derivative,
    thin_jet_cub1_derivative, thin_jet_cub2_derivative, eval_sub, eval_add,
    eval_mul, eval_C, eval_X, h0, h1, h2, zero_mul, mul_zero, zero_add, add_zero,
    mul_one, sub_zero]
  ring

lemma thin_jet_second_second {p e U1 U2 : ℚ[X]} {c0 c1 c2 c3 β k : ℚ}
    (h0 : (cub c0 c1 c2 c3).eval k = 0)
    (h1 : (cub1 c1 c2 c3).eval k = 0) :
    (C (-5 / 21) * (C (7 * β / 10) *
      (p * cub1 c1 c2 c3 - e * cub c0 c1 c2 c3)) ^ 2 +
      cub c0 c1 c2 c3 * (C (7 / 48 * β ^ 2) * p ^ 2 * cub2 c2 c3 +
        U1 * cub c0 c1 c2 c3 + U2 * cub1 c1 c2 c3)).derivative.derivative.eval k =
      -7 / 80 * β ^ 2 * p.eval k ^ 2 * (cub2 c2 c3).eval k ^ 2 := by
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow,
    derivative_C, thin_cub_derivative,
    thin_jet_cub1_derivative, thin_jet_cub2_derivative, eval_sub, eval_add,
    eval_mul, eval_pow, eval_C, h0, h1, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

lemma thin_root_bound {f : ℚ[X]} (hf : f ≠ 0) (k : ℚ) :
    f.rootMultiplicity k ≤ f.natDegree := by
  simpa only [natDegree_pow, natDegree_X_sub_C, Nat.mul_one] using
    natDegree_le_of_dvd (f.pow_rootMultiplicity_dvd k) hf

lemma thin_deriv_zero_of_sq {f : ℚ[X]} {k : ℚ}
    (h : (X - C k) ^ 2 ∣ f) : f.derivative.eval k = 0 := by
  have hd : X - C k ∣ f.derivative := by
    simpa only [Nat.reduceSub, pow_one] using pow_sub_one_dvd_derivative_of_pow_dvd h
  exact dvd_iff_isRoot.mp hd

lemma thin_second_zero_of_cube {f : ℚ[X]} {k : ℚ}
    (h : (X - C k) ^ 3 ∣ f) : f.derivative.derivative.eval k = 0 := by
  apply thin_deriv_zero_of_sq
  simpa only [Nat.reduceSub] using pow_sub_one_dvd_derivative_of_pow_dvd h

lemma thin_product_root_sum {g l Q : ℚ[X]} {α k : ℚ}
    (hα : α ≠ 0) (hQ : Q ≠ 0) (h : g * l = C α * Q ^ 2) :
    g.rootMultiplicity k + l.rootMultiplicity k = 2 * Q.rootMultiplicity k := by
  have hp : g * l ≠ 0 := by
    rw [h]
    exact mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero 2 hQ)
  calc
    g.rootMultiplicity k + l.rootMultiplicity k = (g * l).rootMultiplicity k :=
      (rootMultiplicity_mul hp).symm
    _ = (C α * (Q * Q)).rootMultiplicity k := by rw [h, pow_two]
    _ = 2 * Q.rootMultiplicity k := by
      rw [rootMultiplicity_mul
        (mul_ne_zero (C_ne_zero.mpr hα) (mul_ne_zero hQ hQ)),
        rootMultiplicity_C, rootMultiplicity_mul (mul_ne_zero hQ hQ)]
      omega

lemma thin_factor_root_mult {Q : ℚ[X]} {c k l : ℚ} (hc : c ≠ 0)
    (h : Q = C c * (X - C k) ^ 2 * (X - C l)) :
    Q.rootMultiplicity k = 2 + if k = l then 1 else 0 := by
  rw [h]
  rw [rootMultiplicity_mul
    (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc)
      (pow_ne_zero 2 (X_sub_C_ne_zero k))) (X_sub_C_ne_zero l))]
  rw [rootMultiplicity_mul
    (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero 2 (X_sub_C_ne_zero k))),
    rootMultiplicity_C, rootMultiplicity_X_sub_C_pow, rootMultiplicity_X_sub_C]

lemma thin_root_three_form {f : ℚ[X]} {k : ℚ} (hd : f.natDegree ≤ 3)
    (hm : 3 ≤ f.rootMultiplicity k) (hf : f ≠ 0) :
    f = C f.leadingCoeff * (X - C k) ^ 3 := by
  apply eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C k).pow 3)
  · exact (le_rootMultiplicity_iff hf).mp hm
  · simpa only [natDegree_pow, natDegree_X_sub_C, Nat.mul_one] using hd

lemma thin_factor_evals {c0 c1 c2 c3 k l : ℚ}
    (hfac : cub c0 c1 c2 c3 = C c3 * (X - C k) ^ 2 * (X - C l)) :
    (cub c0 c1 c2 c3).eval k = 0 ∧ (cub1 c1 c2 c3).eval k = 0 ∧
      (cub2 c2 c3).eval k = 2 * c3 * (k - l) ∧
      (cub1 c1 c2 c3).eval l = c3 * (l - k) ^ 2 := by
  have hder : cub1 c1 c2 c3 =
      C c3 * (C 2 * (X - C k) * (X - C l) + (X - C k) ^ 2) := by
    rw [← thin_cub_derivative c0, hfac]
    apply Polynomial.funext
    intro x
    simp only [derivative_mul, derivative_pow, derivative_sub, derivative_C,
      derivative_X, Nat.reduceSub, Nat.cast_ofNat, eval_add, eval_sub, eval_mul,
      eval_pow, eval_C, eval_X, eval_zero, eval_one]
    ring
  have hder2 : cub2 c2 c3 = C c3 * (C 2 * (X - C l) + C 4 * (X - C k)) := by
    rw [← thin_jet_cub1_derivative c1, hder]
    apply Polynomial.funext
    intro x
    simp only [derivative_add, derivative_mul, derivative_pow, derivative_sub,
      derivative_C, derivative_X, Nat.reduceSub, Nat.cast_ofNat, eval_add,
      eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_zero, eval_one]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hfac]
  · simp [hder]
  · simp only [hder2, eval_mul, eval_add, eval_C, eval_sub, eval_X]
    ring
  · simp [hder]

lemma thin_repeated_contradiction
    {g0 g1 l0 l1 m0 p e J0 U1 U2 : ℚ[X]} {c0 c1 c2 c3 β k l : ℚ}
    (hg0d : g0.natDegree ≤ 3) (hl0d : l0.natDegree ≤ 3)
    (h1 : g0 * l0 = C (-5 / 24 * β ^ 3) * cub c0 c1 c2 c3 ^ 2)
    (h2 : g1 * l0 + g0 * l1 =
      C (β ^ 3 / 8) * X * p * cub1 c1 c2 c3 -
        C (β ^ 3 / 24) * cub c0 c1 c2 c3 * J0)
    (h3 : g0 * m0 =
      C (-5 / 21) * (C (7 * β / 10) *
        (p * cub1 c1 c2 c3 - e * cub c0 c1 c2 c3)) ^ 2 +
      cub c0 c1 c2 c3 * (C (7 / 48 * β ^ 2) * p ^ 2 * cub2 c2 c3 +
        U1 * cub c0 c1 c2 c3 + U2 * cub1 c1 c2 c3))
    (hβ : β ≠ 0) (hc3 : c3 ≠ 0)
    (hfac : cub c0 c1 c2 c3 = C c3 * (X - C k) ^ 2 * (X - C l))
    (hk : k ≠ 0) (hpk : p.eval k ≠ 0)
    (capacity : ∀ q : ℚ[X], Irreducible q → q ∣ g0 →
      ¬ q ∣ cub1 c1 c2 c3 → ¬ q ^ 2 ∣ g0) : False := by
  have hQ : cub c0 c1 c2 c3 ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc3)
      (pow_ne_zero 2 (X_sub_C_ne_zero k))) (X_sub_C_ne_zero l)
  have hα : (-5 / 24 * β ^ 3 : ℚ) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 hβ)
  have hprod : g0 * l0 ≠ 0 := by
    rw [h1]
    exact mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero 2 hQ)
  have hg0 : g0 ≠ 0 := (mul_ne_zero_iff.mp hprod).1
  have hl0 : l0 ≠ 0 := (mul_ne_zero_iff.mp hprod).2
  have hmg := (thin_root_bound hg0 k).trans hg0d
  have hml := (thin_root_bound hl0 k).trans hl0d
  have hsum := thin_product_root_sum (k := k) hα hQ h1
  rw [thin_factor_root_mult hc3 hfac] at hsum
  obtain ⟨hQ0, hQ1, hQ2, hQl⟩ := thin_factor_evals hfac
  by_cases hkl : k = l
  · have hmg3 : 3 ≤ g0.rootMultiplicity k := by
      simp only [if_pos hkl] at hsum
      omega
    have hml3 : 3 ≤ l0.rootMultiplicity k := by
      simp only [if_pos hkl] at hsum
      omega
    have hgd : (X - C k) ^ 3 ∣ g0 := (le_rootMultiplicity_iff hg0).mp hmg3
    have hld : (X - C k) ^ 3 ∣ l0 := (le_rootMultiplicity_iff hl0).mp hml3
    have hz : (g1 * l0 + g0 * l1).derivative.derivative.eval k = 0 :=
      thin_second_zero_of_cube (dvd_add (dvd_mul_of_dvd_right hld g1) (dvd_mul_of_dvd_left hgd l1))
    rw [h2, thin_jet_first_second hQ0 hQ1] at hz
    · exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero 3 hβ)) hc3) hk) hpk) hz
    · simpa [hkl] using hQ2
  · have hQ2ne : (cub2 c2 c3).eval k ≠ 0 := by
      rw [hQ2]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hc3) (sub_ne_zero.mpr hkl)
    have hmg2 : g0.rootMultiplicity k ≤ 2 := by
      by_contra hh
      have hgd : (X - C k) ^ 3 ∣ g0 := (le_rootMultiplicity_iff hg0).mp (by omega)
      have hz : (g0 * m0).derivative.derivative.eval k = 0 :=
        thin_second_zero_of_cube (dvd_mul_of_dvd_left hgd m0)
      rw [h3, thin_jet_second_second hQ0 hQ1] at hz
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero 2 hβ)) (pow_ne_zero 2 hpk)) (pow_ne_zero 2 hQ2ne)) hz
    have hmgne2 : g0.rootMultiplicity k ≠ 2 := by
      intro hmg_eq
      have hml2 : 2 ≤ l0.rootMultiplicity k := by
        simp only [if_neg hkl] at hsum
        omega
      have hgd : (X - C k) ^ 2 ∣ g0 := (le_rootMultiplicity_iff hg0).mp hmg_eq.ge
      have hld : (X - C k) ^ 2 ∣ l0 := (le_rootMultiplicity_iff hl0).mp hml2
      have hz : (g1 * l0 + g0 * l1).derivative.eval k = 0 :=
        thin_deriv_zero_of_sq (dvd_add (dvd_mul_of_dvd_right hld g1) (dvd_mul_of_dvd_left hgd l1))
      rw [h2, thin_jet_first hQ0 hQ1] at hz
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (div_ne_zero (pow_ne_zero 3 hβ) (by norm_num)) hk) hpk) hQ2ne) hz
    have hml3 : 3 ≤ l0.rootMultiplicity k := by
      simp only [if_neg hkl] at hsum
      omega
    have hlform := thin_root_three_form hl0d hml3 hl0
    have hlev : l0.eval l ≠ 0 := by
      rw [hlform]
      simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hl0)
        (pow_ne_zero 3 (sub_ne_zero.mpr (Ne.symm hkl)))
    have hql : ¬ X - C l ∣ l0 := by
      intro hd
      exact hlev (dvd_iff_isRoot.mp hd)
    have hqcop : IsCoprime (X - C l) l0 :=
      ((irreducible_X_sub_C l).isCoprime_or_dvd l0).resolve_right hql
    have hqQ : X - C l ∣ cub c0 c1 c2 c3 := by
      rw [hfac]
      exact dvd_mul_left _ _
    have hqprod : (X - C l) ^ 2 ∣ g0 * l0 := by
      rw [h1]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqQ 2) _
    have hqg2 : (X - C l) ^ 2 ∣ g0 :=
      hqcop.pow_left.dvd_of_dvd_mul_right hqprod
    have hqg : X - C l ∣ g0 :=
      (dvd_pow_self (X - C l) (by decide : 2 ≠ 0)).trans hqg2
    have hqQ1 : ¬ X - C l ∣ cub1 c1 c2 c3 := by
      intro hd
      have hz : (cub1 c1 c2 c3).eval l = 0 := dvd_iff_isRoot.mp hd
      rw [hQl] at hz
      exact (mul_ne_zero hc3 (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hkl)))) hz
    exact capacity (X - C l) (irreducible_X_sub_C l) hqg hqQ1 hqg2

/-- The thin case: the three product identities, the degree bounds and primitivity force a
repeated rational root k of the cubic with p(k) = 0 (your Sections 7 and 8; k = 0 is included
because p(0) = Q(0)). Here hp0 and hJ0 encode that kappa divides p and J0 when it divides Q. -/
theorem thin_master {g0 g1 l0 l1 m0 p e J0 U1 U2 : ℚ[X]} {c0 c1 c2 c3 β : ℚ}
    (hg0 : g0.natDegree ≤ 3) (hl0 : l0.natDegree ≤ 3)
    (h1 : g0 * l0 = C (-5 / 24 * β ^ 3) * cub c0 c1 c2 c3 ^ 2)
    (h2 : g1 * l0 + g0 * l1 =
      C (β ^ 3 / 8) * X * p * cub1 c1 c2 c3 - C (β ^ 3 / 24) * cub c0 c1 c2 c3 * J0)
    (h3 : g0 * m0 =
      C (-5 / 21) * (C (7 * β / 10) * (p * cub1 c1 c2 c3 - e * cub c0 c1 c2 c3)) ^ 2 +
        cub c0 c1 c2 c3 * (C (7 / 48 * β ^ 2) * p ^ 2 * cub2 c2 c3 + U1 * cub c0 c1 c2 c3 +
          U2 * cub1 c1 c2 c3))
    (hβ : β ≠ 0) (hc3 : c3 ≠ 0) (hp : p.natDegree ≤ 2) (hpne : p ≠ 0)
    (hp0 : p.eval 0 = c0) (hJ0 : J0.eval 0 = 15 * c0)
    (prim : ∀ q : ℚ[X], Irreducible q → ¬ Associated q X → q ^ 2 ∣ g0 → ¬ q ∣ g1)
    (prim0 : X ^ 2 ∣ g0 → ¬ X ^ 2 ∣ g1) :
    ∃ k : ℚ, c3 * k ^ 3 + c2 * k ^ 2 + c1 * k + c0 = 0 ∧
      3 * c3 * k ^ 2 + 2 * c2 * k + c1 = 0 ∧ p.eval k = 0 := by
  have hder := thin_cub_derivative c0 c1 c2 c3
  have ha : (-5 / 24 * β ^ 3 : ℚ) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 hβ)
  obtain ⟨_, _, hg0d, _⟩ :=
    thin_factor_degrees hg0 hl0 (thin_cub_natDegree hc3) ha h1
  have hp0' : p.eval 0 = (cub c0 c1 c2 c3).eval 0 := by
    simpa only [cub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_add] using hp0
  have hJ0' : J0.eval 0 = 15 * (cub c0 c1 c2 c3).eval 0 := by
    simpa only [cub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_add] using hJ0
  have cap : ∀ q : ℚ[X], Irreducible q → q ∣ g0 → ¬ q ∣ cub1 c1 c2 c3 →
      q ∣ p ∧ ¬ q ^ 2 ∣ g0 := by
    intro q hq hd hqQ
    exact thin_simple_factor hder h1 h2 h3 hβ hp0' hJ0' prim prim0 hq hd hqQ
  rcases thin_cubic_trichotomy hc3 with hs | ⟨k, l, hfac⟩
  · have hu : IsUnit (C (-5 / 24 * β ^ 3) : ℚ[X]) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)
    have hgQ : g0 ∣ cub c0 c1 c2 c3 ^ 2 := by
      apply hu.dvd_mul_left.mp
      rw [← h1]
      exact dvd_mul_right g0 l0
    exact False.elim (thin_squarefree_contradiction hg0d hp hpne hs hder hgQ cap)
  · have hk0 : (cub c0 c1 c2 c3).eval k = 0 := by
      rw [hfac]
      simp
    have hk1 : (cub1 c1 c2 c3).eval k = 0 := by
      rw [← hder, hfac]
      simp only [derivative_mul, derivative_C, derivative_pow, derivative_sub,
        derivative_X, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
        eval_zero, eval_one, sub_self, zero_mul, mul_zero, zero_add, add_zero,
        Nat.reduceSub, pow_one, zero_pow (by decide : 2 ≠ 0)]
    refine ⟨k, ?_, ?_, ?_⟩
    · simpa only [cub, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hk0
    · simpa only [cub1, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hk1
    · by_cases hk : k = 0
      · subst k
        have hc0 : c0 = 0 := by simpa [cub] using hk0
        exact hp0.trans hc0
      · by_contra hpk
        exact thin_repeated_contradiction hg0 hl0 h1 h2 h3 hβ hc3 hfac hk hpk
          (fun q hq hd hqQ => (cap q hq hd hqQ).2)

private lemma axis_constant_eq_zero {g : ℚ[X]} (hg : Irreducible g)
    {c : ℚ} (h : g ∣ C c) : c = 0 := by
  by_contra hc
  exact hg.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr
    (isUnit_iff_ne_zero.mpr hc)))

private lemma axis_cancel_scalar_X_pow {g p f : ℚ[X]} (hg : Irreducible g)
    (hgX : ¬ g ∣ X) (hgp : ¬ g ∣ p) {c : ℚ} (hc : c ≠ 0) (n : ℕ)
    (h : g ∣ C c * X * p ^ n * f) : g ∣ f := by
  have hn : ¬ g ∣ p ^ n := fun hd => hgp (hg.prime.dvd_of_dvd_pow hd)
  have hcx : ¬ g ∣ C c * X := by
    intro hd
    rcases hg.prime.dvd_mul.mp hd with hd | hd
    · exact hc (axis_constant_eq_zero hg hd)
    · exact hgX hd
  have hleft : ¬ g ∣ C c * X * p ^ n := by
    intro hd
    exact (hg.prime.dvd_mul.mp hd).elim hcx hn
  exact (hg.prime.dvd_mul.mp h).resolve_left hleft

private lemma axis_scalar_eq_zero_of_product {g p : ℚ[X]} (hg : Irreducible g)
    (hgX : ¬ g ∣ X) (hgp : ¬ g ∣ p) {c : ℚ} (n : ℕ)
    (h : g ∣ C c * X * p ^ n) : c = 0 := by
  have hn : ¬ g ∣ p ^ n := fun hd => hgp (hg.prime.dvd_of_dvd_pow hd)
  have hcx : g ∣ C c * X := (hg.prime.dvd_mul.mp h).resolve_right hn
  exact axis_constant_eq_zero hg ((hg.prime.dvd_mul.mp hcx).resolve_right hgX)

/-- The axis case (bidegrees (w,0)): g irreducible of degree at most 2 dividing the conic
coefficients of f_r, sigma_2 and sigma_3, not dividing kappa or p. Then the cubic vanishes
identically (your Section 3). sigma3 is the right side of your certificate (9), with arbitrary
cofactors A3, B3. -/
theorem axis_master {g p J0 V1 V2 V3 A3 B3 : ℚ[X]} {c0 c1 c2 c3 β : ℚ}
    (hg : Irreducible g) (hgd : g.natDegree ≤ 2) (hβ : β ≠ 0)
    (hgX : ¬ g ∣ X) (hgp : ¬ g ∣ p)
    (d0 : g ∣ C (-5 / 24 * β ^ 3) * cub c0 c1 c2 c3 ^ 2)
    (d1 : g ∣ C (β ^ 3 / 8) * X * p * cub1 c1 c2 c3 - C (β ^ 3 / 24) * cub c0 c1 c2 c3 * J0)
    (d2 : g ∣ -(C (1 / 8 * β ^ 2 * c3) * X * p ^ 3) + V1 * cub c0 c1 c2 c3 +
      V2 * cub1 c1 c2 c3 + V3 * cub2 c2 c3)
    (d3 : g ∣ -(C (21 / 640 * β ^ 3) * X * p ^ 4 * cub2 c2 c3 ^ 2) + A3 * cub c0 c1 c2 c3 +
      B3 * cub1 c1 c2 c3) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have _hgd := hgd
  have ha : (-5 / 24 * β ^ 3 : ℚ) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ hβ)
  have hQ : g ∣ cub c0 c1 c2 c3 := by
    apply hg.prime.dvd_of_dvd_pow
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)).dvd_mul_left.mp d0
  have hrest : g ∣ C (β ^ 3 / 24) * cub c0 c1 c2 c3 * J0 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hQ _) _
  have hQ1 : g ∣ cub1 c1 c2 c3 := by
    apply axis_cancel_scalar_X_pow hg hgX hgp
      (div_ne_zero (pow_ne_zero 3 hβ) (by norm_num : (8 : ℚ) ≠ 0)) 1
    simpa only [pow_one] using (dvd_sub_left hrest).mp d1
  have hQ2 : g ∣ cub2 c2 c3 := by
    apply hg.prime.dvd_of_dvd_pow
    apply axis_cancel_scalar_X_pow hg hgX hgp
      (mul_ne_zero (by norm_num : (21 / 640 : ℚ) ≠ 0) (pow_ne_zero 3 hβ)) 4
    apply dvd_neg.mp
    exact (dvd_add_left (dvd_mul_of_dvd_right hQ A3)).mp
      ((dvd_add_left (dvd_mul_of_dvd_right hQ1 B3)).mp d3)
  have hc3mul : (1 / 8 * β ^ 2 * c3 : ℚ) = 0 := by
    apply axis_scalar_eq_zero_of_product hg hgX hgp 3
    apply dvd_neg.mp
    exact (dvd_add_left (dvd_mul_of_dvd_right hQ V1)).mp
      ((dvd_add_left (dvd_mul_of_dvd_right hQ1 V2)).mp
        ((dvd_add_left (dvd_mul_of_dvd_right hQ2 V3)).mp d2))
  have hc3 : c3 = 0 := (mul_eq_zero.mp hc3mul).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hβ))
  have hc2mul : (2 * c2 : ℚ) = 0 := by
    apply axis_constant_eq_zero hg
    simpa only [cub2, hc3, mul_zero, C_0, zero_mul, zero_add] using hQ2
  have hc2 : c2 = 0 := by linarith
  have hc1 : c1 = 0 := by
    apply axis_constant_eq_zero hg
    simpa only [cub1, hc3, hc2, mul_zero, C_0, zero_mul, zero_add] using hQ1
  have hc0 : c0 = 0 := by
    apply axis_constant_eq_zero hg
    simpa only [cub, hc3, hc2, hc1, C_0, zero_mul, zero_add] using hQ
  exact ⟨hc0, hc1, hc2, hc3⟩

end NahmDR.D24
