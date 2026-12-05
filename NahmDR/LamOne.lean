import NahmDR.Coefficients

/-!
# First check of the definitions: `λ₁` in closed form

Section 3 defines `λ₁` as the Wick expectation of `U₂ + U₁²/2`. This file proves that the Lean
definition `lam … 1` equals the familiar closed form. Write `(s11 s12; s12 s22)` for the covariance
`(A + diag(X, Y))⁻¹`, `p = X(1+X)/6`, `q = Y(1+Y)/6` and `γ = (B + X/2, C + Y/2)`. Then

  λ₁ = −P₂(X)/8 · s11² + X(1+X)/4 · s11 − X/12 + (the same in `Y`, `s22`)
     + ½ (15p² s11³ + 15q² s22³ + 2pq(9 s11 s12 s22 + 6 s12³) + γ₁² s11 + γ₂² s22 + 2γ₁γ₂ s12
          − 6pγ₁ s11² − 6pγ₂ s11 s12 − 6qγ₁ s12 s22 − 6qγ₂ s22²),

with `P₂(X) = X(1+X)(1+2X)`. Two rational points are then checked against the Python mirror
(`tools/lean_mirror.py`). The file also proves `T₀ = 1`, which `lam` uses implicitly: its logarithm
is `log(1 + ∑_{j ≥ 1} T_j t^j)`.

Built and checked on 15 November 2026 (no `sorry`). Nothing here changes the frozen statement. It tests that the definitions compute what the paper
says, and its lemmas (`wick` is linear; `U₁`, `U₂` explicitly) will be reused for row E0.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NahmDR

variable {F : Type*} [Field F] [CharZero F]

/-! ## Small values -/

theorem factorial_zero_cast : ((Nat.factorial 0 : ℕ) : F) = 1 := by norm_num

theorem factorial_one_cast : ((Nat.factorial 1 : ℕ) : F) = 1 := by norm_num

theorem factorial_two_cast : ((Nat.factorial 2 : ℕ) : F) = 2 := by
  rw [show Nat.factorial 2 = 2 by decide]; norm_num

theorem factorial_three_cast : ((Nat.factorial 3 : ℕ) : F) = 6 := by
  rw [show Nat.factorial 3 = 6 by decide]; norm_num

theorem factorial_four_cast : ((Nat.factorial 4 : ℕ) : F) = 24 := by
  rw [show Nat.factorial 4 = 24 by decide]; norm_num

theorem bernoulli_zero_cast : ((bernoulli 0 : ℚ) : F) = 1 := by simp

theorem bernoulli_one_cast : ((bernoulli 1 : ℚ) : F) = -1 / 2 := by
  rw [bernoulli_one]; norm_num

theorem bernoulli_two_cast : ((bernoulli 2 : ℚ) : F) = 1 / 6 := by
  have h : bernoulli 2 = 1 / 6 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (show (2 : ℕ) ≠ 1 by norm_num), bernoulli'_two]
  rw [h]; norm_num

theorem evalP_zero (u : F) : evalP 0 u = u := by
  simp [evalP, Pn]

theorem evalP_one (u : F) : evalP 1 u = u * (1 + u) := by
  simp only [evalP, Pn, Polynomial.derivative_X, Polynomial.eval₂_mul, Polynomial.eval₂_add,
    Polynomial.eval₂_X, Polynomial.eval₂_one]
  ring

theorem evalP_two (u : F) : evalP 2 u = u * (1 + u) * (1 + 2 * u) := by
  simp only [evalP, Pn, Polynomial.derivative_mul, Polynomial.derivative_X,
    Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.eval₂_mul,
    Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_zero]
  ring

/-! ## Monomials and the Wick expectation -/

/-- The monomial `c · z₁ⁱ z₂ᵏ`. -/
def mon (c : F) (i k : ℕ) : MvPolynomial (Fin 2) F :=
  MvPolynomial.C c * (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ k)

theorem mon_mul (c c' : F) (i k i' k' : ℕ) :
    mon c i k * mon c' i' k' = mon (c * c') (i + i') (k + k') := by
  simp only [mon, map_mul, pow_add]
  ring

section Wick

variable (s11 s12 s22 : F)

/-- The defining sum of `wick` may run over any finite set containing the support. -/
theorem wick_eq_sum_of_subset {p : MvPolynomial (Fin 2) F} {S : Finset (Fin 2 →₀ ℕ)}
    (h : p.support ⊆ S) :
    wick s11 s12 s22 p = ∑ m ∈ S, MvPolynomial.coeff m p * moment s11 s12 s22 (m 0) (m 1) := by
  unfold wick
  refine Finset.sum_subset h fun m _ hm => ?_
  have hc : MvPolynomial.coeff m p = 0 := by
    by_contra hne
    exact hm (MvPolynomial.mem_support_iff.mpr hne)
  rw [hc, zero_mul]

theorem wick_add (p q : MvPolynomial (Fin 2) F) :
    wick s11 s12 s22 (p + q) = wick s11 s12 s22 p + wick s11 s12 s22 q := by
  have hp : p.support ⊆ p.support ∪ q.support := fun m hm => Finset.mem_union_left _ hm
  have hq : q.support ⊆ p.support ∪ q.support := fun m hm => Finset.mem_union_right _ hm
  rw [wick_eq_sum_of_subset s11 s12 s22 MvPolynomial.support_add,
    wick_eq_sum_of_subset s11 s12 s22 hp, wick_eq_sum_of_subset s11 s12 s22 hq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_add, add_mul]

theorem wick_C_mul (c : F) (p : MvPolynomial (Fin 2) F) :
    wick s11 s12 s22 (MvPolynomial.C c * p) = c * wick s11 s12 s22 p := by
  have h : (MvPolynomial.C c * p).support ⊆ p.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)
  rw [wick_eq_sum_of_subset s11 s12 s22 h, wick, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_C_mul, mul_assoc]

theorem wick_X_pow_mul_X_pow (i k : ℕ) :
    wick s11 s12 s22 ((MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ^ i * MvPolynomial.X 1 ^ k) =
      moment s11 s12 s22 i k := by
  have hm : (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ^ i * MvPolynomial.X 1 ^ k =
      MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 k) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul]
  rw [hm, wick_eq_sum_of_subset s11 s12 s22 MvPolynomial.support_monomial_subset,
    Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl, one_mul]
  congr 1 <;> simp

theorem wick_mon (c : F) (i k : ℕ) :
    wick s11 s12 s22 (mon c i k) = c * moment s11 s12 s22 i k := by
  rw [mon, wick_C_mul, wick_X_pow_mul_X_pow]

/-! ## The Gaussian moments that occur in `λ₁` -/

/-- Evaluates the finite sum defining `moment` at numerals. -/
local macro "moment_eval" : tactic =>
  `(tactic| first
    | (norm_num [Finset.sum_range_succ, Nat.factorial]; done)
    | (norm_num [Finset.sum_range_succ, Nat.factorial] <;> ring1)
    | (simp [Finset.sum_range_succ, Nat.factorial] <;> ring1)
    | (simp +decide [Finset.sum_range_succ, Nat.factorial] <;> ring1))

theorem moment_0_0 : moment s11 s12 s22 0 0 = 1 := by
  unfold moment; rw [show min 0 0 + 1 = 1 from rfl]; moment_eval

theorem moment_2_0 : moment s11 s12 s22 2 0 = s11 := by
  unfold moment; rw [show min 2 0 + 1 = 1 from rfl]; moment_eval

theorem moment_0_2 : moment s11 s12 s22 0 2 = s22 := by
  unfold moment; rw [show min 0 2 + 1 = 1 from rfl]; moment_eval

theorem moment_1_1 : moment s11 s12 s22 1 1 = s12 := by
  unfold moment; rw [show min 1 1 + 1 = 2 from rfl]; moment_eval

theorem moment_4_0 : moment s11 s12 s22 4 0 = 3 * s11 ^ 2 := by
  unfold moment; rw [show min 4 0 + 1 = 1 from rfl]; moment_eval

theorem moment_0_4 : moment s11 s12 s22 0 4 = 3 * s22 ^ 2 := by
  unfold moment; rw [show min 0 4 + 1 = 1 from rfl]; moment_eval

theorem moment_3_1 : moment s11 s12 s22 3 1 = 3 * s11 * s12 := by
  unfold moment; rw [show min 3 1 + 1 = 2 from rfl]; moment_eval

theorem moment_1_3 : moment s11 s12 s22 1 3 = 3 * s22 * s12 := by
  unfold moment; rw [show min 1 3 + 1 = 2 from rfl]; moment_eval

theorem moment_6_0 : moment s11 s12 s22 6 0 = 15 * s11 ^ 3 := by
  unfold moment; rw [show min 6 0 + 1 = 1 from rfl]; moment_eval

theorem moment_0_6 : moment s11 s12 s22 0 6 = 15 * s22 ^ 3 := by
  unfold moment; rw [show min 0 6 + 1 = 1 from rfl]; moment_eval

theorem moment_3_3 : moment s11 s12 s22 3 3 = 9 * s11 * s22 * s12 + 6 * s12 ^ 3 := by
  unfold moment; rw [show min 3 3 + 1 = 4 from rfl]; moment_eval

end Wick

/-! ## `U₁` and `U₂` explicitly -/

/-- `U₁ = X(1+X)/6 · z₁³ + Y(1+Y)/6 · z₂³ − (B + X/2) z₁ − (C + Y/2) z₂`. -/
theorem U_one (B C X Y : F) :
    U B C X Y 1 = mon (X * (1 + X) / 6) 3 0 + mon (Y * (1 + Y) / 6) 0 3 +
      mon (-(B + X / 2)) 1 0 + mon (-(C + Y / 2)) 0 1 := by
  haveI : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  apply MvPolynomial.funext
  intro v
  rw [U, if_pos (rfl : (1 : ℕ) = 1)]
  simp [Finset.sum_range_succ, mon, evalP_zero, evalP_one, factorial_three_cast]
  ring1

set_option maxHeartbeats 1000000 in
/-- `U₂ = −P₂(X)/24 · z₁⁴ + X(1+X)/4 · z₁² − P₂(Y)/24 · z₂⁴ + Y(1+Y)/4 · z₂² − (X + Y)/12`. -/
theorem U_two (B C X Y : F) :
    U B C X Y 2 = mon (-(X * (1 + X) * (1 + 2 * X)) / 24) 4 0 + mon (X * (1 + X) / 4) 2 0 +
      mon (-(Y * (1 + Y) * (1 + 2 * Y)) / 24) 0 4 + mon (Y * (1 + Y) / 4) 0 2 +
      mon (-(X + Y) / 12) 0 0 := by
  haveI : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  apply MvPolynomial.funext
  intro v
  rw [U, if_neg (show (2 : ℕ) ≠ 1 by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, mon, map_add, map_sub, map_neg,
    map_mul, map_pow, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X, evalP_zero, evalP_one,
    evalP_two, bernoulli_zero_cast, bernoulli_one_cast, bernoulli_two_cast, factorial_zero_cast,
    factorial_one_cast, factorial_two_cast, factorial_four_cast]
  ring1

/-! ## `T₀`, `T₁` and `λ₁` -/

/-- Coefficient `s²` of `exp(f(s))` when `f 0 = 0`: `f₂ + f₁²/2`. -/
theorem expSeq_two (f : ℕ → MvPolynomial (Fin 2) F) (h0 : f 0 = 0) :
    expSeq f 2 = f 2 + MvPolynomial.C (2⁻¹ : F) * (f 1 * f 1) := by
  simp [expSeq, cpow, cauchy, unitSeq, Finset.sum_range_succ, h0]

/-- `T₀ = 1`. The definition of `lam` takes the logarithm of `1 + ∑_{j ≥ 1} T_j t^j`; the paper
takes `log ∑_{j ≥ 0} T_j t^j`. They agree because of this lemma. -/
theorem Tcoeff_zero (a b d B C X Y : F) : Tcoeff a b d B C X Y 0 = 1 := by
  have h1 : expSeq (fun n => if n = 0 then 0 else U B C X Y n) 0 = mon 1 0 0 := by
    simp [expSeq, cpow, unitSeq, mon]
  simp only [Tcoeff, Nat.mul_zero]
  rw [h1, wick_mon, moment_0_0, mul_one]

/-- `T₁ = E[U₂ + U₁²/2]`. -/
theorem Tcoeff_one (a b d B C X Y : F) :
    Tcoeff a b d B C X Y 1 =
      wick ((d + Y) / hessDet a b d X Y) (-b / hessDet a b d X Y) ((a + X) / hessDet a b d X Y)
        (U B C X Y 2 + MvPolynomial.C (2⁻¹ : F) * (U B C X Y 1 * U B C X Y 1)) := by
  have h := expSeq_two (fun n => if n = 0 then 0 else U B C X Y n) (by simp)
  simp only [Tcoeff, Nat.mul_one]
  rw [h]
  simp

/-- `λ₁ = T₁`. -/
theorem lam_one_eq_Tcoeff (a b d B C X Y : F) :
    lam a b d B C X Y 1 = Tcoeff a b d B C X Y 1 := by
  simp [lam, logSeq, cpow, cauchy, unitSeq, Finset.sum_range_succ]

/-- The closed form of `λ₁` in terms of the covariance entries `s11 s12 s22`. -/
def lamOneFormula (s11 s12 s22 B C X Y : F) : F :=
  let p := X * (1 + X) / 6
  let q := Y * (1 + Y) / 6
  let g₁ := B + X / 2
  let g₂ := C + Y / 2;
  -(X * (1 + X) * (1 + 2 * X)) / 8 * s11 ^ 2 + X * (1 + X) / 4 * s11 - X / 12
    - Y * (1 + Y) * (1 + 2 * Y) / 8 * s22 ^ 2 + Y * (1 + Y) / 4 * s22 - Y / 12
    + (15 * p ^ 2 * s11 ^ 3 + 15 * q ^ 2 * s22 ^ 3 + 2 * p * q * (9 * s11 * s12 * s22 + 6 * s12 ^ 3)
      + g₁ ^ 2 * s11 + g₂ ^ 2 * s22 + 2 * g₁ * g₂ * s12
      - 6 * p * g₁ * s11 ^ 2 - 6 * p * g₂ * s11 * s12 - 6 * q * g₁ * s12 * s22
      - 6 * q * g₂ * s22 ^ 2) / 2

set_option maxHeartbeats 1000000 in
/-- **`λ₁` in closed form**, with `(s11 s12; s12 s22) = (A + diag(X, Y))⁻¹`. -/
theorem lam_one (a b d B C X Y : F) :
    lam a b d B C X Y 1 =
      lamOneFormula ((d + Y) / hessDet a b d X Y) (-b / hessDet a b d X Y)
        ((a + X) / hessDet a b d X Y) B C X Y := by
  rw [lam_one_eq_Tcoeff, Tcoeff_one, U_one, U_two]
  generalize (d + Y) / hessDet a b d X Y = s11
  generalize -b / hessDet a b d X Y = s12
  generalize (a + X) / hessDet a b d X Y = s22
  simp only [add_mul, mul_add, mon_mul, wick_add, wick_C_mul, wick_mon, Nat.reduceAdd]
  simp only [moment_0_0, moment_2_0, moment_0_2, moment_1_1, moment_4_0, moment_0_4, moment_3_1,
    moment_1_3, moment_6_0, moment_0_6, moment_3_3]
  simp only [lamOneFormula]
  ring

/-! ## Two rational points, compared with `tools/lean_mirror.py` -/

/-- `A = (2 1; 1 1)`, `(B, C) = (1/3, -1/5)`, `(X, Y) = (1, 2)`: the mirror gives `187/1600`. -/
theorem lam_one_check₁ : lam (2 : ℚ) 1 1 (1 / 3) (-1 / 5) 1 2 1 = 187 / 1600 := by
  rw [lam_one]
  norm_num [lamOneFormula, hessDet]

/-- `A = (3 -1; -1 2)`, `(B, C) = (0, 1/2)`, `(X, Y) = (1/2, 3)`: the mirror gives `2969/31944`. -/
theorem lam_one_check₂ : lam (3 : ℚ) (-1) 2 0 (1 / 2) (1 / 2) 3 1 = 2969 / 31944 := by
  rw [lam_one]
  norm_num [lamOneFormula, hessDet]

end NahmDR
