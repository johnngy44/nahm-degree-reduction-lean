import NahmDR.D24Endpoint

/-!
# The endpoint family of the bilinear case: the pencil

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4, the common components of degree `(1, 1)`.

Mathlib-only statements about polynomials in Q[kappa][mu] (outer variable mu, inner variable
kappa), with hom2 from NahmDR.D24Endpoint.

PG is the chart image of an irreducible G of bidegree (1,1) in the family a = 1, d = 1 + b^2:
PG = c0 + c1 mu with c0, c1 in Q[kappa] of degree at most 1. The hypothesis hg says that the
conic value of order 0, kappa c0 + c1, is gamma p with p = (1 + b kappa)(1 + b kappa - 1).
Writing c0 = alpha + beta kappa, c1 = alpha' + beta' kappa this gives alpha' = 0,
alpha + beta' = gamma b, beta = gamma b^2, and
  hom2 1 u v PG = c1 u + c0 v = kappa (1 + b kappa) (gamma b^3 - beta' T)
for u = b^2 - T (b kappa + 1), v = b^2 kappa. Here beta' is not 0 (otherwise c1 = 0, against the
degree 1 in mu), so T = gamma b^3 / beta' works, and T is not 0. If T = b^2 then alpha = 0 and
PG = gamma b kappa (b + mu) is a product of two nonunits, against irreducibility.

The proofs were written and compiled by ChatGPT (Lean 4.24.0, Mathlib `f897ebcf`) from the
statements.
-/

noncomputable section

namespace NahmDR.D24

open Polynomial

/-- A component whose conic value of order `0` is `γ p` is a member of the pencil. -/
theorem pencil_of_shape {PG : ℚ[X][X]} {b γ : ℚ} (hb : b ≠ 0) (hγ : γ ≠ 0)
    (hirr : Irreducible PG) (hdeg : PG.natDegree = 1)
    (hc : ∀ j, (PG.coeff j).natDegree ≤ 1)
    (hg : X * PG.coeff 0 + PG.coeff 1 =
      C γ * ((C (1 : ℚ) + C b * X) * (C (1 : ℚ) + C b * X - 1))) :
    ∃ T : ℚ, T ≠ 0 ∧ T ≠ b ^ 2 ∧
      hom2 1 (C (b ^ 2) - C T * (C b * X + 1)) (C (b ^ 2) * X) PG = 0 := by
  let α : ℚ := (PG.coeff 0).coeff 0
  let δ : ℚ := (PG.coeff 1).coeff 1
  have heq : X * PG.coeff 0 + PG.coeff 1 =
      C (γ * b ^ 2) * X ^ 2 + C (γ * b) * X := by
    rw [hg]
    simp only [map_mul, map_pow, C_1]
    ring
  have hconst : (PG.coeff 1).coeff 0 = 0 := by
    simpa using congrArg (fun f : ℚ[X] => f.coeff 0) heq
  have hsum : α + δ = γ * b := by
    have hh := congrArg (fun f : ℚ[X] => f.coeff 1) heq
    simp only [coeff_add, coeff_X_mul, coeff_C_mul_X_pow, coeff_C_mul_X] at hh
    norm_num at hh
    exact hh
  have hc12 : (PG.coeff 1).coeff 2 = 0 :=
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hc 1) (by decide))
  have hlead : (PG.coeff 0).coeff 1 = γ * b ^ 2 := by
    have hh := congrArg (fun f : ℚ[X] => f.coeff 2) heq
    simp only [coeff_add, coeff_X_mul, coeff_C_mul_X_pow, coeff_C_mul_X, hc12] at hh
    norm_num at hh
    exact hh
  have h0 : PG.coeff 0 = C (γ * b ^ 2) * X + C α := by
    rw [eq_X_add_C_of_natDegree_le_one (hc 0), hlead]
  have h1 : PG.coeff 1 = C δ * X := by
    rw [eq_X_add_C_of_natDegree_le_one (hc 1), hconst, map_zero, add_zero]
  have hcoeff : PG.coeff 1 ≠ 0 := by
    rw [← hdeg, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hirr.ne_zero
  have hδ : δ ≠ 0 := by
    intro hz
    apply hcoeff
    rw [h1, hz, map_zero, zero_mul]
  let T : ℚ := γ * b ^ 3 / δ
  have hT : T ≠ 0 := div_ne_zero (mul_ne_zero hγ (pow_ne_zero 3 hb)) hδ
  have hTmul : δ * T = γ * b ^ 3 := by
    dsimp [T]
    field_simp
  have hTne : T ≠ b ^ 2 := by
    intro hTb
    have hd : (δ - γ * b) * b ^ 2 = 0 := by
      rw [hTb] at hTmul
      linear_combination hTmul
    have hd' : δ = γ * b :=
      sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right (pow_ne_zero 2 hb))
    have hα : α = 0 := by
      rw [hd'] at hsum
      linarith
    have hfac : PG = C (C (γ * b) * X) * (X + C (C b)) := by
      rw [eq_X_add_C_of_natDegree_le_one hdeg.le, h0, h1, hα, hd']
      simp only [map_zero, add_zero, map_mul, map_pow]
      ring
    rcases hirr.isUnit_or_isUnit hfac with hu | hu
    · exact not_isUnit_X (isUnit_of_mul_isUnit_right (isUnit_C.mp hu))
    · have hz := natDegree_eq_zero_of_isUnit hu
      simp at hz
  have hhom (u v : ℚ[X]) : hom2 1 u v PG = PG.coeff 1 * u + PG.coeff 0 * v := by
    simp [hom2, Finset.sum_range_succ]
  have hα : α = γ * b - δ := by linarith
  refine ⟨T, hT, hTne, ?_⟩
  calc
    hom2 1 (C (b ^ 2) - C T * (C b * X + 1)) (C (b ^ 2) * X) PG =
        C (γ * b ^ 3 - δ * T) * X * (C b * X + 1) := by
      rw [hhom, h0, h1, hα]
      simp only [map_mul, map_pow, map_sub]
      ring
    _ = 0 := by rw [hTmul, sub_self, map_zero, zero_mul, zero_mul]

lemma endShape_factor_ne_zero (b : ℚ) :
    (X * (C b * X + 1) : ℚ[X]) ^ 2 ≠ 0 := by
  apply pow_ne_zero
  apply mul_ne_zero X_ne_zero
  intro h
  have hh := congrArg (fun q : ℚ[X] => q.eval 0) h
  simp at hh

/-- The coefficients of a polynomial of degree at most `2` killed by `(κ (b κ + 1))²`. -/
theorem coeffs3_zero {b s0 s1 s2 : ℚ}
    (h : (X * (C b * X + 1)) ^ 2 * (C s0 + C s1 * X + C s2 * X ^ 2) = (0 : ℚ[X])) :
    s0 = 0 ∧ s1 = 0 ∧ s2 = 0 := by
  have hz := (mul_eq_zero.mp h).resolve_left (endShape_factor_ne_zero b)
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrArg (fun q : ℚ[X] => q.coeff 0) hz
  · simpa using congrArg (fun q : ℚ[X] => q.coeff 1) hz
  · simpa using congrArg (fun q : ℚ[X] => q.coeff 2) hz

/-- The coefficients of a polynomial of degree at most `4` killed by `(κ (b κ + 1))²`. -/
theorem coeffs5_zero {b s0 s1 s2 s3 s4 : ℚ}
    (h : (X * (C b * X + 1)) ^ 2 *
      (C s0 + C s1 * X + C s2 * X ^ 2 + C s3 * X ^ 3 + C s4 * X ^ 4) = (0 : ℚ[X])) :
    s0 = 0 ∧ s1 = 0 ∧ s2 = 0 ∧ s3 = 0 ∧ s4 = 0 := by
  have hz := (mul_eq_zero.mp h).resolve_left (endShape_factor_ne_zero b)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using congrArg (fun q : ℚ[X] => q.coeff 0) hz
  · simpa using congrArg (fun q : ℚ[X] => q.coeff 1) hz
  · simpa using congrArg (fun q : ℚ[X] => q.coeff 2) hz
  · simpa using congrArg (fun q : ℚ[X] => q.coeff 3) hz
  · simpa using congrArg (fun q : ℚ[X] => q.coeff 4) hz

end NahmDR.D24
