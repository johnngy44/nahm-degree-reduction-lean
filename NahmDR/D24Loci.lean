import NahmDR.D24Glue
import NahmDR.D24Roots

/-!
# The bilinear case on the five loci: the Nahm relation is not a component

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4, the common components of degree `(1, 1)`. Let `G` be irreducible of degree `(1, 1)` with
`f_r = G L`, `g₀ = con0 1 (chi a b d G)`, `ℓ₀ = con0 2 (chi a b d L)`, so that
`g₀ ℓ₀ = α Q̂²` with `α ≠ 0`. On each of the five parameter loci there is a relation
`H = bil k0 k1 k2 k3` at the Nahm point; `G` is not a constant multiple of `H`:

* `con0_chi_bil`: the conic value of order `0` of `H`;
* `bil_loci_no_component`: on the four loci other than `a = d`, the quadratic `con0 1 (chi H)` has
  no common root with `Q̂`;
* `bil_diag_no_component`: on `a = d` (`H = X - Y`), by the simple factor property `cap`.

The proofs were written and compiled by ChatGPT (Lean 4.24.0, Mathlib `f897ebcf`) from the
statements.
-/

noncomputable section

namespace NahmDR.D24

open Polynomial

theorem chi_C (a b d c : ℚ) : chi a b d (MvPolynomial.C c) = C (C c) := by
  exact (chi a b d).commutes c

theorem con0_mul_C (N : ℕ) (P : ℚ[X][X]) (q : ℚ[X]) : con0 N (P * C q) = con0 N P * q := by
  simp only [con0, Finset.sum_mul, coeff_mul_C]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The conic value of order 0 of a polynomial of degree at most (1, 1). -/
theorem con0_chi_bil (a b d k0 k1 k2 k3 : ℚ) :
    con0 1 (chi a b d (bil k0 k1 k2 k3)) =
      C (-(b * (k1 - k3 * d))) * X ^ 2 +
        C (k0 - k2 * d - a * (k1 - k3 * d) + b ^ 2 * k3) * X + C (a * b * k3 - b * k2) := by
  simp only [bil, map_add, map_mul, chi_C]
  simp [chi, linX, con0, Finset.sum_range_succ, Polynomial.map_sub, Polynomial.map_neg,
    Polynomial.map_mul, mul_coeff_one, coeff_add, coeff_sub, coeff_neg, coeff_C, coeff_X,
    map_sub, map_neg, map_mul, map_pow]
  ring

-- Clearing the denominator in the value of a quadratic at the root of a linear
-- polynomial gives a Bézout identity, also valid when the linear term vanishes.
private theorem loci_coprime {A B D m n : ℚ} (hr : A * n ^ 2 - B * m * n + D * m ^ 2 ≠ 0) :
    IsCoprime (C A * X ^ 2 + C B * X + C D) (C m * X + C n) := by
  let r := A * n ^ 2 - B * m * n + D * m ^ 2
  refine ⟨C r⁻¹ * C m ^ 2, -(C r⁻¹ * (C A * (C m * X - C n) + C B * C m)), ?_⟩
  calc
    _ = C r⁻¹ * C r := by
      conv_rhs => arg 2; simp only [r, map_add, map_sub, map_mul, map_pow]
      ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hr, map_one]

private theorem loci_exclude {g l Q : ℚ[X]} {α c A B D t : ℚ} (hα : α ≠ 0) (hc : c ≠ 0)
    (hg : g * C c = C A * X ^ 2 + C B * X + C D) (h1 : g * l = C α * Q ^ 2)
    (m n s u : ℚ) (hQ : Q = C t * ((C m * X + C n) ^ 2 * (C s * X + C u)))
    (ht : t ≠ 0) (hA : A ≠ 0) (hL : A * n ^ 2 - B * m * n + D * m ^ 2 ≠ 0)
    (hM : A * u ^ 2 - B * s * u + D * s ^ 2 ≠ 0) : False := by
  let H := C A * X ^ 2 + C B * X + C D
  have hcop : IsCoprime H (C α * Q ^ 2) := by
    rw [isCoprime_mul_unit_left_right (hα.isUnit.map C)]
    apply IsCoprime.pow_right
    rw [hQ, isCoprime_mul_unit_left_right (ht.isUnit.map C)]
    exact (loci_coprime hL).pow_right.mul_right (loci_coprime hM)
  have hgH : g ∣ H := ⟨C c, hg.symm⟩
  have hu := hcop.isUnit_of_dvd' hgH ⟨l, h1.symm⟩
  have hdeg := natDegree_eq_zero_of_isUnit (hu.mul (hc.isUnit.map C))
  rw [hg] at hdeg
  have hz := coeff_eq_zero_of_natDegree_lt (n := 2) (by omega :
    (C A * X ^ 2 + C B * X + C D).natDegree < 2)
  exact hA (by simpa [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X] using hz)

/-- On the four loci other than a = d the Nahm relation is not a component. -/
theorem bil_loci_no_component {a b d α c k0 k1 k2 k3 : ℚ} {g0 l0 : ℚ[X]} (ha : 0 < a)
    (hΔ : 0 < a * d - b ^ 2) (hα : α ≠ 0) (hc : c ≠ 0)
    (hg : g0 * C c = C (-(b * (k1 - k3 * d))) * X ^ 2 +
      C (k0 - k2 * d - a * (k1 - k3 * d) + b ^ 2 * k3) * X + C (a * b * k3 - b * k2))
    (h1 : g0 * l0 = C α *
      cub (a * (a - 1)) (b * (2 * a - 1 + b)) (b * (2 * d - 1 + b)) (d * (d - 1)) ^ 2)
    (hloc : (b = a ∧ d = a + 1 ∧ k0 = -1 ∧ k1 = -1 ∧ k2 = 1 ∧ k3 = 0) ∨
      (b = d ∧ a = d + 1 ∧ k0 = -1 ∧ k1 = 1 ∧ k2 = -1 ∧ k3 = 0) ∨
      (a = 1 ∧ b = -1 ∧ k0 = 0 ∧ k1 = 1 ∧ k2 = -1 ∧ k3 = 1) ∨
      (d = 1 ∧ b = -1 ∧ k0 = 0 ∧ k1 = -1 ∧ k2 = 1 ∧ k3 = 1)) : False := by
  rcases hloc with h | h | h | h <;> obtain ⟨hb', hd', rfl, rfl, rfl, rfl⟩ := h
  · subst b d
    apply loci_exclude hα hc hg h1 1 1 (a + 1) (a - 1) (t := a)
    · simp [cub, map_add, map_sub, map_mul, _root_.map_ofNat]
      ring
    all_goals intro he; nlinarith [sq_nonneg a]
  · subst b a
    apply loci_exclude hα hc hg h1 1 1 (d - 1) (d + 1) (t := d)
    · simp [cub, map_add, map_sub, map_mul, _root_.map_ofNat]
      ring
    all_goals intro he; nlinarith [sq_nonneg d]
  · subst a b
    apply loci_exclude hα hc hg h1 1 0 d (-2) (t := d - 1)
    · simp [cub, map_add, map_sub, map_mul, _root_.map_ofNat]
      ring
    all_goals intro he; nlinarith [sq_nonneg (d - 1)]
  · subst d b
    apply loci_exclude hα hc hg h1 0 1 (-2) a (t := a - 1)
    · simp [cub, map_add, map_sub, map_mul, _root_.map_ofNat]
      ring
    all_goals intro he; nlinarith [sq_nonneg (a - 1)]

/-- On the locus a = d the Nahm relation X = Y is not a component. -/
theorem bil_diag_no_component {a b d α c k0 k1 k2 k3 : ℚ} {g0 l0 p : ℚ[X]} (ha : 0 < a)
    (hΔ : 0 < a * d - b ^ 2) (hb : b ≠ 0) (had : a = d) (hα : α ≠ 0) (hc : c ≠ 0)
    (hk0 : k0 = 0) (hk1 : k1 = 1) (hk2 : k2 = -1) (hk3 : k3 = 0)
    (hg : g0 * C c = C (-(b * (k1 - k3 * d))) * X ^ 2 +
      C (k0 - k2 * d - a * (k1 - k3 * d) + b ^ 2 * k3) * X + C (a * b * k3 - b * k2))
    (h1 : g0 * l0 = C α *
      cub (a * (a - 1)) (b * (2 * a - 1 + b)) (b * (2 * d - 1 + b)) (d * (d - 1)) ^ 2)
    (hp : p = (C a + C b * X) * (C a + C b * X - 1))
    (cap : ∀ q : ℚ[X], Irreducible q → q ∣ g0 →
      ¬ q ∣ cub1 (b * (2 * a - 1 + b)) (b * (2 * d - 1 + b)) (d * (d - 1)) → q ∣ p) :
    False := by
  subst d k0 k1 k2 k3
  have root (x : ℚ) (hx : x ^ 2 = 1) : g0.eval x = 0 := by
    have he := congrArg (eval x) hg
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, hx] at he
    exact (mul_eq_zero.mp (show g0.eval x * c = 0 by linarith only [he])).resolve_right hc
  have he := congrArg (eval 1) h1
  rw [eval_mul, root 1 (by norm_num), zero_mul, eval_mul, eval_C, eval_pow] at he
  have hQ := (mul_eq_zero.mp he.symm).resolve_left hα
  rw [pow_eq_zero_iff (by decide : 2 ≠ 0)] at hQ
  simp only [cub, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at hQ
  have hs : (a + b) * (a + b - 1) = 0 := by linarith only [hQ]
  have hpos : 0 < (a + b) * (a - b) := by nlinarith only [hΔ]
  have hsum := (mul_eq_zero.mp hs).resolve_left (left_ne_zero_of_mul hpos.ne')
  have hb' : b = 1 - a := by linarith only [hsum]
  subst b
  have hm : a - 1 ≠ 0 := by intro e; apply hb; linarith
  have hdiv := cap (X - C (-1)) (irreducible_X_sub_C (-1))
    (dvd_iff_isRoot.mpr (root (-1) (by norm_num))) (by
      rw [dvd_iff_isRoot, IsRoot.def]
      simp only [cub1, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      intro hz
      apply mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℚ) ≠ 0) ha.ne') hm
      linarith only [hz])
  have hr := dvd_iff_isRoot.mp hdiv
  rw [IsRoot.def, hp, eval_mul] at hr
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one] at hr
  rcases mul_eq_zero.mp hr with h | h
  · nlinarith only [h, hΔ]
  · apply hb
    linarith only [h]

end NahmDR.D24
