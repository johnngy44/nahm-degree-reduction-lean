import NahmDR.StatementDefs

/-!
# Uniqueness of the Nahm point in `(0, 1)²`

For a positive-definite symmetric matrix `A = (a b; b d)`, the Nahm equations

  `1 - x = x^a y^b`,   `1 - y = x^b y^d`

have at most one solution in `(0, 1)²` (`nahm_point_unique`). This is the paper's "distinguished"
point, and the reason `Statement.lean` needs no separate uniqueness hypothesis (note B of
`docs/freeze_review.md`).

**Proof.** Take logarithms: with `u = log x`, `v = log y`, the equations say
`log(1 - x) = a u + b v` and `log(1 - y) = b u + d v`. For two solutions put `p = u - u'`,
`q = v - v'`. Then

  `a p² + 2b pq + d q² = p (log(1-x) - log(1-x')) + q (log(1-y) - log(1-y')) ≤ 0`,

because `log` is increasing and `t ↦ 1 - t` is decreasing, so each product is `≤ 0`. A positive
definite form is `≤ 0` only at `p = q = 0`.

Consequences used by Table 6: if the rows of `A` sum to one, the point is `(1/2, 1/2)` (row E1a.E1,
`RowE1.lean`); if `a = d`, the point lies on the diagonal `x = y` (`nahm_point_symm`, used for
family T).
-/

noncomputable section

namespace NahmDR

/-- The logarithm of a Nahm equation. -/
theorem log_nahm {a b x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (h : z = x ^ a * y ^ b) :
    Real.log z = a * Real.log x + b * Real.log y := by
  rw [h, Real.log_mul (Real.rpow_pos_of_pos hx a).ne' (Real.rpow_pos_of_pos hy b).ne',
    Real.log_rpow hx, Real.log_rpow hy]

/-- `log` is increasing and `t ↦ log (1 - t)` is decreasing on `(0, 1)`. -/
theorem log_sub_mul_log_one_sub_nonpos {x x' : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hx' : x' ∈ Set.Ioo (0 : ℝ) 1) :
    (Real.log x - Real.log x') * (Real.log (1 - x) - Real.log (1 - x')) ≤ 0 := by
  obtain ⟨h0, h1⟩ := hx
  obtain ⟨h0', h1'⟩ := hx'
  rcases le_total x x' with h | h
  · have e1 : Real.log x ≤ Real.log x' := Real.log_le_log h0 h
    have e2 : Real.log (1 - x') ≤ Real.log (1 - x) := Real.log_le_log (by linarith) (by linarith)
    nlinarith
  · have e1 : Real.log x' ≤ Real.log x := Real.log_le_log h0' h
    have e2 : Real.log (1 - x) ≤ Real.log (1 - x') := Real.log_le_log (by linarith) (by linarith)
    nlinarith

/-- A positive-definite binary quadratic form is `≤ 0` only at the origin. -/
theorem posdef_quad_eq_zero {a b d p q : ℝ} (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2)
    (h : a * p ^ 2 + 2 * b * p * q + d * q ^ 2 ≤ 0) : p = 0 ∧ q = 0 := by
  have h1 : (a * p + b * q) ^ 2 + (a * d - b ^ 2) * q ^ 2 ≤ 0 := by
    nlinarith [mul_nonneg ha.le (neg_nonneg.mpr h)]
  have hq2 : q ^ 2 ≤ 0 := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos hΔ hc, sq_nonneg (a * p + b * q)]
  have hq : q = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hq2 (sq_nonneg q))
  subst hq
  have hp2 : p ^ 2 ≤ 0 := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos ha hc]
  exact ⟨(pow_eq_zero_iff two_ne_zero).mp (le_antisymm hp2 (sq_nonneg p)), rfl⟩

/-- **Uniqueness of the Nahm point.** For positive-definite `A`, the Nahm equations have at most
one solution in `(0, 1)²`. -/
theorem nahm_point_unique {a b d : ℝ} (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) {x y x' y' : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hx' : x' ∈ Set.Ioo (0 : ℝ) 1) (hy' : y' ∈ Set.Ioo (0 : ℝ) 1)
    (h₁ : 1 - x = x ^ a * y ^ b) (h₂ : 1 - y = x ^ b * y ^ d)
    (h₁' : 1 - x' = x' ^ a * y' ^ b) (h₂' : 1 - y' = x' ^ b * y' ^ d) : x = x' ∧ y = y' := by
  have l1 := log_nahm hx.1 hy.1 h₁
  have l2 := log_nahm hx.1 hy.1 h₂
  have l1' := log_nahm hx'.1 hy'.1 h₁'
  have l2' := log_nahm hx'.1 hy'.1 h₂'
  have hs := log_sub_mul_log_one_sub_nonpos hx hx'
  have ht := log_sub_mul_log_one_sub_nonpos hy hy'
  rw [l1, l1'] at hs
  rw [l2, l2'] at ht
  have key : a * (Real.log x - Real.log x') ^ 2 +
      2 * b * (Real.log x - Real.log x') * (Real.log y - Real.log y') +
      d * (Real.log y - Real.log y') ^ 2 ≤ 0 := by
    nlinarith
  obtain ⟨hp, hq⟩ := posdef_quad_eq_zero ha hΔ key
  exact ⟨Real.log_injOn_pos (Set.mem_Ioi.mpr hx.1) (Set.mem_Ioi.mpr hx'.1) (sub_eq_zero.mp hp),
    Real.log_injOn_pos (Set.mem_Ioi.mpr hy.1) (Set.mem_Ioi.mpr hy'.1) (sub_eq_zero.mp hq)⟩

/-- For `a = d` the Nahm point lies on the diagonal: `(y, x)` is also a solution. -/
theorem nahm_point_symm {a b d : ℝ} (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) (had : a = d)
    {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (h₁ : 1 - x = x ^ a * y ^ b) (h₂ : 1 - y = x ^ b * y ^ d) : x = y := by
  subst had
  exact (nahm_point_unique ha hΔ hx hy hy hx h₁ h₂ (by rw [h₂]; ring) (by rw [h₁]; ring)).1

end NahmDR
