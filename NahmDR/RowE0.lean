import NahmDR.StatementDefs
import NahmDR.LamOne

/-!
# Row E0 of Table 6: the small diagonal row (Proposition 8.1)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, version of
8 November 2026), Section 8 (p. 40). Built and checked on 15 November 2026 (no `sorry`). Table 6 records cap 3 for this row, coefficient order 1 in
practice (only `λ₁` is used), and no use of the degree-24 bound.

**Proposition 8.1.** If an original positive datum has `a = 1`, `b = 0` and `λ₁ = r ∈ ℚ`, then
`[K : ℚ] ≤ 3`.

**Proof, as formalized.** The first Nahm equation reads `1 - x = x`, so `x = 1/2`, `X = 1` and
`K = ℚ(Y)` with `Y = y/(1 - y)`. With `b = 0` the covariance is `diag(1/2, 1/(d + Y))`, and the
closed form of `λ₁` (`lam_one`, file `LamOne.lean`) becomes `ℓ(1, 1, B) + ℓ(d, Y, C)`. Clearing
denominators, `Y` is a root of the cubic

  `P(T) = 8(d + T)³ (λ₁(T) - r) = c₃T³ + c₂T² + c₁T + c₀`   (`e0Cubic`),

with `P(-d) = (5/3) d² (d - 1)²`. For `d ≠ 1` this is nonzero (`d > 0` from `Δ > 0`), so `P ≠ 0`
and `[ℚ(Y) : ℚ] ≤ 3`. For `d = 1` the second Nahm equation gives `y = 1/2`, so `Y = 1`.

The hypotheses are those of Theorem 2.2 (`Statement.lean`) with `a = 1`, `b = 0`; neither the
degree-24 bound nor `λ₂, …, λ₅` is used.
-/

noncomputable section

namespace NahmDR

/-! ## The cubic -/

def e0c3 (_d B _C r : ℚ) : ℚ := (4 * B ^ 2 + 1 - 16 * r) / 2

def e0c2 (d B C r : ℚ) : ℚ :=
  (36 * B ^ 2 * d + 24 * C ^ 2 + 24 * C * d - 24 * C + 6 * d ^ 2 - 144 * d * r - 3 * d + 4) / 6

def e0c1 (d B C r : ℚ) : ℚ :=
  d * (36 * B ^ 2 * d + 48 * C ^ 2 + 24 * C * d - 24 * C - 4 * d ^ 2 - 144 * d * r + 15 * d - 6) / 6

def e0c0 (d B C r : ℚ) : ℚ := d ^ 2 * (12 * B ^ 2 * d + 24 * C ^ 2 - 48 * d * r + d) / 6

/-- The cubic of Proposition 8.1: `8(d + T)³(ℓ(1, 1, B) + ℓ(d, T, C) - r)`, expanded. -/
def e0Cubic (d B C r : ℚ) : Polynomial ℚ :=
  Polynomial.C (e0c3 d B C r) * Polynomial.X ^ 3 + Polynomial.C (e0c2 d B C r) * Polynomial.X ^ 2 +
    Polynomial.C (e0c1 d B C r) * Polynomial.X + Polynomial.C (e0c0 d B C r)

theorem e0Cubic_natDegree_le (d B C r : ℚ) : (e0Cubic d B C r).natDegree ≤ 3 :=
  Polynomial.natDegree_cubic_le

/-- `P(-d) = (5/3) d² (d - 1)²`. -/
theorem e0Cubic_eval_neg (d B C r : ℚ) :
    (e0Cubic d B C r).eval (-d) = 5 / 3 * d ^ 2 * (d - 1) ^ 2 := by
  simp only [e0Cubic, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, e0c3, e0c2, e0c1, e0c0]
  ring

theorem e0Cubic_ne_zero (d B C r : ℚ) (hd0 : d ≠ 0) (hd1 : d ≠ 1) : e0Cubic d B C r ≠ 0 := by
  intro h
  have hev := e0Cubic_eval_neg d B C r
  rw [h, Polynomial.eval_zero] at hev
  have hne : (5 / 3 : ℚ) * d ^ 2 * (d - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd0)) (pow_ne_zero 2 (sub_ne_zero.mpr hd1))
  exact hne hev.symm

/-! ## `λ₁` at `a = 1`, `b = 0`, `X = 1` -/

/-- The covariance is `diag(1/2, 1/(d + Y))`. -/
theorem lamOne_E0 (d B C Y : ℝ) (hD : d + Y ≠ 0) :
    lam 1 0 d B C 1 Y 1 = lamOneFormula (1 / 2) 0 (1 / (d + Y)) B C 1 Y := by
  have hH : hessDet (1 : ℝ) 0 d 1 Y = 2 * (d + Y) := by unfold hessDet; ring
  have h2D : (2 : ℝ) * (d + Y) ≠ 0 := mul_ne_zero two_ne_zero hD
  have e1 : (d + Y) / (2 * (d + Y)) = 1 / 2 := by
    rw [div_eq_div_iff h2D two_ne_zero]; ring
  have e2 : -(0 : ℝ) / (2 * (d + Y)) = 0 := by simp
  have e3 : ((1 : ℝ) + 1) / (2 * (d + Y)) = 1 / (d + Y) := by
    rw [div_eq_div_iff h2D hD]; ring
  rw [lam_one, hH, e1, e2, e3]

/-- Clearing the denominators of `λ₁ - r` gives the cubic. -/
theorem e0_identity (d B C r Y : ℝ) (hD : d + Y ≠ 0) :
    8 * (d + Y) ^ 3 * (lamOneFormula (1 / 2) 0 (1 / (d + Y)) B C 1 Y - r) =
      (4 * B ^ 2 + 1 - 16 * r) / 2 * Y ^ 3 +
      (36 * B ^ 2 * d + 24 * C ^ 2 + 24 * C * d - 24 * C + 6 * d ^ 2 - 144 * d * r - 3 * d + 4) / 6
        * Y ^ 2 +
      d * (36 * B ^ 2 * d + 48 * C ^ 2 + 24 * C * d - 24 * C - 4 * d ^ 2 - 144 * d * r + 15 * d - 6)
        / 6 * Y +
      d ^ 2 * (12 * B ^ 2 * d + 24 * C ^ 2 - 48 * d * r + d) / 6 := by
  simp only [lamOneFormula]
  field_simp
  ring

theorem aeval_e0Cubic (d B C r : ℚ) (Y : ℝ) (hD : (d : ℝ) + Y ≠ 0) :
    Polynomial.aeval Y (e0Cubic d B C r) =
      8 * ((d : ℝ) + Y) ^ 3 * (lamOneFormula (1 / 2) 0 (1 / ((d : ℝ) + Y)) B C 1 Y - r) := by
  rw [e0_identity (d : ℝ) B C r Y hD]
  simp only [e0Cubic, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    eq_ratCast, e0c3, e0c2, e0c1, e0c0]
  push_cast
  ring

/-! ## From a root to the degree -/

/-- A root of a nonzero rational polynomial of degree at most `n` generates a field of degree at
most `n`. -/
theorem finrank_adjoin_le_of_root {Y : ℝ} {p : Polynomial ℚ} {n : ℕ} (hp : p ≠ 0)
    (hdeg : p.natDegree ≤ n) (hY : Polynomial.aeval Y p = 0) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({Y} : Set ℝ)) ≤ n := by
  have halg : IsAlgebraic ℚ Y := ⟨p, hp, hY⟩
  have hint : IsIntegral ℚ Y := halg.isIntegral
  rw [IntermediateField.adjoin.finrank hint]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ Y hY) hp).trans hdeg

/-- With `x = 1/2`, the joint field is `ℚ(Y)` for `Y = y/(1 - y)`. -/
theorem jointField_eq_adjoin_Y (x y : ℝ) (hy1 : (1 : ℝ) - y ≠ 0) (hx : x = 1 / 2) :
    jointField x y = IntermediateField.adjoin ℚ ({y / (1 - y)} : Set ℝ) := by
  have hYmem : y / (1 - y) ∈ IntermediateField.adjoin ℚ ({y / (1 - y)} : Set ℝ) :=
    IntermediateField.subset_adjoin ℚ ({y / (1 - y)} : Set ℝ) (Set.mem_singleton _)
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz
    · -- `x = 1/2` is rational.
      rw [hz, hx]
      have h12 : (1 / 2 : ℝ) = algebraMap ℚ ℝ (1 / 2) := by simp
      rw [h12]
      exact IntermediateField.algebraMap_mem _ _
    · -- `y = Y / (1 + Y)`.
      rw [hz]
      have hmem := div_mem hYmem (add_mem (one_mem _) hYmem)
      have hy' : y / (1 - y) / (1 + y / (1 - y)) = y := by
        first
        | (field_simp; done)
        | (field_simp; ring)
      rwa [hy'] at hmem
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    have hyK : y ∈ jointField x y :=
      IntermediateField.subset_adjoin ℚ ({x, y} : Set ℝ) (by simp)
    exact div_mem hyK (sub_mem (one_mem _) hyK)

/-! ## Row E0 -/

/-- **Proposition 8.1 (row E0).** The hypotheses of Theorem 2.2 with `a = 1`, `b = 0`, using only
`λ₁ ∈ ℚ`, give `[K : ℚ] ≤ 3`. -/
theorem row_E0 (a b d B C : ℚ) (ha1 : a = 1) (hb0 : b = 0) (hΔ : 0 < a * d - b ^ 2)
    (x y : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hN₁ : 1 - x = x ^ (a : ℝ) * y ^ (b : ℝ)) (hN₂ : 1 - y = x ^ (b : ℝ) * y ^ (d : ℝ))
    (hlam₁ : ∃ r : ℚ, lamAt a b d B C x y 1 = (r : ℝ)) :
    Module.finrank ℚ (jointField x y) ≤ 3 := by
  subst ha1
  subst hb0
  have hd : 0 < d := by simpa using hΔ
  obtain ⟨r, hr⟩ := hlam₁
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  have hx2 : x = 1 / 2 := by
    rw [Rat.cast_one, Rat.cast_zero, Real.rpow_one, Real.rpow_zero, mul_one] at hN₁
    linarith
  have h1y : (1 : ℝ) - y ≠ 0 := (sub_pos.mpr hy1).ne'
  have hY0 : 0 < y / (1 - y) := div_pos hy0 (sub_pos.mpr hy1)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hD : (d : ℝ) + y / (1 - y) ≠ 0 := (add_pos hdR hY0).ne'
  rw [jointField_eq_adjoin_Y x y h1y hx2]
  by_cases hd1 : d = 1
  · -- `d = 1`: the second equation gives `y = 1/2`, so `Y = 1`.
    subst hd1
    have hy2 : y = 1 / 2 := by
      rw [Rat.cast_zero, Rat.cast_one, Real.rpow_zero, Real.rpow_one, one_mul] at hN₂
      linarith
    apply finrank_adjoin_le_of_root (p := Polynomial.X - Polynomial.C 1)
      (Polynomial.X_sub_C_ne_zero 1)
    · rw [Polynomial.natDegree_X_sub_C]; norm_num
    · rw [hy2]; norm_num [Polynomial.aeval_X, Polynomial.aeval_C]
  · apply finrank_adjoin_le_of_root (e0Cubic_ne_zero d B C r hd.ne' hd1) (e0Cubic_natDegree_le d B C r)
    rw [aeval_e0Cubic d B C r _ hD]
    have hX1 : x / (1 - x) = 1 := by rw [hx2]; norm_num
    unfold lamAt at hr
    rw [Rat.cast_one, Rat.cast_zero, hX1, lamOne_E0 _ _ _ _ hD] at hr
    rw [hr, sub_self, mul_zero]

end NahmDR
