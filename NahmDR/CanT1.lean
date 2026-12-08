import NahmDR.InvI
import NahmDR.Thm221

/-!
# The move `I` on the Nahm equations (Section 19.1)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 19.1 for
the move `I : (A; x, y) ↦ (A⁻¹; 1 - x, 1 - y)`. `InvI` transports the coefficients; here:

* `nahm_I_raw`: with `N = αδ - β²`, `x^N = (1 - x)^{mδ} (1 - y)^{-mβ}` and
  `y^N = (1 - x)^{-mβ} (1 - y)^{mα}` (exactly, in any field);
* `nahm_I`: in a field with a real embedding, a denominator `D` of `A⁻¹` gives the Nahm equations
  of `A⁻¹` at `(1 - x, 1 - y)` with the denominator `2D` (the squares remove the signs; positive
  reals with equal nonzero powers are equal, `zpow_inj_sq`);
* `hessDet_I`: `D(A⁻¹; X⁻¹, Y⁻¹) = D(A; X, Y)/(Δ X Y)`, `Δ = ad - b²`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NahmDR.CanT

open NahmDR.InvI

/-! ## Powers of positive reals -/

theorem pow_lt_pow_of_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ n : ℕ, n ≠ 0 → a ^ n < b ^ n
  | 0, h => absurd rfl h
  | 1, _ => by simpa using hab
  | n + 2, _ => by
    have ih := pow_lt_pow_of_pos ha hab (n + 1) (by omega)
    have h1 : 0 < a ^ (n + 1) := pow_pos ha _
    have hb : 0 < b := lt_trans ha hab
    have e1 := mul_lt_mul_of_pos_right ih hb
    have e2 := mul_lt_mul_of_pos_left hab h1
    have f1 : a ^ (n + 2) = a ^ (n + 1) * a := pow_succ a (n + 1)
    have f2 : b ^ (n + 2) = b ^ (n + 1) * b := pow_succ b (n + 1)
    rw [f1, f2]
    linarith

theorem pow_inj_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : n ≠ 0)
    (h : a ^ n = b ^ n) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have := pow_lt_pow_of_pos ha hab n hn
    linarith
  · exact hab
  · have := pow_lt_pow_of_pos hb hab n hn
    linarith

variable {K : Type*} [Field K] [CharZero K]

/-- Squares of nonzero elements of a real field with equal nonzero powers are equal. -/
theorem zpow_inj_sq (ρ : K →+* ℝ) {u w : K} (hu : u ≠ 0) (hw : w ≠ 0) {N : ℤ} (hN : N ≠ 0)
    (h : (u ^ 2) ^ N = (w ^ 2) ^ N) : u ^ 2 = w ^ 2 := by
  have hu' : ρ u ≠ 0 := fun h0 => hu (ρ.injective (by rw [h0, map_zero]))
  have hw' : ρ w ≠ 0 := fun h0 => hw (ρ.injective (by rw [h0, map_zero]))
  have pu : 0 < ρ (u ^ 2) := by
    rw [map_pow]
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hu'))
  have pw : 0 < ρ (w ^ 2) := by
    rw [map_pow]
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hw'))
  have h' : ρ (u ^ 2) ^ N = ρ (w ^ 2) ^ N := by rw [← map_zpow₀, ← map_zpow₀, h]
  have hn : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  apply ρ.injective
  rcases Int.natAbs_eq N with e | e
  · rw [e, zpow_natCast, zpow_natCast] at h'
    exact pow_inj_pos pu pw hn h'
  · rw [e, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_inj] at h'
    exact pow_inj_pos pu pw hn h'

/-! ## The Nahm equations under `I` -/

theorem key1 {x y : K} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (α β δ : ℤ) :
    (x ^ α * y ^ β) ^ δ * (x ^ β * y ^ δ) ^ (-β) = x ^ (α * δ - β ^ 2) := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
    ← zpow_add₀ hx0, ← zpow_add₀ hy0]
  have e1 : α * δ + β * -β = α * δ - β ^ 2 := by ring
  have e2 : β * δ + δ * -β = 0 := by ring
  rw [e1, e2, zpow_zero, mul_one]

theorem key2 {x y : K} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (α β δ : ℤ) :
    (x ^ α * y ^ β) ^ (-β) * (x ^ β * y ^ δ) ^ α = y ^ (α * δ - β ^ 2) := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
    ← zpow_add₀ hx0, ← zpow_add₀ hy0]
  have e1 : α * -β + β * α = 0 := by ring
  have e2 : β * -β + δ * α = α * δ - β ^ 2 := by ring
  rw [e1, e2, zpow_zero, one_mul]

/-- **The raw equations of `A⁻¹`**: `x^N = (1 - x)^{mδ} (1 - y)^{-mβ}`,
`y^N = (1 - x)^{-mβ} (1 - y)^{mα}`, `N = αδ - β²`. -/
theorem nahm_I_raw {m : ℕ} {α β δ : ℤ} {x y : K} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ) :
    x ^ (α * δ - β ^ 2) = (1 - x) ^ ((m : ℤ) * δ) * (1 - y) ^ ((m : ℤ) * -β) ∧
      y ^ (α * δ - β ^ 2) = (1 - x) ^ ((m : ℤ) * -β) * (1 - y) ^ ((m : ℤ) * α) := by
  rw [zpow_mul, zpow_mul, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, E1, E2]
  exact ⟨(key1 hx0 hy0 α β δ).symm, (key2 hx0 hy0 α β δ).symm⟩

/-- `(a^k)² = a^{2k}`. -/
theorem sq_zpow (a : K) (k : ℤ) : (a ^ k) ^ 2 = a ^ (2 * k) := by
  rw [← zpow_natCast (a ^ k) 2, ← zpow_mul]
  congr 1
  push_cast
  ring

/-- **The Nahm equations of `A⁻¹` at `(1 - x, 1 - y)`** with the denominator `2D`, where
`N α' = mδD`, `N β' = -mβD`, `N δ' = mαD` (`N = αδ - β² ≠ 0`). -/
theorem nahm_I (ρ : K →+* ℝ) {m : ℕ} {α β δ : ℤ} {x y : K} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (h1x : (1 : K) - x ≠ 0) (h1y : (1 : K) - y ≠ 0)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hN : α * δ - β ^ 2 ≠ 0) {D : ℕ} {α' β' δ' : ℤ}
    (hα : (α * δ - β ^ 2) * α' = (m : ℤ) * δ * D)
    (hβ : (α * δ - β ^ 2) * β' = (m : ℤ) * -β * D)
    (hδ : (α * δ - β ^ 2) * δ' = (m : ℤ) * α * D) :
    (1 - (1 - x)) ^ (2 * D) = (1 - x) ^ (2 * α') * (1 - y) ^ (2 * β') ∧
      (1 - (1 - y)) ^ (2 * D) = (1 - x) ^ (2 * β') * (1 - y) ^ (2 * δ') := by
  obtain ⟨R1, R2⟩ := nahm_I_raw hx0 hy0 E1 E2
  set N := α * δ - β ^ 2 with hNd
  rw [sub_sub_cancel, sub_sub_cancel]
  -- the `N`-th power of the square of a `D`-th power
  have pN : ∀ z : K, ((z ^ D) ^ 2) ^ N = (z ^ N) ^ (2 * (D : ℤ)) := by
    intro z
    rw [← pow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    congr 1
    push_cast
    ring
  have pW : ∀ (u v : K) (k l : ℤ), ((u ^ k * v ^ l) ^ 2) ^ N =
      u ^ (k * 2 * N) * v ^ (l * 2 * N) := by
    intro u v k l
    rw [← zpow_natCast (u ^ k * v ^ l) 2, ← zpow_mul, mul_zpow, ← zpow_mul, ← zpow_mul]
    congr 2 <;> push_cast <;> ring
  have fin : ∀ (u v : K) (k l : ℤ), (u ^ k * v ^ l) ^ 2 = u ^ (2 * k) * v ^ (2 * l) := by
    intro u v k l
    rw [mul_pow, sq_zpow, sq_zpow]
  constructor
  · have hw : (1 - x) ^ α' * (1 - y) ^ β' ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ h1x) (zpow_ne_zero _ h1y)
    have e : ((x ^ D) ^ 2) ^ N = (((1 - x) ^ α' * (1 - y) ^ β') ^ 2) ^ N := by
      rw [pN, R1, pW, mul_zpow, ← zpow_mul, ← zpow_mul]
      congr 2
      · linear_combination (-2 : ℤ) * hα
      · linear_combination (-2 : ℤ) * hβ
    have h := zpow_inj_sq ρ (pow_ne_zero D hx0) hw hN e
    rw [← fin, ← h, ← pow_mul, mul_comm D 2]
  · have hw : (1 - x) ^ β' * (1 - y) ^ δ' ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ h1x) (zpow_ne_zero _ h1y)
    have e : ((y ^ D) ^ 2) ^ N = (((1 - x) ^ β' * (1 - y) ^ δ') ^ 2) ^ N := by
      rw [pN, R2, pW, mul_zpow, ← zpow_mul, ← zpow_mul]
      congr 2
      · linear_combination (-2 : ℤ) * hβ
      · linear_combination (-2 : ℤ) * hδ
    have h := zpow_inj_sq ρ (pow_ne_zero D hy0) hw hN e
    rw [← fin, ← h, ← pow_mul, mul_comm D 2]

/-! ## The determinant under `I` -/

/-- `D(A⁻¹; X⁻¹, Y⁻¹) = D(A; X, Y)/(Δ X Y)`. -/
theorem hessDet_I {a b d X Y : K} (hΔ : a * d - b ^ 2 ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) :
    hessDet (ia a b d) (ib a b d) (idd a b d) X⁻¹ Y⁻¹ =
      hessDet a b d X Y / ((a * d - b ^ 2) * X * Y) := by
  have hu : (a * d - b ^ 2) * (a * d - b ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hΔ
  have hp : X * X⁻¹ = 1 := mul_inv_cancel₀ hX
  have hq : Y * Y⁻¹ = 1 := mul_inv_cancel₀ hY
  unfold hessDet ia ib idd
  rw [div_eq_mul_inv _ ((a * d - b ^ 2) * X * Y), mul_inv, mul_inv]
  linear_combination ((a * d - b ^ 2)⁻¹ - X⁻¹ * Y⁻¹) * hu +
    (-a * (a * d - b ^ 2)⁻¹ * X⁻¹ - (a * d - b ^ 2)⁻¹) * hq +
    (-d * (a * d - b ^ 2)⁻¹ * Y⁻¹ - (a * d - b ^ 2)⁻¹ * Y * Y⁻¹) * hp

/-- `X' = x'/(1 - x')` for `x' = 1 - x` is `X⁻¹`. -/
theorem inv_point {x : K} : (1 - x) / (1 - (1 - x)) = (x / (1 - x))⁻¹ := by
  rw [sub_sub_cancel, inv_div]

end NahmDR.CanT
