import NahmDR.EntryVal
import NahmDR.Rep14Move
import NahmDR.CanT2

/-!
# Entry (Section 19.1): the datum and its exact transport

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 19.1 and
Proposition 19.1. A datum is a rational matrix `(a b; b d)`, rational shifts `B, C`, a rational
scalar `r` and a point `(x, y)` of a field `K = ℚ(x, y)` with a real embedding `ρ`, such that

* the signed Nahm equations hold in the form `R(A) ℓ = 0`, `ℓ = (log |x|, log |1 - x|, log |y|,
  log |1 - y|)` at `ρ` (fields `L1`, `L2`);
* `D ≠ 0`, `λ₁ = r`, `λ₂ = λ₃ = λ₄ = λ₅ = 0`.

This form does not depend on a common denominator of the matrix and is preserved by the moves
`S`, `J`, `T₁` (for `a ≠ 0`) and `I` (for `a ≠ 0`, `Δ ≠ 0`) without any sign condition on the
transformed point.

* `real_mon`, `mon_eq`: a relation `p log |u| = q log |v| + r log |w|` gives the monomial equation
  `u^{2p} = v^{2q} w^{2r}` in `K` ("twice a common denominator").
* `EData`: the datum. `EData.nahm`: the signed equations `(1 - x)^{2m} = x^{2α} y^{2β}`,
  `(1 - y)^{2m} = x^{2β} y^{2δ}` for every denominator `m`.
* `EData.swap`, `EData.refl`, `EData.t1`, `EData.inv`: the moves `S`, `J`, `T₁`, `I`
  (`lam_swap`, `lam_reflect`, `T1.lam_T1`, `InvI.lam_I`).
* `U4`: the four global units `X, 1 + X, Y, 1 + Y`, and their transport.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NahmDR.Entry

open NahmDR.InvI

/-! ## Monomial equations from logarithms -/

/-- For nonzero real numbers, `p log |A| = q log |B| + r log |C|` gives
`A^{2p} = B^{2q} C^{2r}`. -/
theorem real_mon {A B C : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) {p q r : ℤ}
    (h : (p : ℝ) * Real.log A = (q : ℝ) * Real.log B + (r : ℝ) * Real.log C) :
    A ^ (2 * p) = B ^ (2 * q) * C ^ (2 * r) := by
  have hAp : A ^ p ≠ 0 := zpow_ne_zero p hA
  have hBq : B ^ q ≠ 0 := zpow_ne_zero q hB
  have hCr : C ^ r ≠ 0 := zpow_ne_zero r hC
  have pA : 0 < (A ^ p) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hAp))
  have pB : 0 < (B ^ q) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hBq))
  have pC : 0 < (C ^ r) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hCr))
  rw [← CanT.sq_zpow, ← CanT.sq_zpow, ← CanT.sq_zpow]
  have hl : Real.log ((A ^ p) ^ 2) = Real.log ((B ^ q) ^ 2 * (C ^ r) ^ 2) := by
    rw [Real.log_mul pB.ne' pC.ne', Real.log_pow, Real.log_pow, Real.log_pow, Real.log_zpow,
      Real.log_zpow, Real.log_zpow]
    push_cast
    linear_combination (2 : ℝ) * h
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr pA) (Set.mem_Ioi.mpr (mul_pos pB pC)) hl

variable {K : Type*} [Field K] [CharZero K]

/-- `log |ρ(z)|`. -/
def lg (ρ : K →+* ℝ) (z : K) : ℝ := Real.log (ρ z)

theorem lg_mul (ρ : K →+* ℝ) {z w : K} (hz : z ≠ 0) (hw : w ≠ 0) :
    lg ρ (z * w) = lg ρ z + lg ρ w := by
  unfold lg
  rw [map_mul, Real.log_mul ((map_ne_zero ρ).mpr hz) ((map_ne_zero ρ).mpr hw)]

theorem lg_inv (ρ : K →+* ℝ) (z : K) : lg ρ z⁻¹ = -lg ρ z := by
  unfold lg
  rw [map_inv₀, Real.log_inv]

theorem lg_neg (ρ : K →+* ℝ) (z : K) : lg ρ (-z) = lg ρ z := by
  unfold lg
  rw [map_neg, Real.log_neg_eq_log]

/-- A relation between the logarithms of three nonzero elements gives a monomial equation with
even exponents. -/
theorem mon_eq (ρ : K →+* ℝ) {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) {p q r : ℤ}
    (h : (p : ℝ) * lg ρ u = (q : ℝ) * lg ρ v + (r : ℝ) * lg ρ w) :
    u ^ (2 * p) = v ^ (2 * q) * w ^ (2 * r) := by
  apply ρ.injective
  rw [map_mul, map_zpow₀, map_zpow₀, map_zpow₀]
  exact real_mon ((map_ne_zero ρ).mpr hu) ((map_ne_zero ρ).mpr hv) ((map_ne_zero ρ).mpr hw) h

/-! ## The datum -/

/-- **A datum** (Section 19.1): the matrix `(a b; b d)`, the shifts `B, C`, the scalar `r`, and
a point `(x, y)` generating `K`, with the signed Nahm equations at the real embedding `ρ`,
`D ≠ 0`, `λ₁ = r` and `λ₂ = … = λ₅ = 0`. -/
structure EData (ρ : K →+* ℝ) (a b d B C r : ℚ) (x y : K) : Prop where
  hx0 : x ≠ 0
  hy0 : y ≠ 0
  hx1 : x ≠ 1
  hy1 : y ≠ 1
  hgen : Algebra.adjoin ℚ {x, y} = ⊤
  L1 : lg ρ (1 - x) = (a : ℝ) * lg ρ x + (b : ℝ) * lg ρ y
  L2 : lg ρ (1 - y) = (b : ℝ) * lg ρ x + (d : ℝ) * lg ρ y
  hD : hessDet (a : K) (b : K) (d : K) (x / (1 - x)) (y / (1 - y)) ≠ 0
  hl1 : lam (a : K) (b : K) (d : K) (B : K) (C : K) (x / (1 - x)) (y / (1 - y)) 1 = (r : K)
  hl : ∀ j ∈ [2, 3, 4, 5],
    lam (a : K) (b : K) (d : K) (B : K) (C : K) (x / (1 - x)) (y / (1 - y)) j = 0

namespace EData

variable {ρ : K →+* ℝ} {a b d B C r : ℚ} {x y : K}

/-- **The signed Nahm equations** with twice a denominator `m`: `a m = α`, `b m = β`,
`d m = δ`. -/
theorem nahm (E : EData ρ a b d B C r x y) {m : ℕ} {α β δ : ℤ} (ha : a * m = α)
    (hb : b * m = β) (hd : d * m = δ) :
    (1 - x) ^ (2 * m) = x ^ (2 * α) * y ^ (2 * β) ∧
      (1 - y) ^ (2 * m) = x ^ (2 * β) * y ^ (2 * δ) := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr E.hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr E.hy1.symm
  have haR : (a : ℝ) * (m : ℝ) = (α : ℝ) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) ha
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hbR : (b : ℝ) * (m : ℝ) = (β : ℝ) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) hb
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hdR : (d : ℝ) * (m : ℝ) = (δ : ℝ) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) hd
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have e1 : (((m : ℕ) : ℤ) : ℝ) * lg ρ (1 - x) = (α : ℝ) * lg ρ x + (β : ℝ) * lg ρ y := by
    rw [Int.cast_natCast]
    linear_combination (m : ℝ) * E.L1 + (lg ρ x) * haR + (lg ρ y) * hbR
  have e2 : (((m : ℕ) : ℤ) : ℝ) * lg ρ (1 - y) = (β : ℝ) * lg ρ x + (δ : ℝ) * lg ρ y := by
    rw [Int.cast_natCast]
    linear_combination (m : ℝ) * E.L2 + (lg ρ x) * hbR + (lg ρ y) * hdR
  have k1 := mon_eq ρ h1x E.hx0 E.hy0 e1
  have k2 := mon_eq ρ h1y E.hx0 E.hy0 e2
  refine ⟨?_, ?_⟩
  · rw [← zpow_natCast (1 - x) (2 * m), Nat.cast_mul, Nat.cast_ofNat]
    exact k1
  · rw [← zpow_natCast (1 - y) (2 * m), Nat.cast_mul, Nat.cast_ofNat]
    exact k2

/-! ## The exchange `S` -/

/-- **`S`**: the coordinates exchanged. -/
theorem swap (E : EData ρ a b d B C r x y) : EData ρ d b a C B r y x where
  hx0 := E.hy0
  hy0 := E.hx0
  hx1 := E.hy1
  hy1 := E.hx1
  hgen := by
    rw [Set.pair_comm]
    exact E.hgen
  L1 := by
    rw [E.L2]
    ring
  L2 := by
    rw [E.L1]
    ring
  hD := by
    rw [Asm24.hessDet_swap]
    exact E.hD
  hl1 := by
    rw [lam_swap]
    exact E.hl1
  hl := fun j hj => by
    rw [lam_swap]
    exact E.hl j hj

/-! ## The reflection `J` -/

/-- **`J`**: `(x, y) ↦ (1/x, 1/y)`, `A ↦ 1 - A`, `(B, C) ↦ (1/2 - B, 1/2 - C)`,
`r ↦ 1/6 - r`. -/
theorem refl [FiniteDimensional ℚ K] (E : EData ρ a b d B C r x y) :
    EData ρ (1 - a) (-b) (1 - d) (1 / 2 - B) (1 / 2 - C) (1 / 6 - r) x⁻¹ y⁻¹ := by
  have eX : x⁻¹ / (1 - x⁻¹) = -1 - x / (1 - x) := Asm24.refl_point E.hx0 E.hx1
  have eY : y⁻¹ / (1 - y⁻¹) = -1 - y / (1 - y) := Asm24.refl_point E.hy0 E.hy1
  have c1 : ((1 - a : ℚ) : K) = 1 - (a : K) := by rw [Rat.cast_sub, Rat.cast_one]
  have c2 : ((-b : ℚ) : K) = -(b : K) := Rat.cast_neg b
  have c3 : ((1 - d : ℚ) : K) = 1 - (d : K) := by rw [Rat.cast_sub, Rat.cast_one]
  have c4 : ((1 / 2 - B : ℚ) : K) = 1 / 2 - (B : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have c5 : ((1 / 2 - C : ℚ) : K) = 1 / 2 - (C : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have c6 : ((1 / 6 - r : ℚ) : K) = 1 / 6 - (r : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr E.hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr E.hy1.symm
  -- the logarithms of the reflected letters
  have ex1 : lg ρ (1 - x⁻¹) = lg ρ (1 - x) - lg ρ x := by
    have h0 : 1 - x⁻¹ = -((1 - x) * x⁻¹) := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ E.hx0, neg_sub]
    have h1 : lg ρ (1 - x⁻¹) = lg ρ (1 - x) + -lg ρ x := by
      rw [h0, lg_neg, lg_mul ρ h1x (inv_ne_zero E.hx0), lg_inv]
    exact h1.trans (sub_eq_add_neg _ _).symm
  have ey1 : lg ρ (1 - y⁻¹) = lg ρ (1 - y) - lg ρ y := by
    have h0 : 1 - y⁻¹ = -((1 - y) * y⁻¹) := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ E.hy0, neg_sub]
    have h1 : lg ρ (1 - y⁻¹) = lg ρ (1 - y) + -lg ρ y := by
      rw [h0, lg_neg, lg_mul ρ h1y (inv_ne_zero E.hy0), lg_inv]
    exact h1.trans (sub_eq_add_neg _ _).symm
  refine ⟨inv_ne_zero E.hx0, inv_ne_zero E.hy0, fun h => E.hx1 (inv_eq_one.mp h),
    fun h => E.hy1 (inv_eq_one.mp h), Asm24.adjoin_inv E.hgen, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ex1, lg_inv, lg_inv, E.L1]
    push_cast
    ring
  · rw [ey1, lg_inv, lg_inv, E.L2]
    push_cast
    ring
  · rw [eX, eY, c1, c2, c3, Asm24.hessDet_reflect]
    exact E.hD
  · rw [eX, eY, c1, c2, c3, c4, c5, c6, lam_reflect_one, E.hl1]
  · intro j hj
    have hj1 : j ≠ 1 := by
      intro h
      rw [h] at hj
      exact absurd hj (by decide)
    rw [eX, eY, c1, c2, c3, c4, c5, lam_reflect_ne_one hj1, E.hl j hj, mul_zero]

/-! ## The move `T₁` -/

/-- **`T₁`** (for `a ≠ 0`): `x ↦ 1/(1 - x)`, `y ↦ y`; `a ↦ (a - 1)/a`, `b ↦ -b/a`,
`d ↦ (ad - b²)/a`, `B ↦ 1/2 - B/a`, `C ↦ C - bB/a`, `r ↦ r - B²/(2a) + 1/24`. -/
theorem t1 [FiniteDimensional ℚ K] (E : EData ρ a b d B C r x y) (ha0 : a ≠ 0) :
    EData ρ ((a - 1) / a) (-b / a) ((a * d - b ^ 2) / a) (1 / 2 - B / a) (C - b * B / a)
      (r - B ^ 2 / (2 * a) + 1 / 24) (1 - x)⁻¹ y := by
  have haK : (a : K) ≠ 0 := Rat.cast_ne_zero.mpr ha0
  have haR : (a : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ha0
  -- the moved point
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr E.hx1.symm
  have hX0 : x / (1 - x) ≠ 0 := div_ne_zero E.hx0 h1x
  have hpJ : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ h1x
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ E.hx0
  have e1x : 1 - (1 - x)⁻¹ = -(x * (1 - x)⁻¹) := by linear_combination -hpJ
  have hden : 1 - (1 - x)⁻¹ ≠ 0 := by
    rw [e1x]
    exact neg_ne_zero.mpr (mul_ne_zero E.hx0 (inv_ne_zero h1x))
  have eX : (1 - x)⁻¹ / (1 - (1 - x)⁻¹) = T1.tX (x / (1 - x)) := by
    have e2 : T1.tX (x / (1 - x)) = -x⁻¹ := by
      rw [T1.tX, inv_div, div_eq_mul_inv]
      linear_combination hxx
    rw [e2, div_eq_iff hden]
    linear_combination (-x⁻¹) * hpJ + (-(1 - x)⁻¹) * hxx
  -- the casts
  have c1 : (((a - 1) / a : ℚ) : K) = T1.ta (a : K) := by
    rw [T1.ta, Rat.cast_div, Rat.cast_sub, Rat.cast_one]
  have c2 : ((-b / a : ℚ) : K) = T1.tb (a : K) (b : K) := by
    rw [T1.tb, Rat.cast_div, Rat.cast_neg]
  have c3 : (((a * d - b ^ 2) / a : ℚ) : K) = T1.td (a : K) (b : K) (d : K) := by
    rw [T1.td, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow]
  have c4 : ((1 / 2 - B / a : ℚ) : K) = T1.tB (a : K) (B : K) := by
    rw [T1.tB, Rat.cast_sub, Rat.cast_div, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have c5 : ((C - b * B / a : ℚ) : K) = T1.tC (a : K) (b : K) (B : K) (C : K) := by
    rw [T1.tC, Rat.cast_sub, Rat.cast_div, Rat.cast_mul]
  have c6 : ((r - B ^ 2 / (2 * a) + 1 / 24 : ℚ) : K) =
      (r : K) - (B : K) ^ 2 / (2 * (a : K)) + 1 / 24 := by
    push_cast
    ring
  -- the logarithms of the moved letters
  have ex : lg ρ (1 - x)⁻¹ = -lg ρ (1 - x) := lg_inv ρ _
  have e1 : lg ρ (1 - (1 - x)⁻¹) = lg ρ x - lg ρ (1 - x) := by
    have h1 : lg ρ (1 - (1 - x)⁻¹) = lg ρ x + -lg ρ (1 - x) := by
      rw [e1x, lg_neg, lg_mul ρ E.hx0 (inv_ne_zero h1x), lg_inv]
    exact h1.trans (sub_eq_add_neg _ _).symm
  have hai : (a : ℝ) * (a : ℝ)⁻¹ = 1 := mul_inv_cancel₀ haR
  have r1 : (((a - 1) / a : ℚ) : ℝ) = ((a : ℝ) - 1) * (a : ℝ)⁻¹ := by
    rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one, div_eq_mul_inv]
  have r2 : ((-b / a : ℚ) : ℝ) = -(b : ℝ) * (a : ℝ)⁻¹ := by
    rw [Rat.cast_div, Rat.cast_neg, div_eq_mul_inv]
  have r3 : (((a * d - b ^ 2) / a : ℚ) : ℝ) =
      ((a : ℝ) * (d : ℝ) - (b : ℝ) ^ 2) * (a : ℝ)⁻¹ := by
    rw [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, div_eq_mul_inv]
  refine ⟨inv_ne_zero h1x, E.hy0, fun h => E.hx0 (sub_eq_self.mp (inv_eq_one.mp h)), E.hy1,
    Sec16.T163.adjoin_t1 E.hgen, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, ex, r1, r2]
    linear_combination (-(a : ℝ)⁻¹) * E.L1 + (lg ρ (1 - x) - lg ρ x) * hai
  · rw [ex, r2, r3]
    linear_combination E.L2 + (-(b : ℝ) * (a : ℝ)⁻¹) * E.L1 -
      ((d : ℝ) * lg ρ y + (b : ℝ) * lg ρ x) * hai
  · rw [eX, c1, c2, c3]
    exact T1.hessDet_T1_ne haK hX0 E.hD
  · rw [eX, c1, c2, c3, c4, c5, T1.lam_T1_one haK hX0 E.hD, E.hl1, c6]
  · intro j hj
    have hj' : 2 ≤ j ∧ j ≤ 5 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      omega
    rw [eX, c1, c2, c3, c4, c5, T1.lam_T1 haK hX0 E.hD hj'.1 hj'.2, E.hl j hj]

/-! ## The inversion `I` -/

/-- **`I`** (for `a ≠ 0`, `Δ ≠ 0`): `(x, y) ↦ (1 - x, 1 - y)`, `A ↦ A⁻¹`, `β ↦ A⁻¹β`,
`r ↦ 1/12 + ½ βᵗA⁻¹β - r`. -/
theorem inv (E : EData ρ a b d B C r x y) (ha0 : a ≠ 0) (hΔ : a * d - b ^ 2 ≠ 0) :
    EData ρ (d / (a * d - b ^ 2)) (-b / (a * d - b ^ 2)) (a / (a * d - b ^ 2))
      ((d * B - b * C) / (a * d - b ^ 2)) ((a * C - b * B) / (a * d - b ^ 2))
      (1 / 12 + (d * B ^ 2 - 2 * b * B * C + a * C ^ 2) / (2 * (a * d - b ^ 2)) - r)
      (1 - x) (1 - y) := by
  have haK : (a : K) ≠ 0 := Rat.cast_ne_zero.mpr ha0
  have hΔK : (a : K) * (d : K) - (b : K) ^ 2 ≠ 0 := by
    intro h0
    apply hΔ
    have h1 : ((a * d - b ^ 2 : ℚ) : K) = ((0 : ℚ) : K) := by
      push_cast
      exact h0
    exact Rat.cast_injective h1
  have hΔR : (a : ℝ) * (d : ℝ) - (b : ℝ) ^ 2 ≠ 0 := by
    intro h0
    apply hΔ
    have h1 : ((a * d - b ^ 2 : ℚ) : ℝ) = ((0 : ℚ) : ℝ) := by
      push_cast
      exact h0
    exact Rat.cast_injective h1
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr E.hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr E.hy1.symm
  have hX0 : x / (1 - x) ≠ 0 := div_ne_zero E.hx0 h1x
  have hY0 : y / (1 - y) ≠ 0 := div_ne_zero E.hy0 h1y
  have pX : (1 - x) / (1 - (1 - x)) = (x / (1 - x))⁻¹ := CanT.inv_point
  have pY : (1 - y) / (1 - (1 - y)) = (y / (1 - y))⁻¹ := CanT.inv_point
  -- the casts
  have c1 : ((d / (a * d - b ^ 2) : ℚ) : K) = ia (a : K) (b : K) (d : K) := by
    rw [ia, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow]
  have c2 : ((-b / (a * d - b ^ 2) : ℚ) : K) = ib (a : K) (b : K) (d : K) := by
    rw [ib, Rat.cast_div, Rat.cast_neg, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow]
  have c3 : ((a / (a * d - b ^ 2) : ℚ) : K) = idd (a : K) (b : K) (d : K) := by
    rw [idd, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow]
  have c4 : (((d * B - b * C) / (a * d - b ^ 2) : ℚ) : K) =
      iB (a : K) (b : K) (d : K) (B : K) (C : K) := by
    rw [iB]
    push_cast
    ring
  have c5 : (((a * C - b * B) / (a * d - b ^ 2) : ℚ) : K) =
      iC (a : K) (b : K) (d : K) (B : K) (C : K) := by
    rw [iC]
    push_cast
    ring
  have c6 : ((1 / 12 + (d * B ^ 2 - 2 * b * B * C + a * C ^ 2) / (2 * (a * d - b ^ 2)) - r : ℚ) :
      K) = 1 / 12 + ((d : K) * (B : K) ^ 2 - 2 * (b : K) * (B : K) * (C : K) +
        (a : K) * (C : K) ^ 2) / (2 * ((a : K) * (d : K) - (b : K) ^ 2)) - (r : K) := by
    push_cast
    ring
  -- the logarithms
  have hDi : ((a : ℝ) * (d : ℝ) - (b : ℝ) ^ 2) * ((a : ℝ) * (d : ℝ) - (b : ℝ) ^ 2)⁻¹ = 1 :=
    mul_inv_cancel₀ hΔR
  have r1 : ((d / (a * d - b ^ 2) : ℚ) : ℝ) =
      (d : ℝ) * ((a : ℝ) * (d : ℝ) - (b : ℝ) ^ 2)⁻¹ := by
    rw [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, div_eq_mul_inv]
  have r2 : ((-b / (a * d - b ^ 2) : ℚ) : ℝ) =
      -(b : ℝ) * ((a : ℝ) * (d : ℝ) - (b : ℝ) ^ 2)⁻¹ := by
    rw [Rat.cast_div, Rat.cast_neg, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, div_eq_mul_inv]
  have r3 : ((a / (a * d - b ^ 2) : ℚ) : ℝ) =
      (a : ℝ) * ((a : ℝ) * (d : ℝ) - (b : ℝ) ^ 2)⁻¹ := by
    rw [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, div_eq_mul_inv]
  refine ⟨h1x, h1y, fun h => E.hx0 (sub_eq_self.mp h), fun h => E.hy0 (sub_eq_self.mp h),
    CanT.adjoin_one_sub E.hgen, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sub_sub_cancel, r1, r2]
    linear_combination (-(d : ℝ) * ((a : ℝ) * (d : ℝ) - (b : ℝ) ^ 2)⁻¹) * E.L1 +
      ((b : ℝ) * ((a : ℝ) * (d : ℝ) - (b : ℝ) ^ 2)⁻¹) * E.L2 - (lg ρ x) * hDi
  · rw [sub_sub_cancel, r2, r3]
    linear_combination ((b : ℝ) * ((a : ℝ) * (d : ℝ) - (b : ℝ) ^ 2)⁻¹) * E.L1 +
      (-(a : ℝ) * ((a : ℝ) * (d : ℝ) - (b : ℝ) ^ 2)⁻¹) * E.L2 - (lg ρ y) * hDi
  · rw [pX, pY, c1, c2, c3, CanT.hessDet_I hΔK hX0 hY0]
    exact div_ne_zero E.hD (mul_ne_zero (mul_ne_zero hΔK hX0) hY0)
  · rw [pX, pY, c1, c2, c3, c4, c5, lam_I_one haK hΔK hX0 hY0 E.hD, E.hl1, c6]
  · intro j hj
    have hj' : 2 ≤ j ∧ j ≤ 5 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      omega
    rw [pX, pY, c1, c2, c3, c4, c5, lam_I haK hΔK hX0 hY0 E.hD hj'.1 hj'.2, E.hl j hj, mul_zero]

end EData

/-! ## The four global units -/

/-- The four letters `X, 1 + X, Y, 1 + Y` are global units. -/
structure U4 (x y : K) : Prop where
  gX : Thm221.IsGlobalUnit (x / (1 - x))
  gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x))
  gY : Thm221.IsGlobalUnit (y / (1 - y))
  gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y))

namespace U4

variable {x y : K}

theorem swap (U : U4 x y) : U4 y x := ⟨U.gY, U.gY1, U.gX, U.gX1⟩

/-- `J`: `X' = -(1 + X)`, `1 + X' = -X`. -/
theorem refl (U : U4 x y) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    U4 x⁻¹ y⁻¹ := by
  have eX : x⁻¹ / (1 - x⁻¹) = -1 - x / (1 - x) := Asm24.refl_point hx0 hx1
  have eY : y⁻¹ / (1 - y⁻¹) = -1 - y / (1 - y) := Asm24.refl_point hy0 hy1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eX, show (-1 : K) - x / (1 - x) = -(1 + x / (1 - x)) by ring]
    exact Rep14.gu_neg U.gX1
  · rw [eX, show (1 : K) + (-1 - x / (1 - x)) = -(x / (1 - x)) by ring]
    exact Rep14.gu_neg U.gX
  · rw [eY, show (-1 : K) - y / (1 - y) = -(1 + y / (1 - y)) by ring]
    exact Rep14.gu_neg U.gY1
  · rw [eY, show (1 : K) + (-1 - y / (1 - y)) = -(y / (1 - y)) by ring]
    exact Rep14.gu_neg U.gY

/-- `T₁`: `X' = -(1 + X)/X`, `1 + X' = -1/X`. -/
theorem t1 (U : U4 x y) (hx0 : x ≠ 0) (hx1 : x ≠ 1) : U4 (1 - x)⁻¹ y := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hpJ : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ h1x
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
  have e1x : 1 - (1 - x)⁻¹ = -(x * (1 - x)⁻¹) := by linear_combination -hpJ
  have hden : 1 - (1 - x)⁻¹ ≠ 0 := by
    rw [e1x]
    exact neg_ne_zero.mpr (mul_ne_zero hx0 (inv_ne_zero h1x))
  have hA : x / (1 - x) = x * (1 - x)⁻¹ := div_eq_mul_inv x (1 - x)
  have hAi : (x / (1 - x))⁻¹ = x⁻¹ * (1 - x) := by rw [hA, mul_inv, inv_inv]
  have h1A : 1 + x / (1 - x) = (1 - x)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [hA]
    linear_combination x * hpJ
  have eXm : (1 - x)⁻¹ / (1 - (1 - x)⁻¹) = -x⁻¹ := by
    rw [div_eq_iff hden]
    linear_combination (-x⁻¹) * hpJ + (-(1 - x)⁻¹) * hxx
  have exi : x⁻¹ = (1 + x / (1 - x)) * (x / (1 - x))⁻¹ := by
    rw [h1A, hAi, mul_comm x⁻¹, ← mul_assoc, inv_mul_cancel₀ h1x, one_mul]
  have e1X : (1 : K) + -x⁻¹ = -(x / (1 - x))⁻¹ := by
    rw [hAi]
    linear_combination (-1 : K) * hxx
  refine ⟨?_, ?_, U.gY, U.gY1⟩
  · rw [eXm, exi]
    exact Rep14.gu_neg (Rep14.gu_mul U.gX1 (Rep14.gu_inv U.gX))
  · rw [eXm, e1X]
    exact Rep14.gu_neg (Rep14.gu_inv U.gX)

/-- `I`: `X' = 1/X`, `1 + X' = (1 + X)/X`. -/
theorem inv (U : U4 x y) : U4 (1 - x) (1 - y) := by
  have pX : (1 - x) / (1 - (1 - x)) = (x / (1 - x))⁻¹ := CanT.inv_point
  have pY : (1 - y) / (1 - (1 - y)) = (y / (1 - y))⁻¹ := CanT.inv_point
  have eX : 1 + (x / (1 - x))⁻¹ = (1 + x / (1 - x)) * (x / (1 - x))⁻¹ := by
    have h := mul_inv_cancel₀ U.gX.1
    linear_combination (-1 : K) * h
  have eY : 1 + (y / (1 - y))⁻¹ = (1 + y / (1 - y)) * (y / (1 - y))⁻¹ := by
    have h := mul_inv_cancel₀ U.gY.1
    linear_combination (-1 : K) * h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pX]
    exact Rep14.gu_inv U.gX
  · rw [pX, eX]
    exact Rep14.gu_mul U.gX1 (Rep14.gu_inv U.gX)
  · rw [pY]
    exact Rep14.gu_inv U.gY
  · rw [pY, eY]
    exact Rep14.gu_mul U.gY1 (Rep14.gu_inv U.gY)

end U4

end NahmDR.Entry
