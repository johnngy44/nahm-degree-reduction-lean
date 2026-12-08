import NahmDR.Recip
import NahmDR.InvI

/-!
# The canonical reciprocity for `λ₂, …, λ₅`: the word `T₁, T₂, I, S` (Section 19.4)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 19.4 and
(19.5). For the canonical matrix `(1, -h; -h, τ)` the reciprocity

`h* = 1/h`, `τ* = (1 + h² - τ)/h²`, `X* = -y`, `Y* = -x`

is the word `T₁, T₂, I, S` of legal maps, with the pivots `1`, `τ - h²`, `-h²/(τ - h²)`.
`Recip.lean` checks it directly for `λ₁, …, λ₄`. Here the word is composed from the transports
that are already proved for all orders up to five (`T1.lam_T1`, `lam_swap`, `InvI.lam_I_swap`):

* `T₁` at `(1, -h, τ)`: the matrix `(0, h, τ - h²)`, the shifts `(1/2 - B, C + hB)`;
* the exchange, and `T₁` at the pivot `τ - h²`: the matrix `(1 - v, -hv, -h²v)` with
  `v = 1/(τ - h²)`;
* `I`: the matrix `(1, -1/h, τ*)`, the shifts `(B*, C*)`, the point `(-y, -x)` (`word_mat`,
  `tX_inv`).

Hence `λⱼ* = (-1)ʲ λⱼ` for `2 ≤ j ≤ 5` (`lam_recip_word`), when `τ ≠ h²`. In particular
`λ₅ = 0` is preserved (`lam_recip_zero`), which the rows after the reciprocity with integral
shifts or with a pole of `τ*` need.
-/

namespace NahmDR.Recip

open NahmDR.T1 NahmDR.InvI

variable {F : Type*} [Field F] [CharZero F]

/-! ## The map `T₁` at the pivots `1` and `δ` -/

theorem ta_one : ta (1 : F) = 0 := by
  rw [ta, sub_self, zero_div]

theorem tb_one (h : F) : tb (1 : F) (-h) = h := by
  rw [tb, neg_neg, div_one]

theorem td_one (h τ : F) : td (1 : F) (-h) τ = τ - h ^ 2 := by
  rw [td, div_one]
  ring

theorem tB_one (B : F) : tB (1 : F) B = 1 / 2 - B := by
  rw [tB, div_one]

theorem tC_one (h B C : F) : tC (1 : F) (-h) B C = C + h * B := by
  rw [tC, div_one]
  ring

theorem ta_inv {δ : F} (hδ : δ ≠ 0) : ta δ = 1 - δ⁻¹ := by
  rw [ta, sub_div, div_self hδ, one_div]

theorem tb_inv (δ h : F) : tb δ h = -(h * δ⁻¹) := by
  rw [tb, neg_div, div_eq_mul_inv]

theorem td_zero (δ h : F) : td δ h 0 = -(h ^ 2 * δ⁻¹) := by
  rw [td, mul_zero, zero_sub, neg_div, div_eq_mul_inv]

theorem tB_inv (δ B : F) : tB δ B = 1 / 2 - B * δ⁻¹ := by
  rw [tB, div_eq_mul_inv B δ]

theorem tC_inv (δ h B C : F) : tC δ h B C = C - h * B * δ⁻¹ := by
  rw [tC, div_eq_mul_inv]

/-- `X' = -1 - 1/X` and then the inverse: `-x` for `1 + X = 1/(1 - x)`. -/
theorem tX_inv {z Z : F} (hz : 1 - z ≠ 0) (hz0 : z ≠ 0) (hZ : 1 + Z = (1 - z)⁻¹) :
    (tX Z)⁻¹ = -z := by
  have hw : (1 - z) * (1 - z)⁻¹ = 1 := mul_inv_cancel₀ hz
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
  have hZe : Z = z * (1 - z)⁻¹ := by linear_combination hZ + hw
  have e : tX Z = (-z)⁻¹ := by
    rw [tX, hZe, mul_inv, inv_inv, inv_neg]
    linear_combination hzz
  rw [e, inv_inv]

/-! ## The inverse of the last matrix -/

/-- **The move `I` at the matrix `(1 - v, -hv, -h²v)`**, `v = 1/(τ - h²)`, `u = 1/h`: the matrix
`(1, -1/h, τ*)` and the shifts `(B*, C*)`. -/
theorem word_mat {h τ v u : F} (hv : (τ - h ^ 2) * v = 1) (hu : h * u = 1)
    (hne : -(h ^ 2 * v) ≠ 0) (B C : F) :
    ia (1 - v) (-(h * v)) (-(h ^ 2 * v)) = 1 ∧
      ib (1 - v) (-(h * v)) (-(h ^ 2 * v)) = -u ∧
      idd (1 - v) (-(h * v)) (-(h ^ 2 * v)) = 1 + (1 - τ) * u ^ 2 ∧
      iB (1 - v) (-(h * v)) (-(h ^ 2 * v)) (1 / 2 - (C + h * B) * v)
        (1 / 2 - B - h * (C + h * B) * v) = 1 / 2 + (B - 1 / 2) * u ∧
      iC (1 - v) (-(h * v)) (-(h ^ 2 * v)) (1 / 2 - (C + h * B) * v)
        (1 / 2 - B - h * (C + h * B) * v) =
        (τ - 1) * (B - 1 / 2) * u ^ 2 + C * u + 1 / 2 - u / 2 := by
  have hΔ : (1 - v) * -(h ^ 2 * v) - (-(h * v)) ^ 2 = -(h ^ 2 * v) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ia, hΔ]
    exact div_self hne
  · rw [ib, hΔ, div_eq_iff hne]
    linear_combination (-(h * v)) * hu
  · rw [idd, hΔ, div_eq_iff hne]
    linear_combination (-1 : F) * hv + ((1 - τ) * v * (h * u + 1)) * hu
  · rw [iB, hΔ, div_eq_iff hne]
    linear_combination ((B - 1 / 2) * h * v) * hu
  · rw [iC, hΔ, div_eq_iff hne]
    linear_combination (-(1 / 2 - B)) * hv +
      ((τ - 1) * (B - 1 / 2) * v * (h * u + 1) + C * h * v - h * v / 2) * hu

/-! ## The reciprocity -/

/-- **The reciprocity for `λ₂, …, λ₅`**: `λⱼ* = (-1)ʲ λⱼ`, for `τ ≠ h²`. -/
theorem lam_recip_word {x y h τ B C X Y : F} (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) (hh : h ≠ 0) (hX : 1 + X = (1 - x)⁻¹) (hY : 1 + Y = (1 - y)⁻¹)
    (hδ : τ - h ^ 2 ≠ 0) (hD : hessDet 1 (-h) τ X Y ≠ 0) {j : ℕ} (hj : 2 ≤ j) (hj5 : j ≤ 5) :
    lam 1 (-h⁻¹) (tauS h τ) (BS h B) (CS h τ B C) (-y) (-x) j =
      (-1) ^ j * lam 1 (-h) τ B C X Y j := by
  have hwx : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ hx
  have hwy : (1 - y) * (1 - y)⁻¹ = 1 := mul_inv_cancel₀ hy
  have hXx : X * (1 - x) = x := by linear_combination (1 - x) * hX + hwx
  have hYy : Y * (1 - y) = y := by linear_combination (1 - y) * hY + hwy
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hXx
    exact hx0 hXx.symm
  have hY0 : Y ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hYy
    exact hy0 hYy.symm
  have h1F : (1 : F) ≠ 0 := one_ne_zero
  -- `T₁` at the pivot `1`
  have h1 := lam_T1 (B := B) (C := C) h1F hX0 hD hj hj5
  have hD1 := hessDet_T1_ne h1F hX0 hD
  rw [ta_one, tb_one, td_one, tB_one, tC_one] at h1
  rw [ta_one, tb_one, td_one] at hD1
  -- the exchange
  have hD1' : hessDet (τ - h ^ 2) h 0 Y (tX X) ≠ 0 := by
    have e : hessDet (τ - h ^ 2) h 0 Y (tX X) = hessDet 0 h (τ - h ^ 2) (tX X) Y := by
      unfold hessDet
      ring
    rw [e]
    exact hD1
  -- `T₁` at the pivot `τ - h²`
  have h3 := lam_T1 (B := C + h * B) (C := 1 / 2 - B) hδ hY0 hD1' hj hj5
  have hD3 := hessDet_T1_ne hδ hY0 hD1'
  rw [ta_inv hδ, tb_inv, td_zero, tB_inv, tC_inv] at h3
  rw [ta_inv hδ, tb_inv, td_zero] at hD3
  -- `I` at the pivot `-h²/(τ - h²)`
  have hv : (τ - h ^ 2) * (τ - h ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hδ
  have hu : h * h⁻¹ = 1 := mul_inv_cancel₀ hh
  have hne : -(h ^ 2 * (τ - h ^ 2)⁻¹) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hh) (inv_ne_zero hδ))
  have hΔe : (1 - (τ - h ^ 2)⁻¹) * -(h ^ 2 * (τ - h ^ 2)⁻¹) - (-(h * (τ - h ^ 2)⁻¹)) ^ 2 =
      -(h ^ 2 * (τ - h ^ 2)⁻¹) := by ring
  have hΔ2 : (1 - (τ - h ^ 2)⁻¹) * -(h ^ 2 * (τ - h ^ 2)⁻¹) -
      (-(h * (τ - h ^ 2)⁻¹)) ^ 2 ≠ 0 := by
    rw [hΔe]
    exact hne
  have eX := tX_inv hx hx0 hX
  have eY := tX_inv hy hy0 hY
  have htX : tX X ≠ 0 := by
    intro h0
    rw [h0, inv_zero] at eX
    exact hx0 (neg_eq_zero.mp eX.symm)
  have htY : tX Y ≠ 0 := by
    intro h0
    rw [h0, inv_zero] at eY
    exact hy0 (neg_eq_zero.mp eY.symm)
  have h4 := lam_I_swap (B := 1 / 2 - (C + h * B) * (τ - h ^ 2)⁻¹)
    (C := 1 / 2 - B - h * (C + h * B) * (τ - h ^ 2)⁻¹) hne hΔ2 htY htX hD3 hj hj5
  obtain ⟨m1, m2, m3, m4, m5⟩ := word_mat hv hu hne B C
  rw [m1, m2, m3, m4, m5, eY, eX] at h4
  unfold tauS BS CS
  rw [h4, h3, lam_swap 0 h (τ - h ^ 2) (1 / 2 - B) (C + h * B) (tX X) Y j, h1]

/-- **`λⱼ = 0 ⟹ λⱼ* = 0`** for `j = 2, …, 5`, for `τ ≠ h²`. -/
theorem lam_recip_zero {x y h τ B C X Y : F} (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) (hh : h ≠ 0) (hX : 1 + X = (1 - x)⁻¹) (hY : 1 + Y = (1 - y)⁻¹)
    (hδ : τ - h ^ 2 ≠ 0) (hD : hessDet 1 (-h) τ X Y ≠ 0) {j : ℕ} (hj : 2 ≤ j) (hj5 : j ≤ 5)
    (hl : lam 1 (-h) τ B C X Y j = 0) :
    lam 1 (-h⁻¹) (tauS h τ) (BS h B) (CS h τ B C) (-y) (-x) j = 0 := by
  rw [lam_recip_word hx hy hx0 hy0 hh hX hY hδ hD hj hj5, hl, mul_zero]

end NahmDR.Recip
