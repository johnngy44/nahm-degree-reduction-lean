import NahmDR.T1
import NahmDR.Transport
import NahmDR.ReflectJ

/-!
# Transport of the coefficients under `I` (Proposition 19.1)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 19.1. The
move `I : (A, β, r; x, y) ↦ (A⁻¹, A⁻¹β, ½ βᵗA⁻¹β + 1/12 - r; 1 - x, 1 - y)` acts on the datum
`(a, b, d, B, C, X, Y)` (with `Δ = ad - b²`, `X = x/(1 - x)`, so `1 - x` gives `1/X`) as

`a* = d/Δ`, `b* = -b/Δ`, `d* = a/Δ`, `B* = (dB - bC)/Δ`, `C* = (aC - bB)/Δ`, `X* = 1/X`,
`Y* = 1/Y`.

On the data `I = J ∘ T₂ ∘ T₁` with `T₂ = S ∘ T₁ ∘ S` (`word_a` … `word_C`): the pivot of `T₁` is
`a`, that of `T₂` is `Δ/a`. So for `a ≠ 0`, `Δ ≠ 0`, `X, Y ≠ 0` and `D ≠ 0`, the transports under
`T₁` (`T1.lam_T1`), `S` (`lam_swap`) and `J` (`lam_reflect`) give

* `λⱼ* = (-1)ʲ λⱼ` for `j = 2, 3, 4, 5` (`lam_I`),
* `λ₁* = 1/12 + (dB² - 2bBC + aC²)/(2Δ) - λ₁` (`lam_I_one`).

With `a = 0` and `d ≠ 0` the coordinates are exchanged first (`lam_I_swap`, `lam_I_one_swap`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NahmDR

namespace InvI

open T1

variable {F : Type*} [Field F] [CharZero F]

/-- `a* = d/Δ`. -/
def ia (a b d : F) : F := d / (a * d - b ^ 2)

/-- `b* = -b/Δ`. -/
def ib (a b d : F) : F := -b / (a * d - b ^ 2)

/-- `d* = a/Δ`. -/
def idd (a b d : F) : F := a / (a * d - b ^ 2)

/-- `B* = (dB - bC)/Δ`. -/
def iB (a b d B C : F) : F := (d * B - b * C) / (a * d - b ^ 2)

/-- `C* = (aC - bB)/Δ`. -/
def iC (a b d B C : F) : F := (a * C - b * B) / (a * d - b ^ 2)

/-! ## The word `J ∘ T₂ ∘ T₁` on the data -/

section Word

variable {a : F} (ha : a ≠ 0) (b d : F) (hΔ : a * d - b ^ 2 ≠ 0)
include ha hΔ

theorem inv_td : (td a b d)⁻¹ = a * (a * d - b ^ 2)⁻¹ := by
  rw [td, inv_div, div_eq_mul_inv]

theorem word_a : 1 - td (td a b d) (tb a b) (ta a) = ia a b d := by
  have hA : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hD : (a * d - b ^ 2) * (a * d - b ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hΔ
  show 1 - (td a b d * ta a - tb a b ^ 2) / td a b d = ia a b d
  rw [div_eq_mul_inv _ (td a b d), inv_td ha b d hΔ]
  simp only [td, ta, tb, ia]
  linear_combination
    ((a * d - b ^ 2)⁻¹ * a * a⁻¹ * d + (a * d - b ^ 2)⁻¹ * d - a * a⁻¹ - 1) * hA +
      (-a ^ 2 * a⁻¹ ^ 2) * hD

theorem word_b : -tb (td a b d) (tb a b) = ib a b d := by
  have hA : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  show -(-tb a b / td a b d) = ib a b d
  rw [div_eq_mul_inv _ (td a b d), inv_td ha b d hΔ]
  simp only [tb, ib]
  linear_combination (-(a * d - b ^ 2)⁻¹ * b) * hA

theorem word_d : 1 - ta (td a b d) = idd a b d := by
  have hA : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hD : (a * d - b ^ 2) * (a * d - b ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hΔ
  show 1 - (td a b d - 1) / td a b d = idd a b d
  rw [div_eq_mul_inv _ (td a b d), inv_td ha b d hΔ]
  simp only [td, idd]
  linear_combination (-1 : F) * hA + (-a * a⁻¹) * hD

theorem word_B (B C : F) : 1 / 2 - tC (td a b d) (tb a b) (tC a b B C) (tB a B) = iB a b d B C := by
  have hA : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hD : (a * d - b ^ 2) * (a * d - b ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hΔ
  show 1 / 2 - (tB a B - tb a b * tC a b B C / td a b d) = iB a b d B C
  rw [div_eq_mul_inv (tb a b * tC a b B C) (td a b d), inv_td ha b d hΔ]
  simp only [tB, tb, tC, iB]
  linear_combination
    (B * (a * d - b ^ 2)⁻¹ * a * a⁻¹ * d + B * (a * d - b ^ 2)⁻¹ * d - B * a⁻¹ -
      C * (a * d - b ^ 2)⁻¹ * b) * hA + (-B * a * a⁻¹ ^ 2) * hD

theorem word_C (B C : F) : 1 / 2 - tB (td a b d) (tC a b B C) = iC a b d B C := by
  have hA : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  show 1 / 2 - (1 / 2 - tC a b B C / td a b d) = iC a b d B C
  rw [div_eq_mul_inv (tC a b B C) (td a b d), inv_td ha b d hΔ]
  simp only [tC, iC]
  linear_combination (-B * (a * d - b ^ 2)⁻¹ * b) * hA

/-- `B²/(2a) + C'²/(2d') = ½ βᵗA⁻¹β`, `C' = C - bB/a`, `d' = Δ/a`. -/
theorem word_lam (B C : F) :
    B ^ 2 / (2 * a) + tC a b B C ^ 2 / (2 * td a b d) =
      (d * B ^ 2 - 2 * b * B * C + a * C ^ 2) / (2 * (a * d - b ^ 2)) := by
  have hA : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hD : (a * d - b ^ 2) * (a * d - b ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hΔ
  rw [div_eq_mul_inv (tC a b B C ^ 2) (2 * td a b d), mul_inv, inv_td ha b d hΔ,
    div_eq_mul_inv _ (2 * (a * d - b ^ 2)), mul_inv]
  simp only [tC]
  linear_combination
    (B * (B * (a * d - b ^ 2)⁻¹ * a * a⁻¹ * d / 2 + B * (a * d - b ^ 2)⁻¹ * d / 2 - B * a⁻¹ / 2 -
      C * (a * d - b ^ 2)⁻¹ * b)) * hA + (-B ^ 2 * a * a⁻¹ ^ 2 / 2) * hD

end Word

theorem word_X {X : F} : -1 - tX X = X⁻¹ := by
  rw [tX]
  ring

/-! ## The transport -/

/-- **Proposition 19.1 for `I`: `λⱼ* = (-1)ʲ λⱼ`, `j = 2, 3, 4, 5`.** -/
theorem lam_I {a b d B C X Y : F} (ha : a ≠ 0) (hΔ : a * d - b ^ 2 ≠ 0) (hX : X ≠ 0)
    (hY : Y ≠ 0) (hD : hessDet a b d X Y ≠ 0) {j : ℕ} (hj : 2 ≤ j) (hj5 : j ≤ 5) :
    lam (ia a b d) (ib a b d) (idd a b d) (iB a b d B C) (iC a b d B C) X⁻¹ Y⁻¹ j =
      (-1) ^ j * lam a b d B C X Y j := by
  have hd1 : td a b d ≠ 0 := div_ne_zero hΔ ha
  have hD1 := hessDet_T1_ne ha hX hD
  have hD1' : hessDet (td a b d) (tb a b) (ta a) Y (tX X) ≠ 0 := by
    have e : hessDet (td a b d) (tb a b) (ta a) Y (tX X) =
        hessDet (ta a) (tb a b) (td a b d) (tX X) Y := by
      unfold hessDet
      ring
    rw [e]
    exact hD1
  have h1 := lam_T1 (B := B) (C := C) ha hX hD hj hj5
  have h2 := lam_T1 (B := tC a b B C) (C := tB a B) hd1 hY hD1' hj hj5
  rw [← word_a ha b d hΔ, ← word_b ha b d hΔ, ← word_d ha b d hΔ, ← word_B ha b d hΔ B C,
    ← word_C ha b d hΔ B C, ← word_X (X := X), ← word_X (X := Y),
    lam_reflect_ne_one (j := j) (by omega), lam_swap, h2, lam_swap, h1]

/-- **Proposition 19.1 for `I`: `λ₁* = 1/12 + ½ βᵗA⁻¹β - λ₁`.** -/
theorem lam_I_one {a b d B C X Y : F} (ha : a ≠ 0) (hΔ : a * d - b ^ 2 ≠ 0) (hX : X ≠ 0)
    (hY : Y ≠ 0) (hD : hessDet a b d X Y ≠ 0) :
    lam (ia a b d) (ib a b d) (idd a b d) (iB a b d B C) (iC a b d B C) X⁻¹ Y⁻¹ 1 =
      1 / 12 + (d * B ^ 2 - 2 * b * B * C + a * C ^ 2) / (2 * (a * d - b ^ 2)) -
        lam a b d B C X Y 1 := by
  have hd1 : td a b d ≠ 0 := div_ne_zero hΔ ha
  have hD1 := hessDet_T1_ne ha hX hD
  have hD1' : hessDet (td a b d) (tb a b) (ta a) Y (tX X) ≠ 0 := by
    have e : hessDet (td a b d) (tb a b) (ta a) Y (tX X) =
        hessDet (ta a) (tb a b) (td a b d) (tX X) Y := by
      unfold hessDet
      ring
    rw [e]
    exact hD1
  have h1 := lam_T1_one (B := B) (C := C) ha hX hD
  have h2 := lam_T1_one (B := tC a b B C) (C := tB a B) hd1 hY hD1'
  rw [← word_a ha b d hΔ, ← word_b ha b d hΔ, ← word_d ha b d hΔ, ← word_B ha b d hΔ B C,
    ← word_C ha b d hΔ B C, ← word_X (X := X), ← word_X (X := Y),
    lam_reflect_one, lam_swap, h2, lam_swap, h1, ← word_lam ha b d hΔ B C]
  ring

/-- `I` with the coordinates exchanged first, for `d ≠ 0`: `λⱼ* = (-1)ʲ λⱼ`. -/
theorem lam_I_swap {a b d B C X Y : F} (hd : d ≠ 0) (hΔ : a * d - b ^ 2 ≠ 0) (hX : X ≠ 0)
    (hY : Y ≠ 0) (hD : hessDet a b d X Y ≠ 0) {j : ℕ} (hj : 2 ≤ j) (hj5 : j ≤ 5) :
    lam (ia a b d) (ib a b d) (idd a b d) (iB a b d B C) (iC a b d B C) X⁻¹ Y⁻¹ j =
      (-1) ^ j * lam a b d B C X Y j := by
  have hΔ' : d * a - b ^ 2 ≠ 0 := by rwa [mul_comm]
  have hD' : hessDet d b a Y X ≠ 0 := by
    have e : hessDet d b a Y X = hessDet a b d X Y := by
      unfold hessDet
      ring
    rwa [e]
  have h := lam_I (B := C) (C := B) hd hΔ' hY hX hD' hj hj5
  rw [lam_swap a b d B C X Y j] at h
  rw [lam_swap (idd a b d) (ib a b d) (ia a b d) (iC a b d B C) (iB a b d B C) Y⁻¹ X⁻¹ j, ← h]
  congr 1 <;> simp only [ia, ib, idd, iB, iC] <;> ring

/-- `I` with the coordinates exchanged first, for `d ≠ 0`: the first coefficient. -/
theorem lam_I_one_swap {a b d B C X Y : F} (hd : d ≠ 0) (hΔ : a * d - b ^ 2 ≠ 0) (hX : X ≠ 0)
    (hY : Y ≠ 0) (hD : hessDet a b d X Y ≠ 0) :
    lam (ia a b d) (ib a b d) (idd a b d) (iB a b d B C) (iC a b d B C) X⁻¹ Y⁻¹ 1 =
      1 / 12 + (d * B ^ 2 - 2 * b * B * C + a * C ^ 2) / (2 * (a * d - b ^ 2)) -
        lam a b d B C X Y 1 := by
  have hΔ' : d * a - b ^ 2 ≠ 0 := by rwa [mul_comm]
  have hD' : hessDet d b a Y X ≠ 0 := by
    have e : hessDet d b a Y X = hessDet a b d X Y := by
      unfold hessDet
      ring
    rwa [e]
  have h := lam_I_one (B := C) (C := B) hd hΔ' hY hX hD'
  rw [lam_swap a b d B C X Y 1] at h
  rw [lam_swap (idd a b d) (ib a b d) (ia a b d) (iC a b d B C) (iB a b d B C) Y⁻¹ X⁻¹ 1,
    show (d * B ^ 2 - 2 * b * B * C + a * C ^ 2) / (2 * (a * d - b ^ 2)) =
      (a * C ^ 2 - 2 * b * C * B + d * B ^ 2) / (2 * (d * a - b ^ 2)) by ring, ← h]
  congr 1 <;> simp only [ia, ib, idd, iB, iC] <;> ring

end InvI

end NahmDR
