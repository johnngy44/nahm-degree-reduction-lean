import NahmDR.SP14

/-!
# The Nahm curve as power series in the residue disc (Section 14, the single-point test)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
On the residue disc of a base point `(x₀, y₀)` a solution is `x = x₀(1 + s)`,
`y = y₀ C₁ (1 + κs)^{e₁} (1 + s)^{e₂}` (`Disc14.disc_eq`, `κ = −X₀`), and the chart coordinates of
`λ_j` are `X = x/(1 − x)`, `Y = y/(1 − y)`. Both have the form `z/(1 − z)` for a series `z` over the
integers `O7` with `1 − z(0)` a unit, so they are values of the series `frac z u = z (1 − z)⁻¹`
(`u` the unit `1 − z(0)`). A polynomial in `X, Y` with integral coefficients (a list of terms
`c XⁱYʲ`) is then the value of the series `blk L X̃ Ỹ`; its coefficients are what the census
computes modulo `49`.

* `unitOfNorm`: an element of `O7` of norm one is a unit.
* `frac`, `frac_eval`: `(frac z u)(s) · (1 − z(s)) = z(s)`, hence `frac z u (s) = z(s)/(1 − z(s))`.
* `xser`, `tser`, `yser` and their values at a point of the disc.
* `blk`, `blk_eval`: polynomials along the curve.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra NahmDR.Cubic22
  NahmDR.Soft22

namespace NahmDR.Curve14

/-! ## Units of `O7` -/

/-- An element of `O7` of norm one is a unit. -/
def unitOfNorm (z : O7) (h : ‖(z : C7)‖ = 1) : O7ˣ where
  val := z
  inv := ⟨(z : C7)⁻¹, mem_O7.mpr (by rw [norm_inv, h, inv_one])⟩
  val_inv := by
    have hz : (z : C7) ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; exact zero_ne_one h
    apply Subtype.ext
    show (z : C7) * (z : C7)⁻¹ = 1
    exact mul_inv_cancel₀ hz
  inv_val := by
    have hz : (z : C7) ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; exact zero_ne_one h
    apply Subtype.ext
    show (z : C7)⁻¹ * (z : C7) = 1
    exact inv_mul_cancel₀ hz

theorem coe_unitOfNorm (z : O7) (h : ‖(z : C7)‖ = 1) : ((unitOfNorm z h : O7ˣ) : O7) = z := rfl

/-! ## `z/(1 − z)` as a series -/

/-- `z (1 − z)⁻¹` for a series `z` whose `1 − z(0)` is the unit `u`. -/
def frac (z : PowerSeries O7) (u : O7ˣ) : PowerSeries O7 := z * invOfUnit (1 - z) u

theorem frac_mul (z : PowerSeries O7) (u : O7ˣ) (hu : constantCoeff (1 - z) = (u : O7)) :
    frac z u * (1 - z) = z := by
  unfold frac
  rw [mul_assoc, mul_comm (invOfUnit (1 - z) u), mul_invOfUnit (1 - z) u hu, mul_one]

/-- **The value of `z/(1 − z)`.** -/
theorem frac_eval (z : PowerSeries O7) (u : O7ˣ) (hu : constantCoeff (1 - z) = (u : O7)) {t : O7}
    (ht : ‖(t : C7)‖ < 1) :
    ((evO t ht (frac z u) : O7) : C7) * (1 - ((evO t ht z : O7) : C7)) =
      ((evO t ht z : O7) : C7) := by
  have h := congrArg (fun w : O7 => (w : C7)) (congrArg (evO t ht) (frac_mul z u hu))
  simpa only [map_mul, map_sub, map_one, MulMemClass.coe_mul, AddSubgroupClass.coe_sub,
    OneMemClass.coe_one] using h

/-- The value of `z/(1 − z)` as a quotient. -/
theorem frac_eval' (z : PowerSeries O7) (u : O7ˣ) (hu : constantCoeff (1 - z) = (u : O7)) {t : O7}
    (ht : ‖(t : C7)‖ < 1) (h1 : (1 : C7) - ((evO t ht z : O7) : C7) ≠ 0) :
    ((evO t ht (frac z u) : O7) : C7) =
      ((evO t ht z : O7) : C7) / (1 - ((evO t ht z : O7) : C7)) := by
  rw [eq_div_iff h1]
  exact frac_eval z u hu ht

/-! ## The coordinate series -/

/-- `x(s) = x₀(1 + s)`. -/
def xs (x0 : O7) : PowerSeries O7 := C x0 * (1 + X)

/-- `y(s)/y₀ = C₁ (1 + κs)^{e₁} (1 + s)^{e₂}`. -/
def tser (e1 e2 : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (C1 : O7) : PowerSeries O7 :=
  C C1 * (Bs e1 hκ * Bs e2 i_one)

/-- `y(s) = y₀ C₁ (1 + κs)^{e₁} (1 + s)^{e₂}`. -/
def ys (e1 e2 : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (y0 C1 : O7) : PowerSeries O7 :=
  C y0 * tser e1 e2 hκ C1

theorem constantCoeff_xs (x0 : O7) : constantCoeff (1 - xs x0) = 1 - x0 := by
  simp [xs]

theorem constantCoeff_ys (e1 e2 : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (y0 C1 : O7) :
    constantCoeff (1 - ys e1 e2 hκ y0 C1) = 1 - y0 * C1 := by
  have h0 : ((coeff 0 (Bs e1 hκ * Bs e2 i_one) : O7) : C7) = 1 := (coeff_prod e1 e2 hκ).1
  have h1 : coeff 0 (Bs e1 hκ * Bs e2 i_one) = 1 := Subtype.ext h0
  have h2 : constantCoeff (Bs e1 hκ * Bs e2 i_one) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, h1]
  rw [ys, tser, map_sub, map_one, map_mul, map_mul, h2, constantCoeff_C, constantCoeff_C, mul_one]

theorem eval_xs (x0 : O7) {t : O7} (ht : ‖(t : C7)‖ < 1) :
    ((evO t ht (xs x0) : O7) : C7) = (x0 : C7) * (1 + (t : C7)) := by
  have h : evO t ht (xs x0) = x0 * (1 + t) := by
    simp only [xs, map_mul, map_add, map_one, NahmDR.TCount.evO_C, NahmDR.TCount.evO_X]
  rw [h]
  rfl

theorem eval_ys (e1 e2 : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (y0 C1 : O7) {t ξ : O7}
    (ht : ‖(t : C7)‖ < 1) (hξ : ‖(ξ : C7)‖ < 1) (e : (ξ : C7) = κ * (t : C7)) :
    ((evO t ht (ys e1 e2 hκ y0 C1) : O7) : C7) =
      (y0 : C7) * ((C1 : C7) * (cbr e1 hξ * cbr e2 ht)) := by
  have e' : (t : C7) = 1 * (t : C7) := (one_mul _).symm
  rw [← coe_evO_Bs e1 hκ ht hξ e, ← coe_evO_Bs e2 i_one ht ht e']
  have h : evO t ht (ys e1 e2 hκ y0 C1) =
      y0 * (C1 * (evO t ht (Bs e1 hκ) * evO t ht (Bs e2 i_one))) := by
    simp only [ys, tser, map_mul, NahmDR.TCount.evO_C]
  rw [h]
  rfl

/-! ## Polynomials along the curve -/

/-- A polynomial `∑ c XⁱYʲ` (a list of terms `(i, j, c)`) at two series. -/
def blk (L : List (ℕ × ℕ × O7)) (F G : PowerSeries O7) : PowerSeries O7 :=
  (L.map fun t => C t.2.2 * F ^ t.1 * G ^ t.2.1).sum

/-- The value of a polynomial along the curve is the polynomial at the values. -/
theorem blk_eval (L : List (ℕ × ℕ × O7)) (F G : PowerSeries O7) {t : O7}
    (ht : ‖(t : C7)‖ < 1) :
    evO t ht (blk L F G) = (L.map fun c => c.2.2 * evO t ht F ^ c.1 * evO t ht G ^ c.2.1).sum := by
  unfold blk
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_apply, map_mul, map_pow, NahmDR.TCount.evO_C]

/-- The value in `ℂ₇`. -/
theorem blk_eval_coe (L : List (ℕ × ℕ × O7)) (F G : PowerSeries O7) {t : O7}
    (ht : ‖(t : C7)‖ < 1) :
    ((evO t ht (blk L F G) : O7) : C7) =
      (L.map fun c => (c.2.2 : C7) * ((evO t ht F : O7) : C7) ^ c.1 *
        ((evO t ht G : O7) : C7) ^ c.2.1).sum := by
  rw [blk_eval]
  induction L with
  | nil => rfl
  | cons c L ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih]
    simp only [AddMemClass.coe_add, MulMemClass.coe_mul, SubmonoidClass.coe_pow]

end NahmDR.Curve14
