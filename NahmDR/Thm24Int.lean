import NahmDR.Pos24Thm
import NahmDR.Thm248

/-!
# Row `R1.int`: the zero-cubic residues with integral shifts

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 15, 17
and 20, for the two zero-cubic matrix residues `A₀ = (0 1; 1 0)` and `I − A₀ = (1 −1; −1 1)`
modulo `7`. Let `K = ℚ(x, y)` be a number field of degree at most `41`, where `(x, y)` is a
solution of the Nahm equations `(1 − x)^m = x^α y^β`, `(1 − y)^m = x^β y^δ` of the rational
matrix `(a b; b d) = (α/m, β/m; β/m, δ/m)`, `m` prime to `7`, with `X = x/(1 − x)`, `1 + X`,
`Y = y/(1 − y)`, `1 + Y` global units, `D ≠ 0`, `λ₁ = r ∈ ℚ`, `λ₂ = λ₃ = λ₄ = 0`, `7`-integral
rational shifts, and a real embedding.

* **`zero_cubic_int`**: `A ≡ A₀`: `[K : ℚ] ≤ 4`. The centre `A = A₀` has no such field
  (`centre_false`); otherwise the chart of `Norm24.normalize` and `Asm24.int_finrank`.
* `int_half`: an integral `B` gives an integral `1/2 − B`.
* **`zero_cubic_int_J`**: `A ≡ I − A₀`: `[K : ℚ] ≤ 4`, by the reflection
  `J : (A, B, C; x, y) ↦ (I − A, 1/2 − B, 1/2 − C; 1/x, 1/y)` of `Thm248.lean`.

Only `λ₁, …, λ₄` are used.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.BP

namespace NahmDR.Asm24

section Field

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 1000000 in
/-- **Row `R1.int` for the residue `A₀`**: `a ≡ 0`, `b ≡ 1`, `d ≡ 0` at `7` and integral
shifts. Then `[K : ℚ] ≤ 4`. -/
theorem zero_cubic_int (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ}
    (hm : Nat.Coprime 7 m) (aq bq dq Bq Cq rq : ℚ) (hea : aq * m = ea) (heb : bq * m = eb)
    (hed : dq * m = ed) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y)))
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (ρ : K →+* ℝ) (na : ‖(aq : C7)‖ < 1) (nb : ‖(bq : C7) - 1‖ < 1) (nd : ‖(dq : C7)‖ < 1)
    (iB : ‖(Bq : C7)‖ ≤ 1) (iC : ‖(Cq : C7)‖ ≤ 1)
    (hD0 : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0) :
    Module.finrank ℚ K ≤ 4 := by
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    exact absurd hm (by decide)
  by_cases hcen : aq = 0 ∧ bq = 1 ∧ dq = 0
  · -- the centre
    exfalso
    obtain ⟨ha0, hb1, hd0⟩ := hcen
    have e0 : ea = 0 := by
      have h : (ea : ℚ) = 0 := by rw [← hea, ha0, zero_mul]
      exact_mod_cast h
    have e1 : eb = (m : ℤ) := by
      have h : (eb : ℚ) = (m : ℚ) := by rw [← heb, hb1, one_mul]
      exact_mod_cast h
    have e2 : ed = 0 := by
      have h : (ed : ℚ) = 0 := by rw [← hed, hd0, zero_mul]
      exact_mod_cast h
    rw [e0, e1, zpow_zero, one_mul, zpow_natCast] at E1
    rw [e1, e2, zpow_zero, mul_one, zpow_natCast] at E2
    rw [ha0, hb1, hd0, Rat.cast_zero, Rat.cast_one] at hD0
    exact centre_false hm0 hx1 hy1 E1 E2 gX gY ρ hD0
  -- the chart of the matrix
  obtain ⟨tq, pq, qq, gq, k, α, β, γ, ha, hb, hd', hdm, ht, hα, hβ, hγ⟩ :=
    normalize na nb nd hcen
  have hea' : tq * pq * m = ea := by
    rw [← ha]
    exact hea
  have heb' : (1 + tq * qq) * m = eb := by
    rw [← hb]
    exact heb
  have hed' : tq * gq * m = ed := by
    rw [← hd']
    exact hed
  have ca : (aq : K) = (tq : K) * (pq : K) := by rw [ha, Rat.cast_mul]
  have cb : (bq : K) = 1 + (tq : K) * (qq : K) := by
    rw [hb, Rat.cast_add, Rat.cast_one, Rat.cast_mul]
  have cd : (dq : K) = (tq : K) * (gq : K) := by rw [hd', Rat.cast_mul]
  rw [ca, cb, cd] at hl1 hD0
  have hl' : ∀ j ∈ [2, 3, 4], lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K))
      ((tq : K) * (gq : K)) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0 := by
    intro j hj
    have h := hl j hj
    rw [ca, cb, cd] at h
    exact h
  exact int_finrank hdm hdeg hm tq pq qq gq Bq Cq rq hea' heb' hed' hgen hx1 hy1 E1 E2 gX gX1 gY
    gY1 hl1 hl' ρ ht hα hβ hγ iB iC hD0

/-! ## The residue `I − A₀` -/

/-- An integral `B` gives an integral `1/2 − B`. -/
theorem int_half {B : ℚ} (h : ‖(B : C7)‖ ≤ 1) : ‖((1 / 2 - B : ℚ) : C7)‖ ≤ 1 := by
  have nh : ‖((1 / 2 : ℚ) : C7)‖ = 1 := by
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, norm_div, norm_one, Val7.norm_two, div_one]
  have e : ((1 / 2 - B : ℚ) : C7) = ((1 / 2 : ℚ) : C7) + -(B : C7) := by
    rw [Rat.cast_sub]
    ring
  rw [e]
  exact FlatExtra.nle_add (le_of_eq nh) (by rw [norm_neg]; exact h)

set_option maxHeartbeats 1000000 in
/-- **Row `R1.int` for the residue `I − A₀`**: `a ≡ 1`, `b ≡ −1`, `d ≡ 1` at `7` and integral
shifts. Then `[K : ℚ] ≤ 4`. The reflection `J` takes the datum to one with residue `A₀` at the
point `(1/x, 1/y)` of the same field. -/
theorem zero_cubic_int_J (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ}
    (hm : Nat.Coprime 7 m) (aq bq dq Bq Cq rq : ℚ) (hea : aq * m = ea) (heb : bq * m = eb)
    (hed : dq * m = ed) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y)))
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (ρ : K →+* ℝ) (na : ‖(aq : C7) - 1‖ < 1) (nb : ‖(bq : C7) + 1‖ < 1)
    (nd : ‖(dq : C7) - 1‖ < 1) (iB : ‖(Bq : C7)‖ ≤ 1) (iC : ‖(Cq : C7)‖ ≤ 1)
    (hD0 : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0) :
    Module.finrank ℚ K ≤ 4 := by
  have hx0 : x ≠ 0 := fun h => gX.1 (by rw [h, zero_div])
  have hy0 : y ≠ 0 := fun h => gY.1 (by rw [h, zero_div])
  have hxi1 : x⁻¹ ≠ 1 := fun h => hx1 (inv_eq_one.mp h)
  have hyi1 : y⁻¹ ≠ 1 := fun h => hy1 (inv_eq_one.mp h)
  -- the reflected point and its units
  have eX : x⁻¹ / (1 - x⁻¹) = -1 - x / (1 - x) := refl_point hx0 hx1
  have eY : y⁻¹ / (1 - y⁻¹) = -1 - y / (1 - y) := refl_point hy0 hy1
  have gX' : Thm221.IsGlobalUnit (x⁻¹ / (1 - x⁻¹)) := by
    have e : -1 - x / (1 - x) = -(1 + x / (1 - x)) := by ring
    rw [eX, e]
    exact unit_neg gX1
  have gX1' : Thm221.IsGlobalUnit (1 + x⁻¹ / (1 - x⁻¹)) := by
    have e : 1 + (-1 - x / (1 - x)) = -(x / (1 - x)) := by ring
    rw [eX, e]
    exact unit_neg gX
  have gY' : Thm221.IsGlobalUnit (y⁻¹ / (1 - y⁻¹)) := by
    have e : -1 - y / (1 - y) = -(1 + y / (1 - y)) := by ring
    rw [eY, e]
    exact unit_neg gY1
  have gY1' : Thm221.IsGlobalUnit (1 + y⁻¹ / (1 - y⁻¹)) := by
    have e : 1 + (-1 - y / (1 - y)) = -(y / (1 - y)) := by ring
    rw [eY, e]
    exact unit_neg gY
  -- the reflected matrix and its Nahm equations, with the denominator `2m`
  have hm' : Nat.Coprime 7 (2 * m) := Nat.Coprime.mul_right (by decide) hm
  have hea' : (1 - aq) * ((2 * m : ℕ) : ℚ) = ((2 * ((m : ℤ) - ea) : ℤ) : ℚ) := by
    push_cast
    linear_combination (-2 : ℚ) * hea
  have heb' : (-bq) * ((2 * m : ℕ) : ℚ) = ((-(2 * eb) : ℤ) : ℚ) := by
    push_cast
    linear_combination (-2 : ℚ) * heb
  have hed' : (1 - dq) * ((2 * m : ℕ) : ℚ) = ((2 * ((m : ℤ) - ed) : ℤ) : ℚ) := by
    push_cast
    linear_combination (-2 : ℚ) * hed
  have E1' : (1 - x⁻¹) ^ (2 * m) = x⁻¹ ^ (2 * ((m : ℤ) - ea)) * y⁻¹ ^ (-(2 * eb)) :=
    nahm_reflect hx0 hy0 E1
  have E2' : (1 - y⁻¹) ^ (2 * m) = x⁻¹ ^ (-(2 * eb)) * y⁻¹ ^ (2 * ((m : ℤ) - ed)) := by
    have E2s : (1 - y) ^ m = y ^ ed * x ^ eb := by
      rw [mul_comm]
      exact E2
    exact (nahm_reflect hy0 hx0 E2s).trans (mul_comm _ _)
  -- the casts
  have c1 : ((1 - aq : ℚ) : K) = 1 - (aq : K) := by rw [Rat.cast_sub, Rat.cast_one]
  have c2 : ((-bq : ℚ) : K) = -(bq : K) := Rat.cast_neg bq
  have c3 : ((1 - dq : ℚ) : K) = 1 - (dq : K) := by rw [Rat.cast_sub, Rat.cast_one]
  have c4 : ((1 / 2 - Bq : ℚ) : K) = 1 / 2 - (Bq : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have c5 : ((1 / 2 - Cq : ℚ) : K) = 1 / 2 - (Cq : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have c6 : ((1 / 6 - rq : ℚ) : K) = 1 / 6 - (rq : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  -- the coefficients and the determinant
  have hl1' : lam ((1 - aq : ℚ) : K) ((-bq : ℚ) : K) ((1 - dq : ℚ) : K) ((1 / 2 - Bq : ℚ) : K)
      ((1 / 2 - Cq : ℚ) : K) (x⁻¹ / (1 - x⁻¹)) (y⁻¹ / (1 - y⁻¹)) 1 = ((1 / 6 - rq : ℚ) : K) := by
    rw [eX, eY, c1, c2, c3, c4, c5, c6, lam_reflect_one, hl1]
  have hl' : ∀ j ∈ [2, 3, 4], lam ((1 - aq : ℚ) : K) ((-bq : ℚ) : K) ((1 - dq : ℚ) : K)
      ((1 / 2 - Bq : ℚ) : K) ((1 / 2 - Cq : ℚ) : K) (x⁻¹ / (1 - x⁻¹)) (y⁻¹ / (1 - y⁻¹)) j =
      0 := by
    intro j hj
    have hj1 : j ≠ 1 := by
      intro h
      rw [h] at hj
      exact absurd hj (by decide)
    rw [eX, eY, c1, c2, c3, c4, c5, lam_reflect_ne_one hj1, hl j hj, mul_zero]
  have hD0' : hessDet ((1 - aq : ℚ) : K) ((-bq : ℚ) : K) ((1 - dq : ℚ) : K) (x⁻¹ / (1 - x⁻¹))
      (y⁻¹ / (1 - y⁻¹)) ≠ 0 := by
    rw [eX, eY, c1, c2, c3, hessDet_reflect]
    exact hD0
  -- the residues at `7`
  have na' : ‖((1 - aq : ℚ) : C7)‖ < 1 := by
    rw [Rat.cast_sub, Rat.cast_one, norm_sub_rev]
    exact na
  have nb' : ‖((-bq : ℚ) : C7) - 1‖ < 1 := by
    have e : ((-bq : ℚ) : C7) - 1 = -((bq : C7) + 1) := by
      rw [Rat.cast_neg]
      ring
    rw [e, norm_neg]
    exact nb
  have nd' : ‖((1 - dq : ℚ) : C7)‖ < 1 := by
    rw [Rat.cast_sub, Rat.cast_one, norm_sub_rev]
    exact nd
  exact zero_cubic_int hdeg hm' (1 - aq) (-bq) (1 - dq) (1 / 2 - Bq) (1 / 2 - Cq) (1 / 6 - rq)
    hea' heb' hed' (adjoin_inv hgen) hxi1 hyi1 E1' E2' gX' gX1' gY' gY1' hl1' hl' ρ na' nb' nd'
    (int_half iB) (int_half iC) hD0'

end Field

end NahmDR.Asm24
