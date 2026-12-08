import NahmDR.M24

/-!
# The exact conic at the zero-cubic residue

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.10:

> Put `t = d ≠ 0`, `z = (b − 1)/t`, `a = tz²`, `b = 1 + tz`. Set `w = X − z`. On `XY = 1`, exact
> substitution in the first coefficient gives a polynomial
> `P(w) = 24tw⁴(λ₁ − r) ∈ ℚ[w]`, `deg P ≤ 4`, `P(0) = 36z²(z + 1)²(1 + tz) ≠ 0`.
> Since `D = tw²/X ≠ 0` and `K = ℚ(X)`, it proves `[K : ℚ] ≤ 4`.

* `N4c_conic`: on `XY = 1` (so `h = tX + 1`, `XD = tw²`) the closed form `N4c` of
  `24 X⁴ D³ λ₁` (`M24.lam_deep`, shifts `U = B`, `V = C`, `q = 1`) is `X t² w² P₀(w)`.
* `conic_eq`: `P₀(w) − 24 t r w⁴ = 0` whenever `λ₁ = r` and `D ≠ 0`.
* `conicPoly`: `P` as a rational polynomial; `natDegree ≤ 4`, constant coefficient
  `36z²(z + 1)²(1 + tz)`.
* `conic_finrank`: **`[K : ℚ] ≤ 4`** for `K = ℚ(x, y)`.

The identity `N4c_conic` was found by exact division (`tools/r1pole/conic24.py`).
-/

noncomputable section

open NahmDR.Calc

namespace NahmDR.Conic24

section Alg

variable {F : Type*} [Field F] [CharZero F]

/-- The coefficients of `P₀(w)`. -/
def p0 (t z : F) : F := 36 * z ^ 2 * (z + 1) ^ 2 * (1 + t * z)

def p1 (t z B C : F) : F := 12 * z * (z + 1) * (1 + t * z) * (-3 * B + 3 * C * z + 7 * z + 5)

def p2 (t z B C : F) : F :=
  12 * (B ^ 2 * t * z + B ^ 2 - 2 * B * C * t * z ^ 2 - 2 * B * C * z - 5 * B * t * z ^ 2 -
    4 * B * t * z - 4 * B * z - 3 * B + C ^ 2 * t * z ^ 3 + C ^ 2 * z ^ 2 + 5 * C * t * z ^ 3 +
    4 * C * t * z ^ 2 + 6 * C * z ^ 2 + 5 * C * z + 5 * t * z ^ 3 + 7 * t * z ^ 2 + 2 * t * z +
    5 * z ^ 2 + 7 * z + 2)

def p3 (t z B C : F) : F :=
  12 * (-B + C * z + z + 1) * (-B * t + C * t * z + 2 * C + t * z + 1)

def p4 (t C : F) : F := 12 * C ^ 2 + t

/-- `P₀(w)`. -/
def P0 (t z B C w : F) : F :=
  p0 t z + p1 t z B C * w + p2 t z B C * w ^ 2 + p3 t z B C * w ^ 3 + p4 t C * w ^ 4

set_option maxHeartbeats 4000000 in
/-- **The first coefficient on the conic.** -/
theorem N4c_conic (t z B C w : F) :
    M24.N4c (z + w) 1 (t * (z + w) + 1) (t * z ^ 2 + (z + w)) (t * w ^ 2) (1 + t * z) B C 1 =
      (z + w) * t ^ 2 * w ^ 2 * P0 t z B C w := by
  simp only [M24.N4c, P0, p0, p1, p2, p3, p4]
  ring

set_option maxHeartbeats 1000000 in
/-- **The quartic.** On `XY = 1` with `a = tz²`, `b = 1 + tz`, `d = t`, `D ≠ 0` and `λ₁ = r`,
`P₀(w) − 24 t r w⁴ = 0` for `w = X − z`. -/
theorem conic_eq {t z B C r X Y : F} (hXY : X * Y = 1)
    (hD : hessDet (t * z ^ 2) (1 + t * z) t X Y ≠ 0)
    (hl : lam (t * z ^ 2) (1 + t * z) t B C X Y 1 = r) :
    P0 t z B C (X - z) - 24 * t * r * (X - z) ^ 4 = 0 := by
  have hX : X ≠ 0 := by
    intro h
    rw [h, zero_mul] at hXY
    exact zero_ne_one hXY
  obtain ⟨w, hw⟩ : ∃ w : F, w = X - z := ⟨_, rfl⟩
  rw [← hw]
  have eX : X = z + w := by rw [hw]; ring
  have hXD : X * hessDet (t * z ^ 2) (1 + t * z) t X Y = t * w ^ 2 := by
    unfold hessDet
    rw [eX] at hXY ⊢
    linear_combination (t * z ^ 2 + (z + w)) * hXY
  have key := M24.lam_deep (B := B) (C := C) (U := B) (V := C) (q := 1) (h := t * X + 1)
    (A := t * z ^ 2 + X) (Dp := t * w ^ 2) hX hD one_ne_zero hXY (by ring) rfl hXD.symm
    (by ring) (by ring)
  rw [eX, N4c_conic, ← eX, hl] at key
  have ht : t ≠ 0 := by
    intro h0
    apply mul_ne_zero hX hD
    rw [hXD, h0, zero_mul]
  have hw0 : w ≠ 0 := by
    intro h0
    apply mul_ne_zero hX hD
    rw [hXD, h0, zero_pow two_ne_zero, mul_zero]
  have hfac : X * t ^ 2 * w ^ 2 * (P0 t z B C w - 24 * t * r * w ^ 4) = 0 := by
    have e : X ^ 4 * hessDet (t * z ^ 2) (1 + t * z) t X Y ^ 3 =
        X * (X * hessDet (t * z ^ 2) (1 + t * z) t X Y) ^ 3 := by ring
    rw [hXD] at e
    linear_combination -key + (24 * (1 : F) ^ 2 * r) * e
  have hne : X * t ^ 2 * w ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hX (pow_ne_zero 2 ht)) (pow_ne_zero 2 hw0)
  exact (mul_eq_zero.mp hfac).resolve_left hne

end Alg

/-! ## The polynomial over `ℚ` -/

/-- `P(w) = P₀(w) − 24 t r w⁴` over `ℚ`. -/
def conicPoly (t z B C r : ℚ) : Polynomial ℚ :=
  Polynomial.C (p0 t z) + Polynomial.C (p1 t z B C) * Polynomial.X +
    Polynomial.C (p2 t z B C) * Polynomial.X ^ 2 + Polynomial.C (p3 t z B C) * Polynomial.X ^ 3 +
    Polynomial.C (p4 t C - 24 * t * r) * Polynomial.X ^ 4

theorem conicPoly_natDegree_le (t z B C r : ℚ) : (conicPoly t z B C r).natDegree ≤ 4 := by
  unfold conicPoly
  compute_degree

theorem conicPoly_coeff_zero (t z B C r : ℚ) : (conicPoly t z B C r).coeff 0 = p0 t z := by
  simp [conicPoly, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]

theorem conicPoly_ne_zero {t z B C r : ℚ} (hz : z ≠ 0) (hz1 : z + 1 ≠ 0) (hb : 1 + t * z ≠ 0) :
    conicPoly t z B C r ≠ 0 := by
  intro h0
  have h := conicPoly_coeff_zero t z B C r
  rw [h0, Polynomial.coeff_zero] at h
  have hp : p0 t z ≠ 0 := by
    unfold p0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz))
      (pow_ne_zero 2 hz1)) hb
  exact hp h.symm

theorem aeval_conicPoly {K : Type*} [Field K] [CharZero K] (t z B C r : ℚ) (w : K) :
    Polynomial.aeval w (conicPoly t z B C r) =
      P0 (t : K) (z : K) (B : K) (C : K) w - 24 * (t : K) * (r : K) * w ^ 4 := by
  simp only [conicPoly, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    algebraMap_F]
  simp only [P0, p0, p1, p2, p3, p4]
  push_cast
  ring

/-! ## The degree -/

open scoped IntermediateField in
set_option maxHeartbeats 1000000 in
/-- **The exact conic** (Section 24.10). Let `K` be generated over `ℚ` by `x, y ≠ 1` with
`X = x/(1 - x)`, `Y = y/(1 - y)` and `XY = 1` (that is `σ = x + y − 1 = 0`). For the matrix
`(tz², 1 + tz; 1 + tz, t)` with `z ≠ 0, −1`, `1 + tz ≠ 0`, rational shifts `B, C`, `D ≠ 0` and
`λ₁ = r ∈ ℚ`, `[K : ℚ] ≤ 4`. -/
theorem conic_finrank {K : Type*} [Field K] [CharZero K] {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (tq zq Bq Cq rq : ℚ) (hz : zq ≠ 0) (hz1 : zq + 1 ≠ 0) (hb : 1 + tq * zq ≠ 0)
    (hXY : x / (1 - x) * (y / (1 - y)) = 1)
    (hD : hessDet ((tq : K) * (zq : K) ^ 2) (1 + (tq : K) * (zq : K)) (tq : K) (x / (1 - x))
      (y / (1 - y)) ≠ 0)
    (hl : lam ((tq : K) * (zq : K) ^ 2) (1 + (tq : K) * (zq : K)) (tq : K) (Bq : K) (Cq : K)
      (x / (1 - x)) (y / (1 - y)) 1 = (rq : K)) :
    Module.finrank ℚ K ≤ 4 := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  obtain ⟨X, hXdef⟩ : ∃ X : K, X = x / (1 - x) := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : K, Y = y / (1 - y) := ⟨_, rfl⟩
  rw [← hXdef, ← hYdef] at hXY hD hl
  have hXx : X * (1 - x) = x := by rw [hXdef]; exact div_mul_cancel₀ x h1x
  have hYy : Y * (1 - y) = y := by rw [hYdef]; exact div_mul_cancel₀ y h1y
  have h1X : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have h1X0 : 1 + X ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1X
    exact zero_ne_one h1X
  -- the root
  obtain ⟨w, hw⟩ : ∃ w : K, w = X - (zq : K) := ⟨_, rfl⟩
  have hroot : Polynomial.aeval w (conicPoly tq zq Bq Cq rq) = 0 := by
    rw [aeval_conicPoly, hw]
    exact conic_eq hXY hD hl
  -- `K = ℚ(w)`
  have hX : X ∈ ℚ⟮w⟯ := by
    have e : X = w + (zq : K) := by rw [hw]; ring
    rw [e]
    exact add_mem (IntermediateField.mem_adjoin_simple_self ℚ w) (SubfieldClass.ratCast_mem _ zq)
  have hxm : x ∈ ℚ⟮w⟯ := by
    have e : x = X / (1 + X) := by
      rw [eq_div_iff h1X0]
      linear_combination -hXx
    rw [e]
    exact div_mem hX (add_mem (one_mem _) hX)
  have hym : y ∈ ℚ⟮w⟯ := by
    have e : y = 1 / (1 + X) := by
      rw [eq_div_iff h1X0]
      linear_combination -(X * hYy) + (1 - y) * hXY
    rw [e]
    exact div_mem (one_mem _) (add_mem (one_mem _) hX)
  have htop : ℚ⟮w⟯ = ⊤ := by
    refine eq_top_iff.mpr fun k _ => ?_
    have hk : k ∈ Algebra.adjoin ℚ ({x, y} : Set K) := by
      rw [hgen]
      exact Algebra.mem_top
    have hle : Algebra.adjoin ℚ ({x, y} : Set K) ≤ (ℚ⟮w⟯).toSubalgebra := by
      refine Algebra.adjoin_le fun u hu => ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · exact hxm
      · exact hym
    exact hle hk
  have hp := conicPoly_ne_zero (B := Bq) (C := Cq) (r := rq) hz hz1 hb
  have hint : IsIntegral ℚ w := IsAlgebraic.isIntegral ⟨_, hp, hroot⟩
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint]
  exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ w hp hroot)).trans
    (conicPoly_natDegree_le tq zq Bq Cq rq)

end NahmDR.Conic24
