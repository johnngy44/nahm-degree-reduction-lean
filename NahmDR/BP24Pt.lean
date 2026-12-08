import NahmDR.BP24Base
import NahmDR.BP24Est
import NahmDR.TPoint

/-!
# The boundary pairs: the points at a place

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.17. A
boundary pair at a place is written

  `a = t(ℓ² + εa)`, `b = 1 + t(ℓ + εb)`, `d = t`, `Y = (1 + tQ)/X`, `τB = τ + u` or `u − 1`,
  `τC = 1`,

with `ℓ = u` (`z = 0`) or `u − 1` (`z = −1`, written `z = 1`). The base point is `Q = εa = εb = 0`.
This file sets up the three kinds of points (`ptA` for `KA`, `ptL` for the first-order
computation, `ptZ` for the base), the algebra (`𝔇 = t δ`, `δ_base = (X − ℓ)²/X`) and the sizes.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24

namespace NahmDR.BP

/-! ## Norm helpers -/

theorem nle_add' {x y : C7} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  Excl7.ultra_add_le hx hy

theorem nle_sub' {x y : C7} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact nle_add' hx (by rwa [norm_neg])

theorem nle_mul1 {x y : C7} {r : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ r) : ‖x * y‖ ≤ r := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = ‖y‖ := one_mul _
    _ ≤ r := hy

theorem norm_two_le : ‖(2 : C7)‖ ≤ 1 := by
  have h := TPoint.norm_nat_le_one 2
  simpa using h

theorem norm_neg_two_le : ‖(-2 : C7)‖ ≤ 1 := by
  rw [norm_neg]
  exact norm_two_le

/-! ## The data of a place -/

/-- `ℓ = u` or `u − 1`. -/
def ell (z : ℕ) (u : C7) : C7 := if z = 0 then u else u - 1

/-- `τB = τ + u` or `u − 1`. -/
def tauB (z : ℕ) (u τ : C7) : C7 := if z = 0 then τ + u else u - 1

/-- `δ = 𝔇/t` in the coordinates of a place. -/
def dl (z : ℕ) (t u X Q ea eb : C7) : C7 :=
  X⁻¹ * (ell z u ^ 2 + ea) + X + Q - 2 * (ell z u + eb) +
    t * ((ell z u ^ 2 + ea) * (1 + X⁻¹ * Q) - (ell z u + eb) ^ 2)

/-- The point of `KA`: `a, b − 1, d, XY − 1, 𝔇, Y, X, τB, τ, 1/X`, then `1`. -/
def ptA (a b d D Y X τB τ Xi : C7) : ℕ → C7 :=
  fun k => [a, b - 1, d, X * Y - 1, D, Y, X, τB, τ, Xi].getD k 1

/-- The point of the first-order computation: `X, 1/X, u, τ, t, Q, εa, εb, εR, A₁, A₂, A₃, A₄,
τB`, then `0`. -/
def ptL (X Xi u τ t Q ea eb eR a1 a2 τB : C7) : ℕ → C7 :=
  fun k => [X, Xi, u, τ, t, Q, ea, eb, eR, a1, a2, 1, Q, τB].getD k 0

/-- The point of the base: `t, u, τ, X, X𝔇`, then `0`. -/
def ptZ (t u τ X XD : C7) : ℕ → C7 := fun k => [t, u, τ, X, XD].getD k 0

/-- The actual `a`, `b`, `Y`, `𝔇` of a place (base: `Q = εa = εb = 0`). -/
def aP (z : ℕ) (t u ea : C7) : C7 := t * (ell z u ^ 2 + ea)

def bP (z : ℕ) (t u eb : C7) : C7 := 1 + t * (ell z u + eb)

def yP (t X Q : C7) : C7 := X⁻¹ * (1 + t * Q)

def hP (z : ℕ) (t u X Q ea eb : C7) : C7 := hessDet (aP z t u ea) (bP z t u eb) t X (yP t X Q)

/-- The point of `KA` at a place. -/
def vA (z : ℕ) (t u τ X Q ea eb : C7) : ℕ → C7 :=
  ptA (aP z t u ea) (bP z t u eb) t (hP z t u X Q ea eb) (yP t X Q) X (tauB z u τ) τ X⁻¹

/-- The point of the first-order computation at a place. -/
def wL (z : ℕ) (t u τ X Q ea eb eR : C7) : ℕ → C7 :=
  ptL X X⁻¹ u τ t Q ea eb eR (ell z u ^ 2 + ea) (ell z u + eb) (tauB z u τ)

/-- The point of the base. -/
def wB (z : ℕ) (t u τ X : C7) : ℕ → C7 := ptZ t u τ X (X * hP z t u X 0 0 0)

/-! ## The algebra -/

section Alg

variable {z : ℕ} {t u τ X Q ea eb eR : C7}

theorem hP_eq (hX : X ≠ 0) : hP z t u X Q ea eb = t * dl z t u X Q ea eb := by
  have hXi : X * X⁻¹ = 1 := mul_inv_cancel₀ hX
  unfold hP hessDet aP bP yP dl
  linear_combination (1 + t * Q) * hXi

theorem dl_base (hX : X ≠ 0) : dl z t u X 0 0 0 = (X - ell z u) ^ 2 * X⁻¹ := by
  have hXi : X * X⁻¹ = 1 := mul_inv_cancel₀ hX
  unfold dl
  linear_combination (-(X - 2 * ell z u)) * hXi

theorem dl_sub : dl z t u X Q ea eb - dl z t u X 0 0 0 =
    X⁻¹ * ea + Q + (-2) * eb + t * (ea + (ell z u ^ 2 + ea) * X⁻¹ * Q + (-2 * ell z u) * eb +
      (-eb) * eb) := by
  unfold dl
  ring

theorem eval_ellL (w : ℕ → C7) (z : ℕ) : eval w (ellL z) = ell z (w 2) := by
  unfold ellL ell
  split_ifs
  · exact eval_xL w 2
  · rw [eval_sub, eval_xL, eval_cL, map_one]

theorem eval_bpL (w : ℕ → C7) (z : ℕ) : eval w (bpL z) = tauB z (w 2) (w 3) := by
  unfold bpL tauB
  split_ifs
  · rw [eval_add, eval_xL, eval_xL]
  · rw [eval_sub, eval_xL, eval_cL, map_one]

theorem eval_ellZ (w : ℕ → C7) (z : ℕ) : eval w (ellZ z) = ell z (w 1) := by
  unfold ellZ ell
  split_ifs
  · exact eval_xZ w 1
  · rw [eval_sub, eval_xZ, eval_cZ, map_one]

theorem eval_bpZ (w : ℕ → C7) (z : ℕ) : eval w (bpZ z) = tauB z (w 1) (w 2) := by
  unfold bpZ tauB
  split_ifs
  · rw [eval_add, eval_xZ, eval_xZ, add_comm]
  · rw [eval_sub, eval_xZ, eval_cZ, map_one]

/-! ### The coordinates of the points -/

theorem wL0 : wL z t u τ X Q ea eb eR 0 = X := rfl
theorem wL1 : wL z t u τ X Q ea eb eR 1 = X⁻¹ := rfl
theorem wL2 : wL z t u τ X Q ea eb eR 2 = u := rfl
theorem wL3 : wL z t u τ X Q ea eb eR 3 = τ := rfl
theorem wL4 : wL z t u τ X Q ea eb eR 4 = t := rfl
theorem wL5 : wL z t u τ X Q ea eb eR 5 = Q := rfl
theorem wL6 : wL z t u τ X Q ea eb eR 6 = ea := rfl
theorem wL7 : wL z t u τ X Q ea eb eR 7 = eb := rfl
theorem wL8 : wL z t u τ X Q ea eb eR 8 = eR := rfl
theorem wL9 : wL z t u τ X Q ea eb eR 9 = ell z u ^ 2 + ea := rfl
theorem wL10 : wL z t u τ X Q ea eb eR 10 = ell z u + eb := rfl
theorem wL11 : wL z t u τ X Q ea eb eR 11 = 1 := rfl
theorem wL12 : wL z t u τ X Q ea eb eR 12 = Q := rfl
theorem wL13 : wL z t u τ X Q ea eb eR 13 = tauB z u τ := rfl

theorem wL_big {k : ℕ} (hk : 14 ≤ k) : wL z t u τ X Q ea eb eR k = 0 :=
  List.getD_eq_default _ _ (by simpa using hk)

theorem vA_big {k : ℕ} (hk : 10 ≤ k) : vA z t u τ X Q ea eb k = 1 :=
  List.getD_eq_default _ _ (by simpa using hk)

theorem wB_big {k : ℕ} (hk : 5 ≤ k) : wB z t u τ X k = 0 :=
  List.getD_eq_default _ _ (by simpa using hk)

/-- `δ` is `sDel` at the first-order point. -/
theorem eval_sDel : eval (wL z t u τ X Q ea eb eR) (sDel z) = dl z t u X Q ea eb := by
  simp only [sDel, eval_add, eval_sub, eval_mul, eval_smul, eval_xL, eval_cL, eval_ellL,
    map_one, wL0, wL1, wL2, wL4, wL5, wL6, wL7]
  unfold dl
  have h2 : algebraMap ℚ C7 2 = 2 := by simp
  rw [h2]
  ring

theorem eval_sR : eval (wL z t u τ X Q ea eb eR) sR = 1 / 2 + t * τ ^ 2 / 24 + eR := by
  simp only [sR, eval_add, eval_mul, eval_smul, eval_xL, eval_cL, wL3, wL4, wL8]
  have h1 : algebraMap ℚ C7 (1 / 2) = 1 / 2 := by simp
  have h2 : algebraMap ℚ C7 (1 / 24) = 1 / 24 := by simp
  rw [h1, h2]
  ring

theorem eval_sRs : eval (wB z t u τ X) sRs = 1 / 2 + t * τ ^ 2 / 24 := by
  simp only [sRs, eval_add, eval_mul, eval_smul, eval_xZ, eval_cZ]
  have h1 : algebraMap ℚ C7 (1 / 2) = 1 / 2 := by simp
  have h2 : algebraMap ℚ C7 (1 / 24) = 1 / 24 := by simp
  rw [h1, h2]
  have e0 : wB z t u τ X 0 = t := rfl
  have e2 : wB z t u τ X 2 = τ := rfl
  rw [e0, e2]
  ring

end Alg

/-! ## A place -/

/-- **A place of a boundary pair**, with the sizes `μ` (of `t, u, τ`) and `s` (of the
first-order variables and of `uτ`). -/
structure Place (z : ℕ) (t u τ X Q ea eb eR : C7) (μ s : ℝ) : Prop where
  hX : ‖X‖ = 1
  hXl : ‖X - ell z u‖ = 1
  ht0 : t ≠ 0
  hτ0 : τ ≠ 0
  ht : ‖t‖ ≤ μ
  hu : ‖u‖ ≤ μ
  hτ : ‖τ‖ ≤ μ
  hQ : ‖Q‖ ≤ s
  hea : ‖ea‖ ≤ s
  heb : ‖eb‖ ≤ s
  heR : ‖eR‖ ≤ s
  huτ : ‖u * τ‖ ≤ s
  hs0 : 0 ≤ s
  hsμ : s ≤ μ
  hμ1 : μ < 1

namespace Place

variable {z : ℕ} {t u τ X Q ea eb eR : C7} {μ s : ℝ} (P : Place z t u τ X Q ea eb eR μ s)
include P

theorem hX0 : X ≠ 0 := fun h => by have := P.hX; rw [h, norm_zero] at this; norm_num at this

theorem hXi : ‖X⁻¹‖ = 1 := by rw [norm_inv, P.hX, inv_one]

theorem hμ0 : 0 ≤ μ := P.hs0.trans P.hsμ

theorem hs1 : s ≤ 1 := P.hsμ.trans P.hμ1.le

theorem ht1 : ‖t‖ ≤ 1 := P.ht.trans P.hμ1.le

theorem hu1 : ‖u‖ ≤ 1 := P.hu.trans P.hμ1.le

theorem hτ1 : ‖τ‖ ≤ 1 := P.hτ.trans P.hμ1.le

theorem hl1 : ‖ell z u‖ ≤ 1 := by
  unfold ell
  split_ifs
  · exact P.hu1
  · exact nle_sub' P.hu1 (by rw [norm_one])

theorem hB1 : ‖tauB z u τ‖ ≤ 1 := by
  unfold tauB
  split_ifs
  · exact nle_add' P.hτ1 P.hu1
  · exact nle_sub' P.hu1 (by rw [norm_one])

theorem hl2 : ‖ell z u ^ 2‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) P.hl1

theorem ha1 (e : C7) (he : ‖e‖ ≤ s) : ‖ell z u ^ 2 + e‖ ≤ 1 := nle_add' P.hl2 (he.trans P.hs1)

theorem ha2 (e : C7) (he : ‖e‖ ≤ s) : ‖ell z u + e‖ ≤ 1 := nle_add' P.hl1 (he.trans P.hs1)

/-- `‖δ − δ_base‖ ≤ s`. -/
theorem dl_sub_le : ‖dl z t u X Q ea eb - dl z t u X 0 0 0‖ ≤ s := by
  rw [dl_sub]
  have hXi1 : ‖X⁻¹‖ ≤ 1 := le_of_eq P.hXi
  have hc : ‖(ell z u ^ 2 + ea) * X⁻¹‖ ≤ 1 := by
    rw [norm_mul]; exact mul_le_one₀ (P.ha1 ea P.hea) (norm_nonneg _) hXi1
  have h2l : ‖-2 * ell z u‖ ≤ 1 := by
    rw [norm_mul]; exact mul_le_one₀ norm_neg_two_le (norm_nonneg _) P.hl1
  have hneb : ‖-eb‖ ≤ 1 := by rw [norm_neg]; exact P.heb.trans P.hs1
  refine nle_add' (nle_add' (nle_add' (nle_mul1 hXi1 P.hea) P.hQ)
    (nle_mul1 norm_neg_two_le P.heb)) (nle_mul1 P.ht1 ?_)
  refine nle_add' (nle_add' (nle_add' P.hea (nle_mul1 hc P.hQ)) (nle_mul1 h2l P.heb))
    (nle_mul1 hneb P.heb)

theorem dl_base_norm : ‖dl z t u X 0 0 0‖ = 1 := by
  rw [dl_base P.hX0, norm_mul, norm_pow, P.hXl, P.hXi]
  norm_num

theorem dl_le : ‖dl z t u X Q ea eb‖ ≤ 1 := by
  have e : dl z t u X Q ea eb = dl z t u X 0 0 0 + (dl z t u X Q ea eb - dl z t u X 0 0 0) := by
    ring
  rw [e]
  exact nle_add' (le_of_eq P.dl_base_norm) (P.dl_sub_le.trans P.hs1)

theorem dl_ne : dl z t u X Q ea eb ≠ 0 := by
  intro h
  have := P.dl_sub_le
  rw [h, zero_sub, norm_neg, P.dl_base_norm] at this
  linarith [P.hs1, P.hsμ, P.hμ1]

theorem hP_ne : hP z t u X Q ea eb ≠ 0 := by
  rw [hP_eq P.hX0]
  exact mul_ne_zero P.ht0 P.dl_ne

/-- The base point is a place too. -/
theorem base : Place z t u τ X 0 0 0 0 μ s where
  hX := P.hX
  hXl := P.hXl
  ht0 := P.ht0
  hτ0 := P.hτ0
  ht := P.ht
  hu := P.hu
  hτ := P.hτ
  hQ := by rw [norm_zero]; exact P.hs0
  hea := by rw [norm_zero]; exact P.hs0
  heb := by rw [norm_zero]; exact P.hs0
  heR := by rw [norm_zero]; exact P.hs0
  huτ := P.huτ
  hs0 := P.hs0
  hsμ := P.hsμ
  hμ1 := P.hμ1

/-! ### The chart of `KA` -/

theorem chartA : ChartA (vA z t u τ X Q ea eb) (aP z t u ea) (bP z t u eb) t
    (tauB z u τ / τ) τ⁻¹ X (yP t X Q) τ where
  h0 := rfl
  h1 := rfl
  h2 := rfl
  h3 := rfl
  h4 := rfl
  h5 := rfl
  h6 := rfl
  h7 := by
    show tauB z u τ = τ * (tauB z u τ / τ)
    rw [mul_comm, div_mul_cancel₀ _ P.hτ0]
  h8 := rfl
  h9 := mul_inv_cancel₀ P.hX0
  hC := mul_inv_cancel₀ P.hτ0

/-- The sizes of the point of `KA`. -/
theorem vA_le : ∀ k, ‖vA z t u τ X Q ea eb k‖ ≤ sigA ‖t‖ k := by
  intro k
  have hYle : ‖yP t X Q‖ ≤ 1 := by
    unfold yP
    exact nle_mul1 (le_of_eq P.hXi) (nle_add' (by rw [norm_one]) (nle_mul1 P.ht1
      (P.hQ.trans P.hs1)))
  by_cases hk : k < 10
  · interval_cases k
    · show ‖aP z t u ea‖ ≤ ‖t‖
      unfold aP
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (P.ha1 ea P.hea)
    · show ‖bP z t u eb - 1‖ ≤ ‖t‖
      unfold bP
      rw [add_sub_cancel_left, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (P.ha2 eb P.heb)
    · exact le_rfl
    · show ‖X * yP t X Q - 1‖ ≤ ‖t‖
      have e : X * yP t X Q - 1 = t * Q := by
        unfold yP
        have := mul_inv_cancel₀ P.hX0
        linear_combination (1 + t * Q) * this
      rw [e, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (P.hQ.trans P.hs1)
    · show ‖hP z t u X Q ea eb‖ ≤ ‖t‖
      rw [hP_eq P.hX0, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) P.dl_le
    · exact hYle
    · exact le_of_eq P.hX
    · exact P.hB1
    · exact P.hτ1
    · exact le_of_eq P.hXi
  · rw [vA_big (by omega)]
    unfold sigA
    rw [if_neg (by omega), norm_one]

/-- The two points of `KA` (place and base) differ by `‖t‖ s` in the small variables. -/
theorem vA_sub : ∀ k, ‖vA z t u τ X Q ea eb k - vA z t u τ X 0 0 0 k‖ ≤ sigA ‖t‖ k * s := by
  intro k
  have hs := P.hs0
  have ht0 := norm_nonneg t
  by_cases hk : k < 10
  · interval_cases k
    · show ‖aP z t u ea - aP z t u 0‖ ≤ ‖t‖ * s
      have e : aP z t u ea - aP z t u 0 = t * ea := by unfold aP; ring
      rw [e, norm_mul]
      exact mul_le_mul_of_nonneg_left P.hea ht0
    · show ‖(bP z t u eb - 1) - (bP z t u 0 - 1)‖ ≤ ‖t‖ * s
      have e : (bP z t u eb - 1) - (bP z t u 0 - 1) = t * eb := by unfold bP; ring
      rw [e, norm_mul]
      exact mul_le_mul_of_nonneg_left P.heb ht0
    · show ‖t - t‖ ≤ ‖t‖ * s
      rw [sub_self, norm_zero]; exact mul_nonneg ht0 hs
    · show ‖(X * yP t X Q - 1) - (X * yP t X 0 - 1)‖ ≤ ‖t‖ * s
      have e : (X * yP t X Q - 1) - (X * yP t X 0 - 1) = t * Q * (X * X⁻¹) := by
        unfold yP; ring
      rw [e, mul_inv_cancel₀ P.hX0, mul_one, norm_mul]
      exact mul_le_mul_of_nonneg_left P.hQ ht0
    · show ‖hP z t u X Q ea eb - hP z t u X 0 0 0‖ ≤ ‖t‖ * s
      rw [hP_eq P.hX0, hP_eq P.hX0, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left P.dl_sub_le ht0
    · show ‖yP t X Q - yP t X 0‖ ≤ 1 * s
      have e : yP t X Q - yP t X 0 = X⁻¹ * (t * Q) := by unfold yP; ring
      rw [e, one_mul]
      exact nle_mul1 (le_of_eq P.hXi) (nle_mul1 P.ht1 P.hQ)
    · show ‖X - X‖ ≤ 1 * s
      rw [sub_self, norm_zero, one_mul]; exact hs
    · show ‖tauB z u τ - tauB z u τ‖ ≤ 1 * s
      rw [sub_self, norm_zero, one_mul]; exact hs
    · show ‖τ - τ‖ ≤ 1 * s
      rw [sub_self, norm_zero, one_mul]; exact hs
    · show ‖X⁻¹ - X⁻¹‖ ≤ 1 * s
      rw [sub_self, norm_zero, one_mul]; exact hs
  · rw [vA_big (by omega), vA_big (by omega), sub_self, norm_zero]
    unfold sigA
    rw [if_neg (by omega), one_mul]
    exact hs

/-! ### The first-order point -/

theorem wL_le : ∀ k, ‖wL z t u τ X Q ea eb eR k‖ ≤ sigL μ s k := by
  intro k
  by_cases hk : k < 14
  · interval_cases k
    · show ‖X‖ ≤ 1; exact le_of_eq P.hX
    · show ‖X⁻¹‖ ≤ 1; exact le_of_eq P.hXi
    · show ‖u‖ ≤ μ; exact P.hu
    · show ‖τ‖ ≤ μ; exact P.hτ
    · show ‖t‖ ≤ μ; exact P.ht
    · show ‖Q‖ ≤ s; exact P.hQ
    · show ‖ea‖ ≤ s; exact P.hea
    · show ‖eb‖ ≤ s; exact P.heb
    · show ‖eR‖ ≤ s; exact P.heR
    · show ‖ell z u ^ 2 + ea‖ ≤ 1; exact P.ha1 ea P.hea
    · show ‖ell z u + eb‖ ≤ 1; exact P.ha2 eb P.heb
    · show ‖(1 : C7)‖ ≤ 1; rw [norm_one]
    · show ‖Q‖ ≤ 1; exact P.hQ.trans P.hs1
    · show ‖tauB z u τ‖ ≤ 1; exact P.hB1
  · rw [wL_big (by omega), norm_zero]
    exact sigL_nonneg P.hs0 P.hsμ k

theorem wL_agree {k : ℕ} (hk : k ≤ 4) :
    wL z t u τ X Q ea eb eR k = wL z t u τ X 0 0 0 0 k := by
  interval_cases k <;> rfl

theorem wL_base_e {k : ℕ} (h5 : 5 ≤ k) (h8 : k ≤ 8) : wL z t u τ X 0 0 0 0 k = 0 := by
  interval_cases k <;> rfl

theorem wL_sub {k : ℕ} (hk : 9 ≤ k) :
    ‖wL z t u τ X Q ea eb eR k - wL z t u τ X 0 0 0 0 k‖ ≤ s := by
  by_cases hk' : k < 14
  · interval_cases k
    · show ‖(ell z u ^ 2 + ea) - (ell z u ^ 2 + 0)‖ ≤ s
      rw [add_zero, add_sub_cancel_left]; exact P.hea
    · show ‖(ell z u + eb) - (ell z u + 0)‖ ≤ s
      rw [add_zero, add_sub_cancel_left]; exact P.heb
    · show ‖(1 : C7) - 1‖ ≤ s
      rw [sub_self, norm_zero]; exact P.hs0
    · show ‖Q - 0‖ ≤ s
      rw [sub_zero]; exact P.hQ
    · show ‖tauB z u τ - tauB z u τ‖ ≤ s
      rw [sub_self, norm_zero]; exact P.hs0
  · rw [wL_big (by omega), wL_big (by omega), sub_self, norm_zero]
    exact P.hs0

/-! ### The base point -/

theorem wB_le : ∀ k, ‖wB z t u τ X k‖ ≤ 1 := by
  intro k
  by_cases hk : k < 5
  · interval_cases k
    · exact P.ht1
    · exact P.hu1
    · exact P.hτ1
    · exact le_of_eq P.hX
    · show ‖X * hP z t u X 0 0 0‖ ≤ 1
      rw [hP_eq P.hX0, norm_mul, norm_mul, P.hX, P.dl_base_norm, one_mul, mul_one]
      exact P.ht1
  · rw [wB_big (by omega), norm_zero]
    exact zero_le_one

theorem chartZ : ChartZ (wB z t u τ X) z t u τ X (ell z u) (tauB z u τ / τ) τ⁻¹ where
  h0 := rfl
  h1 := rfl
  h2 := rfl
  h3 := rfl
  h4 := by
    show X * hP z t u X 0 0 0 = X * hessDet (t * ell z u ^ 2) (1 + t * ell z u) t X X⁻¹
    unfold hP aP bP yP
    simp
  hX := P.hX0
  hl := eval_ellZ _ z
  hB := by
    rw [eval_bpZ]
    show τ * (tauB z u τ / τ) = tauB z u τ
    rw [mul_comm, div_mul_cancel₀ _ P.hτ0]
  hC := mul_inv_cancel₀ P.hτ0

end Place

end NahmDR.BP
