import NahmDR.BP24Tay
import NahmDR.FP24Res
import NahmDR.FP24Der

/-!
# The five flat pairs: the Taylor expansion of the reduced rows

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 24.13 and
24.14 (as `BP24Tay.lean` for the boundary pairs): the analytic half of the uniqueness of the
lift. The general tools (`dval`, `norm_taylor`, `bsm_bound`, `csm_bound`, `tred_bound`, `elim_dq`,
`elim_jac`, `horner_O7'`) are those of `BP24Tay.lean`.

* `mainE_split`: at a place, with `p = (εa, εb, εR, τ) ≈ c · η`, the main part of the equation
  `Eᵢ` is `c · Tred + Bsm + Csm`, where
  `Tred = X^{e₀}(η_ρ P_K + (Q/c) P_N + η_a P_a + η_b P_b + η_R P_R)` is the reduced row and
  `Bsm`, `Csm` collect the terms divisible by `7` and the errors of the direction.
* `tred_taylor`: the first-order expansion of `Tred` in `(X, Q/c)`.
* `jac_sh`: the Jacobian relations for the rows multiplied by `X^{e₀}` are contradictory
  (`jac_zero` after removing the unit `X^{e₀}`).

Generated from `BP24Tay.lean` by `tools/fp24/gentay.py`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.BP

namespace NahmDR.FP

/-! ## The Jacobian of the shifted rows -/

section JacSh

variable {R : Type*} [CommRing R] [IsDomain R] [CharP R 7]

theorem fev_shN0_ne {z : ℕ} (hz : z ∈ [1, 2, 3, 4, 5]) {x : R} (hx0 : x ≠ 0)
    (hxz : x - (z : R) ≠ 0) (e : ℕ) :
    fev (List.replicate e 0 ++ toF (shiftF z) (fN z 0)) x ≠ 0 := by
  rw [fev_sh]
  exact mul_ne_zero (pow_ne_zero _ hx0) (colN0_ne hz hx0 hxz)

/-- **The Jacobian of the rows multiplied by `xᵉ`.** With the reduced rows, the relations
`N̄₀ J̄ₖ = N̄ₖ J̄₀` for the shifted lists are those of `jac_zero` multiplied by `x^{2e}`. -/
theorem jac_sh {z : ℕ} (hz : z ∈ [1, 2, 3, 4, 5]) {η0 η1 η2 η3 : ℕ} (hη : [η0, η1, η2, η3] ∈ dirsB)
    {x w : R} (hx0 : x ≠ 0) (hx1 : 1 + x ≠ 0) (hxz : x - (z : R) ≠ 0)
    (hrow : ∀ i, i < 4 → fev (colNF z i) x * w + fev (rowLF z i [η0, η1, η2, η3]) x = 0) (e : ℕ)
    (hj : ∀ k, k < 4 →
      fev (List.replicate e 0 ++ toF (shiftF z) (fN z 0)) x *
          (w * fdev (List.replicate e 0 ++ toF (shiftF z) (fN z k)) x +
            (η3 : R) * fdev (List.replicate e 0 ++ toF (shiftF z) (fK z k)) x +
            (η0 : R) * fdev (List.replicate e 0 ++ toF (shiftF z) (fLa z k)) x +
            (η1 : R) * fdev (List.replicate e 0 ++ toF (shiftF z) (fLb z k)) x +
            (η2 : R) * fdev (List.replicate e 0 ++ toF (shiftF z) (fLR z k)) x) =
        fev (List.replicate e 0 ++ toF (shiftF z) (fN z k)) x *
          (w * fdev (List.replicate e 0 ++ toF (shiftF z) (fN z 0)) x +
            (η3 : R) * fdev (List.replicate e 0 ++ toF (shiftF z) (fK z 0)) x +
            (η0 : R) * fdev (List.replicate e 0 ++ toF (shiftF z) (fLa z 0)) x +
            (η1 : R) * fdev (List.replicate e 0 ++ toF (shiftF z) (fLb z 0)) x +
            (η2 : R) * fdev (List.replicate e 0 ++ toF (shiftF z) (fLR z 0)) x)) : False := by
  refine jac_zero hz hη hx0 hx1 hxz hrow fun k hk => ?_
  have h := hj k hk
  have r0 : fev (toF (shiftF z) (fN z 0)) x * w + fev (rowLF z 0 [η0, η1, η2, η3]) x = 0 :=
    hrow 0 (by norm_num)
  have rk : fev (toF (shiftF z) (fN z k)) x * w + fev (rowLF z k [η0, η1, η2, η3]) x = 0 :=
    hrow k hk
  rw [fev_rowL] at r0 rk
  simp only [fev_sh, fdev_sh] at h
  show fev (toF (shiftF z) (fN z 0)) x * (w * fdev (toF (shiftF z) (fN z k)) x +
      fdev (rowLF z k [η0, η1, η2, η3]) x) =
    fev (toF (shiftF z) (fN z k)) x * (w * fdev (toF (shiftF z) (fN z 0)) x +
      fdev (rowLF z 0 [η0, η1, η2, η3]) x)
  rw [fdev_rowL, fdev_rowL]
  have hxe : x ^ e * x ^ e ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ hx0)
  refine mul_left_cancel₀ hxe ?_
  linear_combination h - (x ^ e * fev (toF (shiftF z) (fN z 0)) x * cE x e) * rk +
    (x ^ e * fev (toF (shiftF z) (fN z k)) x * cE x e) * r0

end JacSh

/-! ## The reduced rows over `C7` -/

/-- The coefficient list of `X^{e₀} P(X)`, `e₀ = s − 50`. -/
def shI (z : ℕ) (lit : List (ℕ × ℕ)) : List ℤ :=
  (List.replicate (shiftF z - 50) 0 ++ toF (shiftF z) lit).map Int.ofNat

/-- `X^{e₀} P(X)`. -/
def hv (z : ℕ) (lit : List (ℕ × ℕ)) (X : C7) : C7 := hornerVal X (shI z lit)

/-- The derivative of `X^{e₀} P(X)`. -/
def dv (z : ℕ) (lit : List (ℕ × ℕ)) (X : C7) : C7 := dval X (shI z lit)

theorem hv_eq (z : ℕ) (lit : List (ℕ × ℕ)) (X : C7) :
    hv z lit X = X ^ (shiftF z - 50) * hornerVal X ((toF (shiftF z) lit).map Int.ofNat) :=
  hornerVal_sh_nat X _ _

theorem norm_hv_le {X : C7} (hX : ‖X‖ ≤ 1) (z : ℕ) (lit : List (ℕ × ℕ)) : ‖hv z lit X‖ ≤ 1 :=
  UFlat.hornerVal_le hX _

theorem norm_hv_sub {X X' : C7} (hX : ‖X‖ ≤ 1) (hX' : ‖X'‖ ≤ 1) (z : ℕ)
    (lit : List (ℕ × ℕ)) : ‖hv z lit X' - hv z lit X‖ ≤ ‖X' - X‖ :=
  UFlat.hornerVal_sub_le hX' hX _

/-- The reduced row `η_ρ K + q N + η_a L_a + η_b L_b + η_R L_R` (times `X^{e₀}`). -/
def Tred (z i η0 η1 η2 η3 : ℕ) (X q : C7) : C7 :=
  (η3 : C7) * hv z (fK z i) X + q * hv z (fN z i) X + (η0 : C7) * hv z (fLa z i) X +
    (η1 : C7) * hv z (fLb z i) X + (η2 : C7) * hv z (fLR z i) X

/-- The derivative of the reduced row in `X`. -/
def Jred (z i η0 η1 η2 η3 : ℕ) (X q : C7) : C7 :=
  q * dv z (fN z i) X + (η3 : C7) * dv z (fK z i) X + (η0 : C7) * dv z (fLa z i) X +
    (η1 : C7) * dv z (fLb z i) X + (η2 : C7) * dv z (fLR z i) X

/-- **The first-order expansion of the reduced row.** -/
theorem tred_taylor {X X' q q' : C7} {rh : ℝ} (hX : ‖X‖ ≤ 1) (hX' : ‖X'‖ ≤ 1) (hq : ‖q‖ ≤ 1)
    (hd : ‖X' - X‖ ≤ rh) (hdq : ‖q' - q‖ ≤ rh) (z i η0 η1 η2 η3 : ℕ) :
    ‖Tred z i η0 η1 η2 η3 X' q' - Tred z i η0 η1 η2 η3 X q -
      ((q' - q) * hv z (fN z i) X + (X' - X) * Jred z i η0 η1 η2 η3 X q)‖ ≤ rh * ‖X' - X‖ := by
  unfold Tred Jred hv dv
  exact norm_taylor_comb hX hX' hq hd hdq (shI z (fN z i)) (shI z (fK z i))
    (shI z (fLa z i)) (shI z (fLb z i)) (shI z (fLR z i)) η0 η1 η2 η3

/-- The reduced row and its derivative, in the unit disc and in the residue ring. -/
theorem tred_O7 {X q : C7} {XO qO : O7} (hXO : (XO : C7) = X) (hqO : (qO : C7) = q)
    (z i η0 η1 η2 η3 : ℕ) :
    ∃ NO JO : O7, (NO : C7) = hv z (fN z i) X ∧ (JO : C7) = Jred z i η0 η1 η2 η3 X q ∧
      res NO = fev (List.replicate (shiftF z - 50) 0 ++ toF (shiftF z) (fN z i)) (res XO) ∧
      res JO =
        res qO * fdev (List.replicate (shiftF z - 50) 0 ++ toF (shiftF z) (fN z i)) (res XO) +
          (η3 : k7) *
            fdev (List.replicate (shiftF z - 50) 0 ++ toF (shiftF z) (fK z i)) (res XO) +
          (η0 : k7) *
            fdev (List.replicate (shiftF z - 50) 0 ++ toF (shiftF z) (fLa z i)) (res XO) +
          (η1 : k7) *
            fdev (List.replicate (shiftF z - 50) 0 ++ toF (shiftF z) (fLb z i)) (res XO) +
          (η2 : k7) *
            fdev (List.replicate (shiftF z - 50) 0 ++ toF (shiftF z) (fLR z i)) (res XO) := by
  obtain ⟨HN, DN, hHN, rHN, hDN, rDN⟩ :=
    horner_O7' hXO (List.replicate (shiftF z - 50) 0 ++ toF (shiftF z) (fN z i))
  obtain ⟨HK, DK, hHK, rHK, hDK, rDK⟩ :=
    horner_O7' hXO (List.replicate (shiftF z - 50) 0 ++ toF (shiftF z) (fK z i))
  obtain ⟨HA, DA, hHA, rHA, hDA, rDA⟩ :=
    horner_O7' hXO (List.replicate (shiftF z - 50) 0 ++ toF (shiftF z) (fLa z i))
  obtain ⟨HB, DB, hHB, rHB, hDB, rDB⟩ :=
    horner_O7' hXO (List.replicate (shiftF z - 50) 0 ++ toF (shiftF z) (fLb z i))
  obtain ⟨HR, DR, hHR, rHR, hDR, rDR⟩ :=
    horner_O7' hXO (List.replicate (shiftF z - 50) 0 ++ toF (shiftF z) (fLR z i))
  refine ⟨HN, qO * DN + (η3 : O7) * DK + (η0 : O7) * DA + (η1 : O7) * DB + (η2 : O7) * DR, hHN,
    ?_, rHN, ?_⟩
  · have hJ : O7.subtype (qO * DN + (η3 : O7) * DK + (η0 : O7) * DA + (η1 : O7) * DB +
        (η2 : O7) * DR) = Jred z i η0 η1 η2 η3 X q := by
      unfold Jred dv shI
      simp only [map_add, map_mul, map_natCast]
      simp only [sub_apply, hqO, hDN, hDK, hDA, hDB, hDR]
    rw [← sub_apply]
    exact hJ
  · simp only [RingHom.map_add res, RingHom.map_mul res, map_natCast res, rDN, rDK, rDA, rDB,
      rDR]

/-! ## The main part of an equation at a place -/

/-- The polynomial, divisible by `7`, comparing the coefficient of the first-order variable `k`
with `X^{e₀} P(X)`. -/
def smL (z k : ℕ) (L : QPoly) (lit : List (ℕ × ℕ)) : QPoly :=
  normalize (sub (cancelL (groupAt k 1 L))
    (mul (pow nvL (xL 0) (shiftF z - 50)) (liftF nvL 0 (toF (shiftF z) lit))))

/-- The polynomial, divisible by `7`, comparing the base coefficient with `X^{4j+e₀} P_K(X)`. -/
def smK (z i : ℕ) : QPoly :=
  normalize (sub (kbarF (i + 1) (baseEF z i))
    (mul (pow nvZ (xZ 3) (4 * (i + 1) + shiftF z - 50))
      (liftF nvZ 3 (toF (shiftF z) (fK z i)))))

theorem res_of' {z i : ℕ} (hi : i ≤ 3) (hz : z ∈ [1, 2, 3, 4, 5]) :
    smallOK (smL z 5 (linEF z i (KA (i + 1))).1 (fN z i)) = true ∧
      smallOK (smL z 6 (linEF z i (KA (i + 1))).1 (fLa z i)) = true ∧
      smallOK (smL z 7 (linEF z i (KA (i + 1))).1 (fLb z i)) = true ∧
      smallOK (smL z 8 (linEF z i (KA (i + 1))).1 (fLR z i)) = true ∧
      smallOK (smK z i) = true :=
  res_of hi hz

theorem eval_smL (w : ℕ → C7) (hc : w 0 * w 1 = 1) (z k : ℕ) (L : QPoly)
    (lit : List (ℕ × ℕ)) :
    eval w (smL z k L lit) = eval w (groupAt k 1 L) -
      w 0 ^ (shiftF z - 50) * hornerVal (w 0) ((toF (shiftF z) lit).map Int.ofNat) := by
  unfold smL
  rw [eval_normalize, eval_sub, eval_cancelL w hc, eval_mul, eval_pow, eval_xL, liftF,
    eval_hornerQ, eval_var]

theorem eval_smK (w : ℕ → C7) (z i : ℕ) :
    eval w (smK z i) = eval w (kbarF (i + 1) (baseEF z i)) -
      w 3 ^ (4 * (i + 1) + shiftF z - 50) *
        hornerVal (w 3) ((toF (shiftF z) (fK z i)).map Int.ofNat) := by
  unfold smK
  rw [eval_normalize, eval_sub, eval_mul, eval_pow, eval_xZ, liftF, eval_hornerQ, eval_var]

/-- The main part of the equation `Eᵢ` at a place. -/
def mainE (z i : ℕ) (t u τ X Q ea eb eR : C7) : C7 :=
  τ * (X ^ (4 * (i + 1)))⁻¹ * eval (wB z t u τ X) (kbarF (i + 1) (baseEF z i)) +
    eval (wL z t u τ X Q ea eb eR) (linEF z i (KA (i + 1))).1

/-- The terms of the main part that are divisible by `7`. -/
def Bsm (z i : ℕ) (t u τ X Q ea eb eR : C7) : C7 :=
  τ * (X ^ (4 * (i + 1)))⁻¹ * eval (wB z t u τ X) (smK z i) +
    Q * eval (wL z t u τ X Q ea eb eR) (smL z 5 (linEF z i (KA (i + 1))).1 (fN z i)) +
    ea * eval (wL z t u τ X Q ea eb eR) (smL z 6 (linEF z i (KA (i + 1))).1 (fLa z i)) +
    eb * eval (wL z t u τ X Q ea eb eR) (smL z 7 (linEF z i (KA (i + 1))).1 (fLb z i)) +
    eR * eval (wL z t u τ X Q ea eb eR) (smL z 8 (linEF z i (KA (i + 1))).1 (fLR z i))

/-- The errors of the direction `p ≈ c · η`. -/
def Csm (z i η0 η1 η2 η3 : ℕ) (c ρ ea eb eR X : C7) : C7 :=
  (ρ - c * (η3 : C7)) * hv z (fK z i) X + (ea - c * (η0 : C7)) * hv z (fLa z i) X +
    (eb - c * (η1 : C7)) * hv z (fLb z i) X + (eR - c * (η2 : C7)) * hv z (fLR z i) X

/-- **The main part of an equation at a place** is `c` times the reduced row, up to the terms
divisible by `7` and the errors of the direction. -/
theorem mainE_split {z : ℕ} {t u τ X Q ea eb eR : C7} {μ s : ℝ}
    (P : Place z t u τ X Q ea eb eR μ s) {i : ℕ} (hi : i ≤ 3) (hz : z ∈ [1, 2, 3, 4, 5]) {c : C7}
    (hc0 : c ≠ 0) (η0 η1 η2 η3 : ℕ) :
    mainE z i t u τ X Q ea eb eR = c * Tred z i η0 η1 η2 η3 X (Q / c) +
      Bsm z i t u τ X Q ea eb eR + Csm z i η0 η1 η2 η3 c τ ea eb eR X := by
  have hsh := shiftF_ge hz
  have hXi : wL z t u τ X Q ea eb eR 0 * wL z t u τ X Q ea eb eR 1 = 1 := mul_inv_cancel₀ P.hX0
  have hedeg : ∀ m ∈ (linEF z i (KA (i + 1))).1, edeg m.1 = 1 := by
    intro m hm
    rw [linE_fst] at hm
    simpa using (List.mem_filter.mp hm).2
  have e3 : wB z t u τ X 3 = X := rfl
  have heK : 4 * (i + 1) + shiftF z - 50 = 4 * (i + 1) + (shiftF z - 50) := by omega
  have h2 : c * (Q / c) = Q := by rw [mul_comm, div_mul_cancel₀ Q hc0]
  unfold mainE Bsm Csm Tred
  rw [eval_split4 (wL z t u τ X Q ea eb eR) _ hedeg, wL5, wL6, wL7, wL8, eval_smK, e3, heK,
    pow_add, eval_smL _ hXi, eval_smL _ hXi, eval_smL _ hXi, eval_smL _ hXi, wL0, hv_eq, hv_eq,
    hv_eq, hv_eq, hv_eq]
  generalize eval (wB z t u τ X) (kbarF (i + 1) (baseEF z i)) = kb
  generalize eval (wL z t u τ X Q ea eb eR) (groupAt 5 1 (linEF z i (KA (i + 1))).1) = g5
  generalize eval (wL z t u τ X Q ea eb eR) (groupAt 6 1 (linEF z i (KA (i + 1))).1) = g6
  generalize eval (wL z t u τ X Q ea eb eR) (groupAt 7 1 (linEF z i (KA (i + 1))).1) = g7
  generalize eval (wL z t u τ X Q ea eb eR) (groupAt 8 1 (linEF z i (KA (i + 1))).1) = g8
  generalize hornerVal X ((toF (shiftF z) (fK z i)).map Int.ofNat) = HK
  generalize hornerVal X ((toF (shiftF z) (fN z i)).map Int.ofNat) = HN
  generalize hornerVal X ((toF (shiftF z) (fLa z i)).map Int.ofNat) = HA
  generalize hornerVal X ((toF (shiftF z) (fLb z i)).map Int.ofNat) = HB
  generalize hornerVal X ((toF (shiftF z) (fLR z i)).map Int.ofNat) = HR
  have h1 : (X ^ (4 * (i + 1)))⁻¹ * X ^ (4 * (i + 1)) = 1 :=
    inv_mul_cancel₀ (pow_ne_zero _ P.hX0)
  generalize X ^ (4 * (i + 1)) = X4 at h1 ⊢
  generalize X ^ (shiftF z - 50) = p
  linear_combination (-(p * HN)) * h2 + (τ * p * HK) * h1

end NahmDR.FP
