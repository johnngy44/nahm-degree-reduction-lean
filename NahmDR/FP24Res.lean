import NahmDR.BP24Res
import NahmDR.FP24Loc
import NahmDR.FP24Red

/-!
# The five flat pairs: the residue of a place

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 24.13 and
24.14 (the analogue of Lemma 24.7, the location of the residue). At a place of a flat pair
`z̄ = c ∈ {1, …, 5}` where the four normalized equations vanish, write
`p = (εa, εb, εR, τ) ≈ c₀ · η` with `‖c₀‖ = s` and `η ∈ 𝔽₇⁴`. Then the local approximation
(`Place.local_approx`), divided by `c₀` and reduced modulo the open unit disc, is the linear
system

  `n̄ᵢ(x) w + L̄ᵢ(η)(x) = 0`   (`i = 0, …, 3`),   `x = X̄`, `w = (Q/c₀)‾`   (`row_zero`).

* `normal_dominant`: `‖Q‖` cannot exceed the four entries of `p` (the normal derivative
  `n̄₀ = 3 x (x − c)⁴` is a unit, because `X̄ ≠ 0, c`).
* `residue_root`: `X̄` is a root of the support `S_η` of the census.

The direction `η` of a rational `p` is `BP.exists_dir`, with `ρ = τ` (`τ ≠ 0`, so `p ≠ 0`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.BP

namespace NahmDR.FP

/-! ## The coefficients modulo the open disc -/

theorem res_of {z i : ℕ} (hi : i ≤ 3) (hz : z ∈ [1, 2, 3, 4, 5]) :
    resLinF z 5 (linEF z i (KA (i + 1))).1 (fN z i) = true ∧
      resLinF z 6 (linEF z i (KA (i + 1))).1 (fLa z i) = true ∧
      resLinF z 7 (linEF z i (KA (i + 1))).1 (fLb z i) = true ∧
      resLinF z 8 (linEF z i (KA (i + 1))).1 (fLR z i) = true ∧
      resKF z i (baseEF z i) = true := by
  have h := eqChkF_of hi hz
  simp only [eqChkF, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩, a14⟩,
    a15⟩, a16⟩, a17⟩ := h
  rw [linE_fst]
  exact ⟨a13, a14, a15, a16, a17⟩

theorem shiftF_ge {z : ℕ} (hz : z ∈ [1, 2, 3, 4, 5]) : 50 ≤ shiftF z := by
  rcases mem_five hz with rfl | rfl | rfl | rfl | rfl <;> native_decide

/-- The coefficient of a first-order variable is `X^{s−50} P(X)` modulo the open disc. -/
theorem res_lin_congr {w : ℕ → C7} (hw : ∀ k, ‖w k‖ ≤ 1) (hc : w 0 * w 1 = 1) (z k : ℕ)
    (L : QPoly) (lit : List (ℕ × ℕ)) (h : resLinF z k L lit = true) :
    ‖eval w (groupAt k 1 L) - w 0 ^ (shiftF z - 50) *
      hornerVal (w 0) ((toF (shiftF z) lit).map Int.ofNat)‖ < 1 := by
  unfold resLinF at h
  have h1 := norm_eval_small hw _ h
  rw [eval_normalize, eval_sub, eval_cancelL w hc, eval_mul, eval_pow, eval_xL, liftF,
    eval_hornerQ, eval_var] at h1
  exact h1

/-- The base coefficient is `X^{4j+s−50} P_K(X)` modulo the open disc. -/
theorem res_K_congr {w : ℕ → C7} (hw : ∀ k, ‖w k‖ ≤ 1) (z i : ℕ) (B : QPoly)
    (h : resKF z i B = true) :
    ‖eval w (kbarF (i + 1) B) - w 3 ^ (4 * (i + 1) + shiftF z - 50) *
      hornerVal (w 3) ((toF (shiftF z) (fK z i)).map Int.ofNat)‖ < 1 := by
  unfold resKF at h
  have h1 := norm_eval_small hw _ h
  rw [eval_normalize, eval_sub, eval_mul, eval_pow, eval_xZ, liftF, eval_hornerQ, eval_var] at h1
  exact h1

/-! ## Lists modulo `7` in the residue ring -/

section Lists

variable {R : Type*} [CommRing R] [CharP R 7]

theorem fev_rowL (z i η0 η1 η2 η3 : ℕ) (x : R) :
    fev (rowLF z i [η0, η1, η2, η3]) x =
      (η0 : R) * fev (toF (shiftF z) (fLa z i)) x + (η1 : R) * fev (toF (shiftF z) (fLb z i)) x +
        ((η2 : R) * fev (toF (shiftF z) (fLR z i)) x +
          (η3 : R) * fev (toF (shiftF z) (fK z i)) x) := by
  show fev (fadd (fadd (fscale η0 (toF (shiftF z) (fLa z i)))
      (fscale η1 (toF (shiftF z) (fLb z i))))
    (fadd (fscale η2 (toF (shiftF z) (fLR z i))) (fscale η3 (toF (shiftF z) (fK z i))))) x = _
  rw [fev_fadd, fev_fadd, fev_fadd, fev_fscale, fev_fscale, fev_fscale, fev_fscale]

end Lists

/-! ## The reduced rows -/

/-- **The reduced rows.** At a place where the equation `Eᵢ` vanishes, with `p ≈ c · η`:
`n̄ᵢ(x) w + L̄ᵢ(η)(x) = 0`. -/
theorem row_zero {z : ℕ} {t u τ X Q ea eb eR : C7} {μ s : ℝ}
    (P : Place z t u τ X Q ea eb eR μ s) {i : ℕ} (hi : i ≤ 3) (hz : z ∈ [1, 2, 3, 4, 5])
    (hE : Eqn z i t u τ X Q ea eb eR = 0) (hs : 0 < s) {c : C7} (hc : ‖c‖ = s) {η0 η1 η2 η3 : ℕ}
    (ha : ‖ea - c * (η0 : C7)‖ < s) (hb : ‖eb - c * (η1 : C7)‖ < s)
    (hR : ‖eR - c * (η2 : C7)‖ < s) (hρ : ‖τ - c * (η3 : C7)‖ < s) {XO qO : O7}
    (hXO : (XO : C7) = X) (hqO : (qO : C7) = Q / c) :
    fev (colNF z i) (res XO) * res qO + fev (rowLF z i [η0, η1, η2, η3]) (res XO) = 0 := by
  have hc0 : c ≠ 0 := fun h => by
    rw [h, norm_zero] at hc
    exact hs.ne hc
  obtain ⟨r5, r6, r7, r8, rK⟩ := res_of (z := z) hi hz
  have hsh := shiftF_ge hz
  have hwL : ∀ k, ‖wL z t u τ X Q ea eb eR k‖ ≤ 1 := fun k =>
    (P.wL_le k).trans (sigL_le_one P.hsμ P.hμ1.le k)
  have hXi : wL z t u τ X Q ea eb eR 0 * wL z t u τ X Q ea eb eR 1 = 1 := mul_inv_cancel₀ P.hX0
  -- the coefficients modulo the open disc
  have c5 := res_lin_congr hwL hXi z 5 _ _ r5
  have c6 := res_lin_congr hwL hXi z 6 _ _ r6
  have c7 := res_lin_congr hwL hXi z 7 _ _ r7
  have c8 := res_lin_congr hwL hXi z 8 _ _ r8
  have cK := res_K_congr (w := wB z t u τ X) P.wB_le z i _ rK
  have e3 : wB z t u τ X 3 = X := rfl
  rw [wL0] at c5 c6 c7 c8
  rw [e3] at cK
  obtain ⟨HK, hHK, rHK⟩ := horner_O7 hXO (toF (shiftF z) (fK z i))
  obtain ⟨HN, hHN, rHN⟩ := horner_O7 hXO (toF (shiftF z) (fN z i))
  obtain ⟨HA, hHA, rHA⟩ := horner_O7 hXO (toF (shiftF z) (fLa z i))
  obtain ⟨HB, hHB, rHB⟩ := horner_O7 hXO (toF (shiftF z) (fLb z i))
  obtain ⟨HR, hHR, rHR⟩ := horner_O7 hXO (toF (shiftF z) (fLR z i))
  rw [← hHK] at cK
  rw [← hHN] at c5
  rw [← hHA] at c6
  rw [← hHB] at c7
  rw [← hHR] at c8
  obtain ⟨e0, he0⟩ : ∃ e0, e0 = shiftF z - 50 := ⟨_, rfl⟩
  have heK : 4 * (i + 1) + shiftF z - 50 = 4 * (i + 1) + e0 := by omega
  rw [heK, pow_add] at cK
  rw [← he0] at c5 c6 c7 c8
  -- the local approximation
  have hloc := P.local_approx hi hz
  rw [hE, zero_sub, norm_neg] at hloc
  have hedeg : ∀ m ∈ (linEF z i (KA (i + 1))).1, edeg m.1 = 1 := by
    intro m hm
    rw [linE_fst] at hm
    simpa using (List.mem_filter.mp hm).2
  rw [eval_split4 (wL z t u τ X Q ea eb eR) _ hedeg, wL5, wL6, wL7, wL8] at hloc
  generalize eval (wB z t u τ X) (kbarF (i + 1) (baseEF z i)) = kb at hloc cK
  generalize eval (wL z t u τ X Q ea eb eR) (groupAt 5 1 (linEF z i (KA (i + 1))).1) = g5
    at hloc c5
  generalize eval (wL z t u τ X Q ea eb eR) (groupAt 6 1 (linEF z i (KA (i + 1))).1) = g6
    at hloc c6
  generalize eval (wL z t u τ X Q ea eb eR) (groupAt 7 1 (linEF z i (KA (i + 1))).1) = g7
    at hloc c7
  generalize eval (wL z t u τ X Q ea eb eR) (groupAt 8 1 (linEF z i (KA (i + 1))).1) = g8
    at hloc c8
  obtain ⟨X4, hX4⟩ : ∃ X4, X4 = X ^ (4 * (i + 1)) := ⟨_, rfl⟩
  rw [← hX4] at hloc cK
  obtain ⟨q', hq'⟩ : ∃ q', q' = Q / c := ⟨_, rfl⟩
  rw [← hq'] at hqO
  have h2 : c * q' = Q := by rw [hq', mul_comm, div_mul_cancel₀ Q hc0]
  have hX4n : ‖X4‖ = 1 := by rw [hX4, norm_pow, P.hX, one_pow]
  have hX40 : X4 ≠ 0 := by rw [hX4]; exact pow_ne_zero _ P.hX0
  have h1 : X4⁻¹ * X4 = 1 := inv_mul_cancel₀ hX40
  have hXe : ‖X ^ e0‖ = 1 := by rw [norm_pow, P.hX, one_pow]
  -- the reduced combination
  obtain ⟨T, hT⟩ : ∃ T : C7, T = (η3 : C7) * X ^ e0 * (HK : C7) + q' * X ^ e0 * (HN : C7) +
      (η0 : C7) * X ^ e0 * (HA : C7) + (η1 : C7) * X ^ e0 * (HB : C7) +
      (η2 : C7) * X ^ e0 * (HR : C7) := ⟨_, rfl⟩
  have key : c * T = (τ * X4⁻¹ * kb + (Q * g5 + ea * g6 + eb * g7 + eR * g8)) -
      (τ * X4⁻¹ * (kb - X4 * X ^ e0 * (HK : C7)) + Q * (g5 - X ^ e0 * (HN : C7)) +
        ea * (g6 - X ^ e0 * (HA : C7)) + eb * (g7 - X ^ e0 * (HB : C7)) +
        eR * (g8 - X ^ e0 * (HR : C7))) -
      ((τ - c * (η3 : C7)) * (X ^ e0 * (HK : C7)) +
        (ea - c * (η0 : C7)) * (X ^ e0 * (HA : C7)) +
        (eb - c * (η1 : C7)) * (X ^ e0 * (HB : C7)) +
        (eR - c * (η2 : C7)) * (X ^ e0 * (HR : C7))) := by
    rw [hT]
    linear_combination (X ^ e0 * (HN : C7)) * h2 - (τ * X ^ e0 * (HK : C7)) * h1
  have hA : ‖τ * X4⁻¹ * kb + (Q * g5 + ea * g6 + eb * g7 + eR * g8)‖ < s :=
    lt_of_le_of_lt hloc (mul_lt_of_lt_one_left hs P.hμ1)
  have huX : ‖τ * X4⁻¹‖ ≤ s := by
    rw [norm_mul, norm_inv, hX4n, inv_one, mul_one]
    exact P.hτs
  have hB : ‖τ * X4⁻¹ * (kb - X4 * X ^ e0 * (HK : C7)) + Q * (g5 - X ^ e0 * (HN : C7)) +
      ea * (g6 - X ^ e0 * (HA : C7)) + eb * (g7 - X ^ e0 * (HB : C7)) +
      eR * (g8 - X ^ e0 * (HR : C7))‖ < s :=
    slt_add (slt_add (slt_add (slt_add (slt_mul_left hs huX cK) (slt_mul_left hs P.hQ c5))
      (slt_mul_left hs P.hea c6)) (slt_mul_left hs P.heb c7)) (slt_mul_left hs P.heR c8)
  have hH : ∀ H : O7, ‖X ^ e0 * (H : C7)‖ ≤ 1 := fun H => by
    rw [norm_mul, hXe, one_mul]
    exact H.2
  have hC : ‖(τ - c * (η3 : C7)) * (X ^ e0 * (HK : C7)) +
      (ea - c * (η0 : C7)) * (X ^ e0 * (HA : C7)) +
      (eb - c * (η1 : C7)) * (X ^ e0 * (HB : C7)) +
      (eR - c * (η2 : C7)) * (X ^ e0 * (HR : C7))‖ < s :=
    slt_add (slt_add (slt_add (slt_mul_right hρ (hH HK)) (slt_mul_right ha (hH HA)))
      (slt_mul_right hb (hH HB))) (slt_mul_right hR (hH HR))
  have hcT : ‖c * T‖ < s := by
    rw [key]
    exact slt_sub (slt_sub hA hB) hC
  have hT1 : ‖T‖ < 1 := by
    rw [norm_mul, hc] at hcT
    have h' : s * ‖T‖ < s * 1 := by rw [mul_one]; exact hcT
    exact lt_of_mul_lt_mul_left h' hs.le
  -- in the unit disc, and in the residue ring
  have hTO : O7.subtype ((η3 : O7) * XO ^ e0 * HK + qO * XO ^ e0 * HN + (η0 : O7) * XO ^ e0 * HA +
      (η1 : O7) * XO ^ e0 * HB + (η2 : O7) * XO ^ e0 * HR) = T := by
    rw [hT]
    simp only [map_add, map_mul, map_pow, map_natCast]
    simp only [sub_apply, hXO, hqO]
  have hres : res ((η3 : O7) * XO ^ e0 * HK + qO * XO ^ e0 * HN + (η0 : O7) * XO ^ e0 * HA +
      (η1 : O7) * XO ^ e0 * HB + (η2 : O7) * XO ^ e0 * HR) = 0 :=
    res_eq_zero.mpr (by rw [← sub_apply, hTO]; exact hT1)
  simp only [RingHom.map_add res, RingHom.map_mul res, RingHom.map_pow res, map_natCast res,
    rHK, rHN, rHA, rHB, rHR] at hres
  have hx0 : res XO ≠ 0 := res_unit (by rw [hXO]; exact P.hX)
  have hcol : colNF z i = toF (shiftF z) (fN z i) := rfl
  have h0 : res XO ^ e0 * (fev (colNF z i) (res XO) * res qO +
      fev (rowLF z i [η0, η1, η2, η3]) (res XO)) = 0 := by
    rw [fev_rowL, hcol]
    linear_combination hres
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h (pow_ne_zero _ hx0)
  · exact h

/-! ## The residue -/

/-- The residue of `X` is not the deep endpoint `c`. -/
theorem res_sub_ne {z : ℕ} {t u τ X Q ea eb eR : C7} {μ s : ℝ}
    (P : Place z t u τ X Q ea eb eR μ s) {XO : O7} (hXO : (XO : C7) = X) :
    res XO - (z : k7) ≠ 0 := by
  have e : res XO - (z : k7) = res (XO - (z : O7)) :=
    ((RingHom.map_sub res XO (z : O7)).trans
      (congrArg (fun w => res XO - w) (map_natCast res z))).symm
  rw [e]
  refine res_unit ?_
  have e2 : ((XO - (z : O7) : O7) : C7) = (XO : C7) - (z : C7) := rfl
  have e3 : X - (z : C7) = (X - ell z u) + u := by
    unfold ell
    ring
  have hlt : ‖u‖ < ‖X - ell z u‖ := by
    rw [P.hXl]
    exact lt_of_le_of_lt P.hu P.hμ1
  rw [e2, hXO, e3, FlatExtra.nadd_of_lt hlt]
  exact P.hXl

/-- **The normal variable is not dominant.** If `‖Q‖` exceeded the four entries of
`p = (εa, εb, εR, τ)`, the reduced equation `E₀` would be `n̄₀(X̄) = 0`. -/
theorem normal_dominant {z : ℕ} {t u τ X Q ea eb eR : C7} {μ s : ℝ}
    (P : Place z t u τ X Q ea eb eR μ s) (hz : z ∈ [1, 2, 3, 4, 5])
    (hE : Eqn z 0 t u τ X Q ea eb eR = 0) (hs : 0 < s) (hQ : ‖Q‖ = s) (ha : ‖ea‖ < s)
    (hb : ‖eb‖ < s) (hR : ‖eR‖ < s) (hρ : ‖τ‖ < s) : False := by
  have hQ0 : Q ≠ 0 := fun h => by
    rw [h, norm_zero] at hQ
    exact hs.ne hQ
  have hX1 : ‖X‖ ≤ 1 := le_of_eq P.hX
  have hq : ‖Q / Q‖ ≤ 1 := by rw [div_self hQ0, norm_one]
  have h := row_zero P (i := 0) (by norm_num) hz hE hs hQ (η0 := 0) (η1 := 0) (η2 := 0) (η3 := 0)
    (by simpa using ha) (by simpa using hb) (by simpa using hR) (by simpa using hρ)
    (XO := oc X hX1) (qO := oc (Q / Q) hq) rfl rfl
  have e1 : oc (Q / Q) hq = 1 := oc_ext (by rw [coe_oc, div_self hQ0, OneMemClass.coe_one])
  rw [fev_rowL, e1, RingHom.map_one res, mul_one] at h
  simp only [Nat.cast_zero, zero_mul, add_zero] at h
  exact colN0_ne hz (res_unit (z := oc X hX1) P.hX) (res_sub_ne P (XO := oc X hX1) rfl) h

/-- **The residue of a place is a root of the support of its direction** (the analogue of
Lemma 24.7 for the flat pairs). -/
theorem residue_root {z : ℕ} {t u τ X Q ea eb eR : C7} {μ s : ℝ}
    (P : Place z t u τ X Q ea eb eR μ s) (hz : z ∈ [1, 2, 3, 4, 5])
    (hE : ∀ i, i ≤ 3 → Eqn z i t u τ X Q ea eb eR = 0) (hs : 0 < s) {c : C7} (hc : ‖c‖ = s)
    {η0 η1 η2 η3 : ℕ} (hη : [η0, η1, η2, η3] ∈ dirsB) (ha : ‖ea - c * (η0 : C7)‖ < s)
    (hb : ‖eb - c * (η1 : C7)‖ < s) (hR : ‖eR - c * (η2 : C7)‖ < s)
    (hρ : ‖τ - c * (η3 : C7)‖ < s) (h1X : ‖1 + X‖ = 1) {XO : O7} (hXO : (XO : C7) = X) :
    fev (suppOfF z [η0, η1, η2, η3]).1.2.2.2 (res XO) = 0 := by
  have hq : ‖Q / c‖ ≤ 1 := by
    rw [norm_div, hc]
    exact (div_le_one hs).mpr P.hQ
  have hx0 : res XO ≠ 0 := res_unit (by rw [hXO]; exact P.hX)
  refine census_root hz hη hx0 (one_add_res_ne hXO h1X) (res_sub_ne P hXO)
    (wedges_zero (w := res (oc (Q / c) hq)) fun i hi => ?_)
  exact row_zero P (by omega) hz (hE i (by omega)) hs hc ha hb hR hρ hXO rfl

end NahmDR.FP
