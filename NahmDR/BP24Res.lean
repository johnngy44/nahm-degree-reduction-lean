import NahmDR.BP24Loc
import NahmDR.BP24Red
import NahmDR.BP24Data4
import NahmDR.Res22
import NahmDR.Lemma223

/-!
# The boundary pairs: the residue of a place

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.18,
Lemma 24.7 (the location of the residue). At a place of a boundary pair where the four normalized
equations vanish, write `p = (εa, εb, εR, uτ) ≈ c · η` with `‖c‖ = s` and `η ∈ 𝔽₇⁴`. Then the
local approximation (`Place.local_approx`), divided by `c` and reduced modulo the open unit disc,
is the linear system

  `n̄ᵢ(x) w + L̄ᵢ(η)(x) = 0`   (`i = 0, …, 3`),   `x = X̄`, `w = (Q/c)‾`   (`row_zero`).

* `normal_dominant`: `‖Q‖` cannot exceed the four entries of `p` (the normal derivative `n̄₀` is a
  unit); in particular `p = 0` forces `Q = 0`.
* `residue_root`: `X̄` is a root of the support `S_η` of the census.
* `exists_dir`: a rational `p ≠ 0` has a direction `η` in the list of the census.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22

namespace NahmDR.BP

/-! ## Strict ultrametric bounds -/

theorem slt_add {x y : C7} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x + y‖ < r :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max x y) (max_lt hx hy)

theorem slt_sub {x y : C7} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x - y‖ < r := by
  rw [sub_eq_add_neg]
  exact slt_add hx (by rwa [norm_neg])

theorem slt_mul_left {x y : C7} {r : ℝ} (hr : 0 < r) (hx : ‖x‖ ≤ r) (hy : ‖y‖ < 1) :
    ‖x * y‖ < r := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ r * ‖y‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ < r * 1 := mul_lt_mul_of_pos_left hy hr
    _ = r := mul_one r

theorem slt_mul_right {x y : C7} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ ≤ 1) : ‖x * y‖ < r := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    _ = ‖x‖ := mul_one _
    _ < r := hx

/-! ## The first-order part, by variable -/

section Split

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem groupAt_cons_pos (i k : ℕ) (m : Mon) (c : ℚ) (p : QPoly) (h : m.getD i 0 = k) :
    groupAt i k ((m, c) :: p) = (m.set i 0, c) :: groupAt i k p := by
  have hp : (fun t : Mon × ℚ => t.1.getD i 0 == k) (m, c) = true := by simpa using h
  exact congrArg (List.map fun t : Mon × ℚ => (t.1.set i 0, t.2)) (List.filter_cons_of_pos hp)

theorem groupAt_cons_neg (i k : ℕ) (m : Mon) (c : ℚ) (p : QPoly) (h : m.getD i 0 ≠ k) :
    groupAt i k ((m, c) :: p) = groupAt i k p := by
  have hp : ¬ (fun t : Mon × ℚ => t.1.getD i 0 == k) (m, c) = true := by simpa using h
  exact congrArg (List.map fun t : Mon × ℚ => (t.1.set i 0, t.2)) (List.filter_cons_of_neg hp)

/-- A polynomial of first-order degree exactly one is the sum over the four first-order
variables of the variable times its coefficient. -/
theorem eval_split4 (w : ℕ → R) : ∀ p : QPoly, (∀ t ∈ p, edeg t.1 = 1) →
    eval w p = w 5 * eval w (groupAt 5 1 p) + w 6 * eval w (groupAt 6 1 p) +
      w 7 * eval w (groupAt 7 1 p) + w 8 * eval w (groupAt 8 1 p)
  | [], _ => by
    show eval w [] = w 5 * eval w [] + w 6 * eval w [] + w 7 * eval w [] + w 8 * eval w []
    rw [eval_nil]
    ring
  | (m, c) :: p, h => by
    have ih := eval_split4 w p fun t ht => h t (List.mem_cons_of_mem _ ht)
    have he : edeg m = 1 := h (m, c) (by simp)
    unfold edeg at he
    have key : ∀ k, m.getD k 0 = 1 → evalMon w m = w k * evalMon w (m.set k 0) := by
      intro k hk
      rw [evalMon_extract w m k, hk, pow_one]
    rw [eval_cons]
    by_cases h5 : m.getD 5 0 = 1
    · rw [groupAt_cons_pos 5 1 m c p h5, groupAt_cons_neg 6 1 m c p (by omega),
        groupAt_cons_neg 7 1 m c p (by omega), groupAt_cons_neg 8 1 m c p (by omega), eval_cons,
        key 5 h5, ih]
      ring
    · by_cases h6 : m.getD 6 0 = 1
      · rw [groupAt_cons_neg 5 1 m c p h5, groupAt_cons_pos 6 1 m c p h6,
          groupAt_cons_neg 7 1 m c p (by omega), groupAt_cons_neg 8 1 m c p (by omega), eval_cons,
          key 6 h6, ih]
        ring
      · by_cases h7 : m.getD 7 0 = 1
        · rw [groupAt_cons_neg 5 1 m c p h5, groupAt_cons_neg 6 1 m c p h6,
            groupAt_cons_pos 7 1 m c p h7, groupAt_cons_neg 8 1 m c p (by omega), eval_cons,
            key 7 h7, ih]
          ring
        · have h8 : m.getD 8 0 = 1 := by omega
          rw [groupAt_cons_neg 5 1 m c p h5, groupAt_cons_neg 6 1 m c p h6,
            groupAt_cons_neg 7 1 m c p h7, groupAt_cons_pos 8 1 m c p h8, eval_cons, key 8 h8, ih]
          ring

end Split

/-! ## The coefficients modulo the open disc -/

theorem res_of {z i : ℕ} (hi : i ≤ 3) (hz : z = 0 ∨ z = 1) :
    resLin z 5 (linE z i (KA (i + 1))).1 (litN z i) = true ∧
      resLin z 6 (linE z i (KA (i + 1))).1 (litLa z i) = true ∧
      resLin z 7 (linE z i (KA (i + 1))).1 (litLb z i) = true ∧
      resLin z 8 (linE z i (KA (i + 1))).1 (litLR z i) = true ∧ resK z i = true := by
  have h := List.all_eq_true.mp resChk_ok i (by simp; omega)
  have h2 := List.all_eq_true.mp h z (by rcases hz with rfl | rfl <;> simp)
  simp only [Bool.and_eq_true] at h2
  exact ⟨h2.1.1.1.1, h2.1.1.1.2, h2.1.1.2, h2.1.2, h2.2⟩

theorem shiftZ_ge {z : ℕ} (hz : z = 0 ∨ z = 1) : 50 ≤ shiftZ z := by
  rcases hz with rfl | rfl <;> native_decide

/-- The coefficient of a first-order variable is `X^{s−50} P(X)` modulo the open disc. -/
theorem res_lin_congr {w : ℕ → C7} (hw : ∀ k, ‖w k‖ ≤ 1) (hc : w 0 * w 1 = 1) (z k : ℕ)
    (L : QPoly) (lit : List (ℕ × ℕ)) (h : resLin z k L lit = true) :
    ‖eval w (groupAt k 1 L) - w 0 ^ (shiftZ z - 50) *
      hornerVal (w 0) ((toF (shiftZ z) lit).map Int.ofNat)‖ < 1 := by
  unfold resLin at h
  have h1 := norm_eval_small hw _ h
  rw [eval_normalize, eval_sub, eval_cancelL w hc, eval_mul, eval_pow, eval_xL, liftF,
    eval_hornerQ, eval_var] at h1
  exact h1

/-- The base coefficient is `X^{4j+s−50} P_K(X)` modulo the open disc. -/
theorem res_K_congr {w : ℕ → C7} (hw : ∀ k, ‖w k‖ ≤ 1) (z i : ℕ) (h : resK z i = true) :
    ‖eval w (kbar (i + 1) (baseE z i)) - w 3 ^ (4 * (i + 1) + shiftZ z - 50) *
      hornerVal (w 3) ((toF (shiftZ z) (litK z i)).map Int.ofNat)‖ < 1 := by
  unfold resK at h
  have h1 := norm_eval_small hw _ h
  rw [eval_normalize, eval_sub, eval_mul, eval_pow, eval_xZ, liftF, eval_hornerQ, eval_var] at h1
  exact h1

/-! ## Lists modulo `7` in the residue ring -/

section Lists

variable {R : Type*} [CommRing R] [CharP R 7]

theorem hornerVal_ofNat_fev (x : R) : ∀ P : List ℕ, hornerVal x (P.map Int.ofNat) = fev P x
  | [] => rfl
  | a :: P => by
    show ((Int.ofNat a : ℤ) : R) + x * hornerVal x (P.map Int.ofNat) = (a : R) + x * fev P x
    rw [hornerVal_ofNat_fev x P]
    congr 1
    exact Int.cast_natCast a

theorem fev_rowL (z i η0 η1 η2 η3 : ℕ) (x : R) :
    fev (rowL z i [η0, η1, η2, η3]) x =
      (η0 : R) * fev (toF (shiftZ z) (litLa z i)) x + (η1 : R) * fev (toF (shiftZ z) (litLb z i)) x +
        ((η2 : R) * fev (toF (shiftZ z) (litLR z i)) x +
          (η3 : R) * fev (toF (shiftZ z) (litK z i)) x) := by
  show fev (fadd (fadd (fscale η0 (toF (shiftZ z) (litLa z i)))
      (fscale η1 (toF (shiftZ z) (litLb z i))))
    (fadd (fscale η2 (toF (shiftZ z) (litLR z i))) (fscale η3 (toF (shiftZ z) (litK z i))))) x = _
  rw [fev_fadd, fev_fadd, fev_fadd, fev_fscale, fev_fscale, fev_fscale, fev_fscale]

end Lists

/-- The Horner value of a list of coefficients, in the unit disc and in the residue ring. -/
theorem horner_O7 {X : C7} {XO : O7} (hXO : (XO : C7) = X) (P : List ℕ) :
    ∃ H : O7, (H : C7) = hornerVal X (P.map Int.ofNat) ∧ res H = fev P (res XO) := by
  refine ⟨hornerVal XO (P.map Int.ofNat), ?_, ?_⟩
  · rw [← sub_apply, map_hornerVal, sub_apply, hXO]
  · rw [map_hornerVal, hornerVal_ofNat_fev]

/-! ## The reduced rows -/

/-- **The reduced rows.** At a place where the equation `Eᵢ` vanishes, with `p ≈ c · η`:
`n̄ᵢ(x) w + L̄ᵢ(η)(x) = 0`. -/
theorem row_zero {z : ℕ} {t u τ X Q ea eb eR : C7} {μ s : ℝ}
    (P : Place z t u τ X Q ea eb eR μ s) {i : ℕ} (hi : i ≤ 3) (hz : z = 0 ∨ z = 1)
    (hE : Eqn z i t u τ X Q ea eb eR = 0) (hs : 0 < s) {c : C7} (hc : ‖c‖ = s) {η0 η1 η2 η3 : ℕ}
    (ha : ‖ea - c * (η0 : C7)‖ < s) (hb : ‖eb - c * (η1 : C7)‖ < s)
    (hR : ‖eR - c * (η2 : C7)‖ < s) (hρ : ‖u * τ - c * (η3 : C7)‖ < s) {XO qO : O7}
    (hXO : (XO : C7) = X) (hqO : (qO : C7) = Q / c) :
    fev (colN z i) (res XO) * res qO + fev (rowL z i [η0, η1, η2, η3]) (res XO) = 0 := by
  have hc0 : c ≠ 0 := fun h => by
    rw [h, norm_zero] at hc
    exact hs.ne hc
  obtain ⟨r5, r6, r7, r8, rK⟩ := res_of (z := z) hi hz
  have hsh := shiftZ_ge hz
  have hwL : ∀ k, ‖wL z t u τ X Q ea eb eR k‖ ≤ 1 := fun k =>
    (P.wL_le k).trans (sigL_le_one P.hsμ P.hμ1.le k)
  have hXi : wL z t u τ X Q ea eb eR 0 * wL z t u τ X Q ea eb eR 1 = 1 := mul_inv_cancel₀ P.hX0
  -- the coefficients modulo the open disc
  have c5 := res_lin_congr hwL hXi z 5 _ _ r5
  have c6 := res_lin_congr hwL hXi z 6 _ _ r6
  have c7 := res_lin_congr hwL hXi z 7 _ _ r7
  have c8 := res_lin_congr hwL hXi z 8 _ _ r8
  have cK := res_K_congr (w := wB z t u τ X) P.wB_le z i rK
  have e3 : wB z t u τ X 3 = X := rfl
  rw [wL0] at c5 c6 c7 c8
  rw [e3] at cK
  obtain ⟨HK, hHK, rHK⟩ := horner_O7 hXO (toF (shiftZ z) (litK z i))
  obtain ⟨HN, hHN, rHN⟩ := horner_O7 hXO (toF (shiftZ z) (litN z i))
  obtain ⟨HA, hHA, rHA⟩ := horner_O7 hXO (toF (shiftZ z) (litLa z i))
  obtain ⟨HB, hHB, rHB⟩ := horner_O7 hXO (toF (shiftZ z) (litLb z i))
  obtain ⟨HR, hHR, rHR⟩ := horner_O7 hXO (toF (shiftZ z) (litLR z i))
  rw [← hHK] at cK
  rw [← hHN] at c5
  rw [← hHA] at c6
  rw [← hHB] at c7
  rw [← hHR] at c8
  obtain ⟨e0, he0⟩ : ∃ e0, e0 = shiftZ z - 50 := ⟨_, rfl⟩
  have heK : 4 * (i + 1) + shiftZ z - 50 = 4 * (i + 1) + e0 := by omega
  rw [heK, pow_add] at cK
  rw [← he0] at c5 c6 c7 c8
  -- the local approximation
  have hloc := P.local_approx hi hz
  rw [hE, zero_sub, norm_neg] at hloc
  have hedeg : ∀ m ∈ (linE z i (KA (i + 1))).1, edeg m.1 = 1 := by
    intro m hm
    rw [linE_fst] at hm
    simpa using (List.mem_filter.mp hm).2
  rw [eval_split4 (wL z t u τ X Q ea eb eR) _ hedeg, wL5, wL6, wL7, wL8] at hloc
  generalize eval (wB z t u τ X) (kbar (i + 1) (baseE z i)) = kb at hloc cK
  generalize eval (wL z t u τ X Q ea eb eR) (groupAt 5 1 (linE z i (KA (i + 1))).1) = g5
    at hloc c5
  generalize eval (wL z t u τ X Q ea eb eR) (groupAt 6 1 (linE z i (KA (i + 1))).1) = g6
    at hloc c6
  generalize eval (wL z t u τ X Q ea eb eR) (groupAt 7 1 (linE z i (KA (i + 1))).1) = g7
    at hloc c7
  generalize eval (wL z t u τ X Q ea eb eR) (groupAt 8 1 (linE z i (KA (i + 1))).1) = g8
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
  have key : c * T = (u * τ * X4⁻¹ * kb + (Q * g5 + ea * g6 + eb * g7 + eR * g8)) -
      (u * τ * X4⁻¹ * (kb - X4 * X ^ e0 * (HK : C7)) + Q * (g5 - X ^ e0 * (HN : C7)) +
        ea * (g6 - X ^ e0 * (HA : C7)) + eb * (g7 - X ^ e0 * (HB : C7)) +
        eR * (g8 - X ^ e0 * (HR : C7))) -
      ((u * τ - c * (η3 : C7)) * (X ^ e0 * (HK : C7)) +
        (ea - c * (η0 : C7)) * (X ^ e0 * (HA : C7)) +
        (eb - c * (η1 : C7)) * (X ^ e0 * (HB : C7)) +
        (eR - c * (η2 : C7)) * (X ^ e0 * (HR : C7))) := by
    rw [hT]
    linear_combination (X ^ e0 * (HN : C7)) * h2 - (u * τ * X ^ e0 * (HK : C7)) * h1
  have hA : ‖u * τ * X4⁻¹ * kb + (Q * g5 + ea * g6 + eb * g7 + eR * g8)‖ < s :=
    lt_of_le_of_lt hloc (mul_lt_of_lt_one_left hs P.hμ1)
  have huX : ‖u * τ * X4⁻¹‖ ≤ s := by
    rw [norm_mul, norm_inv, hX4n, inv_one, mul_one]
    exact P.huτ
  have hB : ‖u * τ * X4⁻¹ * (kb - X4 * X ^ e0 * (HK : C7)) + Q * (g5 - X ^ e0 * (HN : C7)) +
      ea * (g6 - X ^ e0 * (HA : C7)) + eb * (g7 - X ^ e0 * (HB : C7)) +
      eR * (g8 - X ^ e0 * (HR : C7))‖ < s :=
    slt_add (slt_add (slt_add (slt_add (slt_mul_left hs huX cK) (slt_mul_left hs P.hQ c5))
      (slt_mul_left hs P.hea c6)) (slt_mul_left hs P.heb c7)) (slt_mul_left hs P.heR c8)
  have hH : ∀ H : O7, ‖X ^ e0 * (H : C7)‖ ≤ 1 := fun H => by
    rw [norm_mul, hXe, one_mul]
    exact H.2
  have hC : ‖(u * τ - c * (η3 : C7)) * (X ^ e0 * (HK : C7)) +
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
  have hcol : colN z i = toF (shiftZ z) (litN z i) := rfl
  have h0 : res XO ^ e0 * (fev (colN z i) (res XO) * res qO +
      fev (rowL z i [η0, η1, η2, η3]) (res XO)) = 0 := by
    rw [fev_rowL, hcol]
    linear_combination hres
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h (pow_ne_zero _ hx0)
  · exact h

/-! ## The residue -/

theorem one_add_res_ne {X : C7} {XO : O7} (hXO : (XO : C7) = X) (h1X : ‖1 + X‖ = 1) :
    1 + res XO ≠ 0 := by
  have e : (1 : k7) + res XO = res (1 + XO) := by
    rw [RingHom.map_add res, RingHom.map_one res]
  rw [e]
  refine res_unit ?_
  rw [AddMemClass.coe_add, OneMemClass.coe_one, hXO]
  exact h1X

/-- **The normal variable is not dominant.** If `‖Q‖` exceeded the four entries of
`p = (εa, εb, εR, uτ)`, the reduced equation `E₀` would be `n̄₀(X̄) = 0`. In particular `p = 0`
forces `Q = 0`. -/
theorem normal_dominant {z : ℕ} {t u τ X Q ea eb eR : C7} {μ s : ℝ}
    (P : Place z t u τ X Q ea eb eR μ s) (hz : z = 0 ∨ z = 1)
    (hE : Eqn z 0 t u τ X Q ea eb eR = 0) (hs : 0 < s) (hQ : ‖Q‖ = s) (ha : ‖ea‖ < s)
    (hb : ‖eb‖ < s) (hR : ‖eR‖ < s) (hρ : ‖u * τ‖ < s) (h1X : ‖1 + X‖ = 1) : False := by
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
  exact colN0_ne hz (res_unit (z := oc X hX1) P.hX) (one_add_res_ne (XO := oc X hX1) rfl h1X) h

/-- **The residue of a place is a root of the support of its direction** (Lemma 24.7, the
location of the residue). -/
theorem residue_root {z : ℕ} {t u τ X Q ea eb eR : C7} {μ s : ℝ}
    (P : Place z t u τ X Q ea eb eR μ s) (hz : z = 0 ∨ z = 1)
    (hE : ∀ i, i ≤ 3 → Eqn z i t u τ X Q ea eb eR = 0) (hs : 0 < s) {c : C7} (hc : ‖c‖ = s)
    {η0 η1 η2 η3 : ℕ} (hη : [η0, η1, η2, η3] ∈ dirsB) (ha : ‖ea - c * (η0 : C7)‖ < s)
    (hb : ‖eb - c * (η1 : C7)‖ < s) (hR : ‖eR - c * (η2 : C7)‖ < s)
    (hρ : ‖u * τ - c * (η3 : C7)‖ < s) (h1X : ‖1 + X‖ = 1) {XO : O7} (hXO : (XO : C7) = X) :
    fev (suppOf z [η0, η1, η2, η3]).1.2.2 (res XO) = 0 := by
  have hq : ‖Q / c‖ ≤ 1 := by
    rw [norm_div, hc]
    exact (div_le_one hs).mpr P.hQ
  have hx0 : res XO ≠ 0 := res_unit (by rw [hXO]; exact P.hX)
  refine census_root hz hη hx0 (one_add_res_ne hXO h1X)
    (wedges_zero (w := res (oc (Q / c) hq)) fun i hi => ?_)
  exact row_zero P (by omega) hz (hE i (by omega)) hs hc ha hb hR hρ hXO rfl

/-! ## The direction of a rational vector -/

theorem mem_dirsB {a b c d : ℕ} (ha : a < 7) (hb : b < 7) (hc : c < 7) (hd : d < 7)
    (h : a = 1 ∨ (a = 0 ∧ (b = 1 ∨ (b = 0 ∧ (c = 1 ∨ (c = 0 ∧ d = 1)))))) :
    [a, b, c, d] ∈ dirsB := by
  unfold dirsB
  rw [List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨343 * a + 49 * b + 7 * c + d, List.mem_range.mpr (by omega), ?_⟩, ?_⟩
  · have e1 : (343 * a + 49 * b + 7 * c + d) / 343 = a := by omega
    have e2 : (343 * a + 49 * b + 7 * c + d) / 49 % 7 = b := by omega
    have e3 : (343 * a + 49 * b + 7 * c + d) / 7 % 7 = c := by omega
    have e4 : (343 * a + 49 * b + 7 * c + d) % 7 = d := by omega
    show [(343 * a + 49 * b + 7 * c + d) / 343, (343 * a + 49 * b + 7 * c + d) / 49 % 7,
      (343 * a + 49 * b + 7 * c + d) / 7 % 7, (343 * a + 49 * b + 7 * c + d) % 7] = [a, b, c, d]
    rw [e1, e2, e3, e4]
  · rcases h with rfl | ⟨rfl, rfl | ⟨rfl, rfl | ⟨rfl, rfl⟩⟩⟩ <;> simp [List.find?]

theorem approx_of_div {p q : C7} {n : ℕ} {s : ℝ} (hq : ‖q‖ = s) (hs : 0 < s)
    (h : ‖p / q - (n : C7)‖ < 1) : ‖p - q * (n : C7)‖ < s := by
  have hq0 : q ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hq
    exact hs.ne hq
  have e : p - q * (n : C7) = q * (p / q - (n : C7)) := by
    rw [mul_sub, mul_comm q (p / q), div_mul_cancel₀ p hq0]
  rw [e, norm_mul, hq]
  calc s * ‖p / q - (n : C7)‖ < s * 1 := mul_lt_mul_of_pos_left h hs
    _ = s := mul_one s

theorem approx_self {q : C7} {s : ℝ} (hs : 0 < s) : ‖q - q * ((1 : ℕ) : C7)‖ < s := by
  rw [Nat.cast_one, mul_one, sub_self, norm_zero]
  exact hs

theorem approx_zero {p q : C7} {s : ℝ} (h : ‖p‖ < s) : ‖p - q * ((0 : ℕ) : C7)‖ < s := by
  rw [Nat.cast_zero, mul_zero, sub_zero]
  exact h

/-- **A rational vector `p ≠ 0` of size `s` has a direction in the list of the census**: the first
entry of size `s` is the scale `c`. -/
theorem exists_dir {ea eb eR ρ : C7} (ra : Lemma223.IsRat ea) (rb : Lemma223.IsRat eb)
    (rR : Lemma223.IsRat eR) (rρ : Lemma223.IsRat ρ) {s : ℝ} (hs : 0 < s) (la : ‖ea‖ ≤ s)
    (lb : ‖eb‖ ≤ s) (lR : ‖eR‖ ≤ s) (lρ : ‖ρ‖ ≤ s)
    (hmax : ‖ea‖ = s ∨ ‖eb‖ = s ∨ ‖eR‖ = s ∨ ‖ρ‖ = s) :
    ∃ (c : C7) (η0 η1 η2 η3 : ℕ), ‖c‖ = s ∧ [η0, η1, η2, η3] ∈ dirsB ∧
      ‖ea - c * (η0 : C7)‖ < s ∧ ‖eb - c * (η1 : C7)‖ < s ∧ ‖eR - c * (η2 : C7)‖ < s ∧
      ‖ρ - c * (η3 : C7)‖ < s := by
  have nz : ∀ q : C7, ‖q‖ = s → q ≠ 0 := fun q hq h0 => by
    rw [h0, norm_zero] at hq
    exact hs.ne hq
  by_cases h1 : ‖ea‖ = s
  · obtain ⟨n1, l1, a1⟩ := Lemma223.res_div rb ra (nz _ h1) (by rw [h1]; exact lb)
    obtain ⟨n2, l2, a2⟩ := Lemma223.res_div rR ra (nz _ h1) (by rw [h1]; exact lR)
    obtain ⟨n3, l3, a3⟩ := Lemma223.res_div rρ ra (nz _ h1) (by rw [h1]; exact lρ)
    exact ⟨ea, 1, n1, n2, n3, h1, mem_dirsB (by norm_num) l1 l2 l3 (Or.inl rfl), approx_self hs,
      approx_of_div h1 hs a1, approx_of_div h1 hs a2, approx_of_div h1 hs a3⟩
  · have la' : ‖ea‖ < s := lt_of_le_of_ne la h1
    by_cases h2 : ‖eb‖ = s
    · obtain ⟨n2, l2, a2⟩ := Lemma223.res_div rR rb (nz _ h2) (by rw [h2]; exact lR)
      obtain ⟨n3, l3, a3⟩ := Lemma223.res_div rρ rb (nz _ h2) (by rw [h2]; exact lρ)
      exact ⟨eb, 0, 1, n2, n3, h2, mem_dirsB (by norm_num) (by norm_num) l2 l3
        (Or.inr ⟨rfl, Or.inl rfl⟩), approx_zero la', approx_self hs, approx_of_div h2 hs a2,
        approx_of_div h2 hs a3⟩
    · have lb' : ‖eb‖ < s := lt_of_le_of_ne lb h2
      by_cases h3 : ‖eR‖ = s
      · obtain ⟨n3, l3, a3⟩ := Lemma223.res_div rρ rR (nz _ h3) (by rw [h3]; exact lρ)
        exact ⟨eR, 0, 0, 1, n3, h3, mem_dirsB (by norm_num) (by norm_num) (by norm_num) l3
          (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩), approx_zero la', approx_zero lb',
          approx_self hs, approx_of_div h3 hs a3⟩
      · have lR' : ‖eR‖ < s := lt_of_le_of_ne lR h3
        have h4 : ‖ρ‖ = s := by
          rcases hmax with h | h | h | h
          · exact absurd h h1
          · exact absurd h h2
          · exact absurd h h3
          · exact h
        exact ⟨ρ, 0, 0, 0, 1, h4, mem_dirsB (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩), approx_zero la',
          approx_zero lb', approx_zero lR', approx_self hs⟩

end NahmDR.BP
