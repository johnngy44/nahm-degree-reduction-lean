import NahmDR.RecipData
import NahmDR.UProd

/-!
# The canonical reciprocity for the coefficients `λ₁, …, λ₄`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section
`canx:reciprocity` and equation `deg:eq:entry-reciprocal`. For a field `F` of characteristic `0`,
the canonical datum `(1, -h; -h, τ)` with shifts `B, C` at the point `X = x/(1 - x)`,
`Y = y/(1 - y)` and the transformed datum

`h* = 1/h`, `τ* = 1 + (1 - τ)/h²` (`tauS`), `B* = 1/2 + (B - 1/2)/h` (`BS`),
`C* = (τ - 1)(B - 1/2)/h² + C/h + 1/2 - 1/(2h)` (`CS`), at `X* = -y`, `Y* = -x`,

satisfy

* `D* = -((1 - x)(1 - y)/h²) D` (`hessDet_recip`);
* `λⱼ = 0 ⟹ λⱼ* = 0` for `j = 2, 3, 4` (`lam_recip`; in fact `λⱼ* = (-1)ʲ λⱼ`, `Psi_recip`);
* `λ₁* = κ - λ₁` with the explicit `κ` (`kappa`, `lam_recip_one`).

The proof evaluates the polynomial identities of `RecipData.lean` at the point `recipVal` of the
chart: the three monomial relations hold there (`eval_cancel3`), the substituted universal `Ψⱼ`
are the two `Ψⱼ` by `Univ.eval_PsiU` (`eval_origPoly`, `eval_starPoly`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Calc NahmDR.QPoly NahmDR.Univ

namespace NahmDR.Recip

/-! ## Cancellation of the three relations -/

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem set_comm' : ∀ (m : Mon) (i j x y : ℕ), i ≠ j →
    (m.set i x).set j y = (m.set j y).set i x
  | [], _, _, _, _, _ => rfl
  | _ :: _, 0, 0, _, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _, _ => rfl
  | e :: es, i + 1, j + 1, x, y, h =>
    congrArg (e :: ·) (set_comm' es i j x y fun hij => h (by rw [hij]))

/-- Cancelling `vᵢ vⱼ = 1` in a monomial does not change its value. -/
theorem evalMon_cancelPair (v : ℕ → R) (i j : ℕ) (hij : i ≠ j) (h : v i * v j = 1) (m : Mon) :
    evalMon v (cancelPair i j m) = evalMon v m := by
  obtain ⟨a, ha⟩ : ∃ a, a = m.getD i 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = m.getD j 0 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = min a b := ⟨_, rfl⟩
  have hka : k ≤ a := by rw [hk]; exact min_le_left _ _
  have hkb : k ≤ b := by rw [hk]; exact min_le_right _ _
  have hc : cancelPair i j m = (m.set i (a - k)).set j (b - k) := by
    unfold cancelPair
    rw [← ha, ← hb, ← hk]
  -- the monomial
  have x1 : evalMon v m = v i ^ a * evalMon v (m.set i 0) := by
    rw [ha]
    exact evalMon_extract v m i
  have x2 : evalMon v (m.set i 0) = v j ^ b * evalMon v ((m.set i 0).set j 0) := by
    have e := evalMon_extract v (m.set i 0) j
    rw [getD_set_ne m i j 0 hij.symm, ← hb] at e
    exact e
  -- the cancelled monomial
  have hbj : (m.set i (a - k)).getD j 0 = b := by
    rw [getD_set_ne m i j (a - k) hij.symm, ← hb]
  have hle1 : b - k ≤ (m.set i (a - k)).getD j 0 := by
    rw [hbj]
    exact Nat.sub_le _ _
  have g1 : ((m.set i (a - k)).set j (b - k)).getD j 0 = b - k :=
    UProd.getD_set_le (m.set i (a - k)) j (b - k) hle1
  have y1 : evalMon v ((m.set i (a - k)).set j (b - k)) =
      v j ^ (b - k) * evalMon v ((m.set i (a - k)).set j 0) := by
    have e := evalMon_extract v ((m.set i (a - k)).set j (b - k)) j
    rw [g1, UProd.set_set_self] at e
    exact e
  have hle2 : a - k ≤ (m.set j 0).getD i 0 := by
    rw [getD_set_ne m j i 0 hij, ← ha]
    exact Nat.sub_le _ _
  have g2 : ((m.set j 0).set i (a - k)).getD i 0 = a - k :=
    UProd.getD_set_le (m.set j 0) i (a - k) hle2
  have y2 : evalMon v ((m.set i (a - k)).set j 0) =
      v i ^ (a - k) * evalMon v ((m.set i 0).set j 0) := by
    have e := evalMon_extract v ((m.set j 0).set i (a - k)) i
    rw [g2, UProd.set_set_self] at e
    rw [set_comm' m i j (a - k) 0 hij, e, set_comm' m j i 0 0 hij.symm]
  have pa : v i ^ a = v i ^ (a - k) * v i ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hka]
  have pb : v j ^ b = v j ^ (b - k) * v j ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkb]
  have hone : v i ^ k * v j ^ k = 1 := by rw [← mul_pow, h, one_pow]
  rw [hc, y1, y2, x1, x2, pa, pb]
  linear_combination (-(v i ^ (a - k) * v j ^ (b - k) *
    evalMon v ((m.set i 0).set j 0))) * hone

/-- **Cancelling the three relations does not change the value where they hold.** -/
theorem eval_cancel3 (v : ℕ → R) (h1 : v 0 * v 26 = 1) (h2 : v 1 * v 27 = 1)
    (h3 : v 28 * v 29 = 1) (p : QPoly) : eval v (cancel3 p) = eval v p := by
  have n1 : (0 : ℕ) ≠ 26 := by norm_num
  have n2 : (1 : ℕ) ≠ 27 := by norm_num
  have n3 : (28 : ℕ) ≠ 29 := by norm_num
  rw [cancel3, eval_normalize, eval_eq_sum, eval_eq_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  obtain ⟨m, c⟩ := t
  simp only [Function.comp_apply]
  rw [evalMon_cancelPair v 28 29 n3 h3, evalMon_cancelPair v 1 27 n2 h2,
    evalMon_cancelPair v 0 26 n1 h1]

/-- Padding the monomials does not change the value. -/
theorem eval_pad (v : ℕ → R) (p : QPoly) : eval v (pad p) = eval v p := by
  have h1 : evalMon v (List.replicate nvR 0) = 1 := evalMonAux_replicate v 0 nvR
  rw [pad, eval_eq_sum, eval_eq_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  obtain ⟨m, c⟩ := t
  simp only [Function.comp_apply]
  rw [evalMon_mulMon, h1, mul_one]

theorem applyAll_mem' (v : ℕ → R) : ∀ L : List (ℕ × QPoly), (L.map Prod.fst).Nodup →
    ∀ i s, (i, s) ∈ L → applyAll v L i = eval v s
  | [], _, _, _, h => by simp at h
  | (j, t) :: L, hnd, i, s, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with h' | h'
    · rw [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      simp only [applyAll, Function.update_self]
    · have hij : i ≠ j := by
        rintro rfl
        exact hnd.1 (List.mem_map.mpr ⟨_, h', rfl⟩)
      rw [applyAll, Function.update_of_ne hij]
      exact applyAll_mem' v L hnd.2 i s h'

theorem eval_eq_of_sub' (v : ℕ → R) {p q : QPoly} (h : sub p q = []) :
    eval v p = eval v q := by
  have e := congrArg (eval v) h
  rw [eval_sub, eval_nil] at e
  exact sub_eq_zero.mp e

end Alg

/-! ## The checks -/

theorem subsOK_facts {L : List (ℕ × QPoly)} (h : subsOK L = true) :
    (∀ is ∈ L, (2 ≤ is.1 ∧ is.1 < 26) ∧
      ∀ t ∈ is.2, ∀ k, 2 ≤ k → k < 26 → t.1.getD k 0 = 0) ∧ (L.map Prod.fst).Nodup := by
  unfold subsOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun is his => ?_, of_decide_eq_true h2⟩
  have h3 : (decide (2 ≤ is.1 ∧ is.1 < 26) && is.2.all fun t => midZero t.1) = true :=
    List.all_eq_true.mp h1 is his
  rw [Bool.and_eq_true, List.all_eq_true] at h3
  refine ⟨of_decide_eq_true h3.1, fun t ht k hk2 hk26 => ?_⟩
  have hm : midZero t.1 = true := h3.2 t ht
  have h5 : decide (t.1.getD (k - 2 + 2) 0 = 0) = true :=
    List.all_eq_true.mp hm (k - 2) (List.mem_range.mpr (by omega))
  have h6 : t.1.getD (k - 2 + 2) 0 = 0 := of_decide_eq_true h5
  rwa [Nat.sub_add_cancel hk2] at h6

theorem recip_facts (h : recipChk PsiUs = true) :
    (∀ j ∈ [2, 3, 4], sub (cancel3 (starPoly PsiUs j))
        (cancel3 (mul (facR j) (origPoly PsiUs j))) = []) ∧
      sub (cancel3 (starPoly PsiUs 1))
        (cancel3 (mul (facR 1) (sub (origPoly PsiUs 1) (mul kapR (pow nvR sDo 3))))) = [] := by
  unfold recipChk at h
  rw [Bool.and_eq_true] at h
  exact ⟨fun j hj => of_decide_eq_true (List.all_eq_true.mp h.1 j hj), of_decide_eq_true h.2⟩

/-! ## The substitution lists -/

theorem omemP {k : ℕ} (hk : k ≤ 8) :
    (8 + k, evalPQ nvR k (sub ru (const nvR 1))) ∈ origSubs := by
  unfold origSubs
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

theorem omemQ {k : ℕ} (hk : k ≤ 8) :
    (17 + k, evalPQ nvR k (sub rwv (const nvR 1))) ∈ origSubs := by
  unfold origSubs
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

theorem omem4 : ((4 : ℕ), rh) ∈ origSubs := by
  unfold origSubs
  apply List.mem_append_right
  simp

theorem omem5 : ((5 : ℕ), ru) ∈ origSubs := by
  unfold origSubs
  apply List.mem_append_right
  simp

theorem omem3 : ((3 : ℕ), s11o) ∈ origSubs := by
  unfold origSubs
  apply List.mem_append_right
  simp

theorem omem2 : ((2 : ℕ), sDo) ∈ origSubs := by
  unfold origSubs
  apply List.mem_append_right
  simp

theorem omem6 : ((6 : ℕ), rB) ∈ origSubs := by
  unfold origSubs
  apply List.mem_append_right
  simp

theorem omem7 : ((7 : ℕ), rC) ∈ origSubs := by
  unfold origSubs
  apply List.mem_append_right
  simp

theorem smemP {k : ℕ} (hk : k ≤ 8) :
    (8 + k, evalPQ nvR k (sub rwb (const nvR 1))) ∈ starSubs := by
  unfold starSubs
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

theorem smemQ {k : ℕ} (hk : k ≤ 8) :
    (17 + k, evalPQ nvR k (sub rub (const nvR 1))) ∈ starSubs := by
  unfold starSubs
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

theorem smem4 : ((4 : ℕ), rhb) ∈ starSubs := by
  unfold starSubs
  apply List.mem_append_right
  simp

theorem smem5 : ((5 : ℕ), rwb) ∈ starSubs := by
  unfold starSubs
  apply List.mem_append_right
  simp

theorem smem3 : ((3 : ℕ), s11s) ∈ starSubs := by
  unfold starSubs
  apply List.mem_append_right
  simp

theorem smem2 : ((2 : ℕ), sDs) ∈ starSubs := by
  unfold starSubs
  apply List.mem_append_right
  simp

theorem smem6 : ((6 : ℕ), sBs) ∈ starSubs := by
  unfold starSubs
  apply List.mem_append_right
  simp

theorem smem7 : ((7 : ℕ), sCs) ∈ starSubs := by
  unfold starSubs
  apply List.mem_append_right
  simp

/-! ## The transformed datum and the point of the chart -/

section Defs

variable {F : Type*} [Field F]

/-- `τ* = (1 + h² - τ)/h²`. -/
def tauS (h τ : F) : F := 1 + (1 - τ) * h⁻¹ ^ 2

/-- `B* = 1/2 + (B - 1/2)/h`. -/
def BS (h B : F) : F := 1 / 2 + (B - 1 / 2) * h⁻¹

/-- `C* = (τ - 1)(B - 1/2)/h² + C/h + (h - 1)/(2h)`. -/
def CS (h τ B C : F) : F := (τ - 1) * (B - 1 / 2) * h⁻¹ ^ 2 + C * h⁻¹ + 1 / 2 - h⁻¹ / 2

/-- The constant `κ` with `λ₁* = κ - λ₁`. -/
def kappa (h τ B C : F) : F :=
  1 / 8 * h⁻¹ ^ 2 * (-4 * B ^ 2 * τ + 4 * B ^ 2 - 8 * B * C * h + 4 * B * h + 4 * B * τ - 4 * B +
    4 * C * h + 2 * h ^ 2 - 2 * h - τ + 1)

/-- The point of the reciprocity chart. -/
def recipVal (x y h τ B C : F) (i : ℕ) : F :=
  if i = 0 then 1 - x else if i = 1 then 1 - y else if i = 26 then (1 - x)⁻¹ else
    if i = 27 then (1 - y)⁻¹ else if i = 28 then h else if i = 29 then h⁻¹ else
      if i = 30 then τ else if i = 31 then B else if i = 32 then C else 0

theorem rv0 (x y h τ B C : F) : recipVal x y h τ B C 0 = 1 - x := by simp [recipVal]

theorem rv1 (x y h τ B C : F) : recipVal x y h τ B C 1 = 1 - y := by simp [recipVal]

theorem rv26 (x y h τ B C : F) : recipVal x y h τ B C 26 = (1 - x)⁻¹ := by simp [recipVal]

theorem rv27 (x y h τ B C : F) : recipVal x y h τ B C 27 = (1 - y)⁻¹ := by simp [recipVal]

theorem rv28 (x y h τ B C : F) : recipVal x y h τ B C 28 = h := by simp [recipVal]

theorem rv29 (x y h τ B C : F) : recipVal x y h τ B C 29 = h⁻¹ := by simp [recipVal]

theorem rv30 (x y h τ B C : F) : recipVal x y h τ B C 30 = τ := by simp [recipVal]

theorem rv31 (x y h τ B C : F) : recipVal x y h τ B C 31 = B := by simp [recipVal]

theorem rv32 (x y h τ B C : F) : recipVal x y h τ B C 32 = C := by simp [recipVal]

end Defs

variable {F : Type*} [Field F] [CharZero F]

theorem eval_evalPQR (v : ℕ → F) (k : ℕ) (u : QPoly) :
    eval v (evalPQ nvR k u) = evalP k (eval v u) := by
  rw [evalPQ, eval_hornerQ, evalP_eq_hornerVal]

/-- The three relations hold at the point of the chart. -/
theorem eval_c3 {x y h : F} (τ B C : F) (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0) (hh : h ≠ 0)
    (p : QPoly) :
    eval (recipVal x y h τ B C) (cancel3 p) = eval (recipVal x y h τ B C) p := by
  have h1 : recipVal x y h τ B C 0 * recipVal x y h τ B C 26 = 1 := by
    rw [rv0, rv26]
    exact mul_inv_cancel₀ hx
  have h2 : recipVal x y h τ B C 1 * recipVal x y h τ B C 27 = 1 := by
    rw [rv1, rv27]
    exact mul_inv_cancel₀ hy
  have h3 : recipVal x y h τ B C 28 * recipVal x y h τ B C 29 = 1 := by
    rw [rv28, rv29]
    exact mul_inv_cancel₀ hh
  exact eval_cancel3 _ h1 h2 h3 p

/-- `D` in the chart. -/
theorem eval_sDo {x y h τ X Y : F} (B C : F) (hX : 1 + X = (1 - x)⁻¹)
    (hY : 1 + Y = (1 - y)⁻¹) :
    eval (recipVal x y h τ B C) sDo = hessDet 1 (-h) τ X Y := by
  simp only [sDo, s11o, ru, rwv, rh, rtau, eval_sub, eval_add, eval_mul, eval_const, eval_var,
    algebraMap_F, rv26, rv27, rv28, rv30, Rat.cast_one]
  rw [hessDet, ← hX, ← hY]
  ring

/-- `κ` in the chart. -/
theorem eval_kapR (x y h τ B C : F) :
    eval (recipVal x y h τ B C) kapR = kappa h τ B C := by
  simp only [kapR, kapNum, rB, rC, rh, rhb, rtau, eval_smul, eval_add, eval_mul, eval_const,
    eval_var, algebraMap_F, rv28, rv29, rv30, rv31, rv32]
  rw [kappa]
  push_cast
  ring

/-- The factor `((1 - x)(1 - y)/h²)^{3j}` in the chart. -/
theorem eval_facR (x y h τ B C : F) (j : ℕ) :
    eval (recipVal x y h τ B C) (facR j) = ((1 - x) * (1 - y) * h⁻¹ ^ 2) ^ (3 * j) := by
  have e : eval (recipVal x y h τ B C) (mul rub (mul rwb (mul rhb rhb))) =
      (1 - x) * (1 - y) * h⁻¹ ^ 2 := by
    simp only [rub, rwb, rhb, eval_mul, eval_var, rv0, rv1, rv29]
    ring
  rw [facR, eval_pow, e]

/-- **The substituted universal `Ψⱼ` of the original datum.** -/
theorem eval_origPoly {x y h τ X Y : F} (B C : F) (hX : 1 + X = (1 - x)⁻¹)
    (hY : 1 + Y = (1 - y)⁻¹) (hD : hessDet 1 (-h) τ X Y ≠ 0) {j : ℕ} (hj1 : 1 ≤ j)
    (hj4 : j ≤ 4) :
    eval (recipVal x y h τ B C) (origPoly PsiUs j) = Psi 1 (-h) τ B C X Y j := by
  obtain ⟨hdeg, -, -, -⟩ := checks_split
  obtain ⟨hso, -, -⟩ := recipChecks_split
  obtain ⟨hs1, hnd⟩ := subsOK_facts hso
  obtain ⟨w, hw⟩ : ∃ w : ℕ → F, w = applyAll (recipVal x y h τ B C) origSubs := ⟨_, rfl⟩
  have hwm : ∀ i s, (i, s) ∈ origSubs → w i = eval (recipVal x y h τ B C) s := by
    rw [hw]
    exact applyAll_mem' _ origSubs hnd
  have eX : eval (recipVal x y h τ B C) (sub ru (const nvR 1)) = X := by
    simp only [ru, eval_sub, eval_const, eval_var, algebraMap_F, rv26, Rat.cast_one]
    rw [← hX]
    ring
  have eY : eval (recipVal x y h τ B C) (sub rwv (const nvR 1)) = Y := by
    simp only [rwv, eval_sub, eval_const, eval_var, algebraMap_F, rv27, Rat.cast_one]
    rw [← hY]
    ring
  have w2 : w 2 = hessDet 1 (-h) τ X Y := by rw [hwm 2 _ omem2, eval_sDo B C hX hY]
  have w3 : w 3 = τ + Y := by
    rw [hwm 3 _ omem3]
    simp only [s11o, rwv, rtau, eval_sub, eval_add, eval_const, eval_var, algebraMap_F, rv27,
      rv30, Rat.cast_one]
    rw [← hY]
    ring
  have w4 : w 4 = -(-h) := by rw [hwm 4 _ omem4, rh, eval_var, rv28, neg_neg]
  have w5 : w 5 = 1 + X := by rw [hwm 5 _ omem5, ru, eval_var, rv26, hX]
  have w6 : w 6 = B := by rw [hwm 6 _ omem6, rB, eval_var, rv31]
  have w7 : w 7 = C := by rw [hwm 7 _ omem7, rC, eval_var, rv32]
  have wP : ∀ k ≤ 8, w (8 + k) = evalP k X := by
    intro k hk
    rw [hwm _ _ (omemP hk), eval_evalPQR, eX]
  have wQ : ∀ k ≤ 8, w (17 + k) = evalP k Y := by
    intro k hk
    rw [hwm _ _ (omemQ hk), eval_evalPQR, eY]
  have hUV : UVal w 1 (-h) τ B C X Y := ⟨w2, w3, w4, w5, w6, w7, wP, wQ⟩
  have hsub : eval (recipVal x y h τ B C) (origPoly PsiUs j) = eval w (get PsiUs j) := by
    rw [origPoly, UProd.eval_substAll' _ origSubs _ hs1, ← hw, eval_pad]
  rw [hsub, eval_PsiU w hUV hD hdeg hj1 hj4]

/-- **The substituted universal `Ψⱼ` of the transformed datum.** -/
theorem eval_starPoly {x y h τ : F} (B C : F)
    (hD : hessDet 1 (-h⁻¹) (tauS h τ) (-y) (-x) ≠ 0) {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    eval (recipVal x y h τ B C) (starPoly PsiUs j) =
      Psi 1 (-h⁻¹) (tauS h τ) (BS h B) (CS h τ B C) (-y) (-x) j := by
  obtain ⟨hdeg, -, -, -⟩ := checks_split
  obtain ⟨-, hss, -⟩ := recipChecks_split
  obtain ⟨hs1, hnd⟩ := subsOK_facts hss
  obtain ⟨w, hw⟩ : ∃ w : ℕ → F, w = applyAll (recipVal x y h τ B C) starSubs := ⟨_, rfl⟩
  have hwm : ∀ i s, (i, s) ∈ starSubs → w i = eval (recipVal x y h τ B C) s := by
    rw [hw]
    exact applyAll_mem' _ starSubs hnd
  have eX : eval (recipVal x y h τ B C) (sub rwb (const nvR 1)) = -y := by
    simp only [rwb, eval_sub, eval_const, eval_var, algebraMap_F, rv1, Rat.cast_one]
    ring
  have eY : eval (recipVal x y h τ B C) (sub rub (const nvR 1)) = -x := by
    simp only [rub, eval_sub, eval_const, eval_var, algebraMap_F, rv0, Rat.cast_one]
    ring
  have w2 : w 2 = hessDet 1 (-h⁻¹) (tauS h τ) (-y) (-x) := by
    rw [hwm 2 _ smem2]
    simp only [sDs, s11s, rwb, rub, rhb, rtau, eval_sub, eval_add, eval_mul, eval_var, rv0, rv1,
      rv29, rv30]
    rw [hessDet, tauS]
    ring
  have w3 : w 3 = tauS h τ + -x := by
    rw [hwm 3 _ smem3]
    simp only [s11s, rub, rhb, rtau, eval_sub, eval_add, eval_mul, eval_var, rv0, rv29, rv30]
    rw [tauS]
    ring
  have w4 : w 4 = -(-h⁻¹) := by rw [hwm 4 _ smem4, rhb, eval_var, rv29, neg_neg]
  have w5 : w 5 = 1 + -y := by
    rw [hwm 5 _ smem5, rwb, eval_var, rv1]
    ring
  have w6 : w 6 = BS h B := by
    rw [hwm 6 _ smem6]
    simp only [sBs, rB, rhb, eval_sub, eval_add, eval_mul, eval_const, eval_var, algebraMap_F,
      rv29, rv31]
    rw [BS]
    push_cast <;> ring
  have w7 : w 7 = CS h τ B C := by
    rw [hwm 7 _ smem7]
    simp only [sCs, rB, rC, rhb, rtau, eval_smul, eval_sub, eval_add, eval_mul, eval_const,
      eval_var, algebraMap_F, rv29, rv30, rv31, rv32]
    rw [CS]
    push_cast
    ring
  have wP : ∀ k ≤ 8, w (8 + k) = evalP k (-y) := by
    intro k hk
    rw [hwm _ _ (smemP hk), eval_evalPQR, eX]
  have wQ : ∀ k ≤ 8, w (17 + k) = evalP k (-x) := by
    intro k hk
    rw [hwm _ _ (smemQ hk), eval_evalPQR, eY]
  have hUV : UVal w 1 (-h⁻¹) (tauS h τ) (BS h B) (CS h τ B C) (-y) (-x) :=
    ⟨w2, w3, w4, w5, w6, w7, wP, wQ⟩
  have hsub : eval (recipVal x y h τ B C) (starPoly PsiUs j) = eval w (get PsiUs j) := by
    rw [starPoly, UProd.eval_substAll' _ starSubs _ hs1, ← hw, eval_pad]
  rw [hsub, eval_PsiU w hUV hD hdeg hj1 hj4]

/-! ## The reciprocity -/

/-- **`D* = -((1 - x)(1 - y)/h²) D`.** -/
theorem hessDet_recip {x y h τ X Y : F} (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0) (hh : h ≠ 0)
    (hX : 1 + X = (1 - x)⁻¹) (hY : 1 + Y = (1 - y)⁻¹) :
    hessDet 1 (-h⁻¹) (tauS h τ) (-y) (-x) =
      -((1 - x) * (1 - y) * h⁻¹ ^ 2) * hessDet 1 (-h) τ X Y := by
  have hu : (1 - x) * (1 + X) = 1 := by
    rw [hX]
    exact mul_inv_cancel₀ hx
  have hw : (1 - y) * (1 + Y) = 1 := by
    rw [hY]
    exact mul_inv_cancel₀ hy
  have hhh : h * h⁻¹ = 1 := mul_inv_cancel₀ hh
  unfold hessDet tauS
  linear_combination (h⁻¹ ^ 2) * hw + ((1 - y) * h⁻¹ ^ 2 * (τ + Y)) * hu -
    ((1 - x) * (1 - y) * (1 + h * h⁻¹)) * hhh

theorem fac_ne_zero {x y h : F} (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0) (hh : h ≠ 0) :
    (1 - x) * (1 - y) * h⁻¹ ^ 2 ≠ 0 :=
  mul_ne_zero (mul_ne_zero hx hy) (pow_ne_zero 2 (inv_ne_zero hh))

theorem hessDet_recip_ne {x y h τ X Y : F} (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0) (hh : h ≠ 0)
    (hX : 1 + X = (1 - x)⁻¹) (hY : 1 + Y = (1 - y)⁻¹) (hD : hessDet 1 (-h) τ X Y ≠ 0) :
    hessDet 1 (-h⁻¹) (tauS h τ) (-y) (-x) ≠ 0 := by
  rw [hessDet_recip hx hy hh hX hY]
  exact mul_ne_zero (neg_ne_zero.mpr (fac_ne_zero hx hy hh)) hD

/-- **The reciprocity for `Ψ₂, Ψ₃, Ψ₄`**: `Ψⱼ* = ((1 - x)(1 - y)/h²)^{3j} Ψⱼ`. -/
theorem Psi_recip {x y h τ X Y : F} (B C : F) (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0) (hh : h ≠ 0)
    (hX : 1 + X = (1 - x)⁻¹) (hY : 1 + Y = (1 - y)⁻¹) (hD : hessDet 1 (-h) τ X Y ≠ 0)
    {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4) :
    Psi 1 (-h⁻¹) (tauS h τ) (BS h B) (CS h τ B C) (-y) (-x) j =
      ((1 - x) * (1 - y) * h⁻¹ ^ 2) ^ (3 * j) * Psi 1 (-h) τ B C X Y j := by
  have hDs := hessDet_recip_ne hx hy hh hX hY hD
  obtain ⟨-, -, hchk⟩ := recipChecks_split
  obtain ⟨hr, -⟩ := recip_facts hchk
  have hj' : j ∈ [2, 3, 4] := by rcases hj with rfl | rfl | rfl <;> simp
  have hj1 : 1 ≤ j := by rcases hj with rfl | rfl | rfl <;> norm_num
  have hj4 : j ≤ 4 := by rcases hj with rfl | rfl | rfl <;> norm_num
  have e := eval_eq_of_sub' (recipVal x y h τ B C) (hr j hj')
  rw [eval_c3 τ B C hx hy hh, eval_c3 τ B C hx hy hh, eval_mul, eval_facR,
    eval_starPoly B C hDs hj1 hj4, eval_origPoly B C hX hY hD hj1 hj4] at e
  exact e

/-- **The reciprocity for `Ψ₁`**: `Ψ₁* = ((1 - x)(1 - y)/h²)³ (Ψ₁ - κ D³)`. -/
theorem Psi_recip_one {x y h τ X Y : F} (B C : F) (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0)
    (hh : h ≠ 0) (hX : 1 + X = (1 - x)⁻¹) (hY : 1 + Y = (1 - y)⁻¹)
    (hD : hessDet 1 (-h) τ X Y ≠ 0) :
    Psi 1 (-h⁻¹) (tauS h τ) (BS h B) (CS h τ B C) (-y) (-x) 1 =
      ((1 - x) * (1 - y) * h⁻¹ ^ 2) ^ 3 *
        (Psi 1 (-h) τ B C X Y 1 - kappa h τ B C * hessDet 1 (-h) τ X Y ^ 3) := by
  have hDs := hessDet_recip_ne hx hy hh hX hY hD
  obtain ⟨-, -, hchk⟩ := recipChecks_split
  obtain ⟨-, hr⟩ := recip_facts hchk
  have h11 : (1 : ℕ) ≤ 1 := le_refl 1
  have h14 : (1 : ℕ) ≤ 4 := by norm_num
  have f1 : eval (recipVal x y h τ B C) (facR 1) = ((1 - x) * (1 - y) * h⁻¹ ^ 2) ^ 3 :=
    eval_facR x y h τ B C 1
  have e := eval_eq_of_sub' (recipVal x y h τ B C) hr
  rw [eval_c3 τ B C hx hy hh, eval_c3 τ B C hx hy hh, eval_mul, f1, eval_sub, eval_mul, eval_pow,
    eval_starPoly B C hDs h11 h14, eval_origPoly B C hX hY hD h11 h14, eval_kapR,
    eval_sDo B C hX hY] at e
  exact e

/-- **`λⱼ = 0 ⟹ λⱼ* = 0`** for `j = 2, 3, 4`. -/
theorem lam_recip {x y h τ B C X Y : F} (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0) (hh : h ≠ 0)
    (hX : 1 + X = (1 - x)⁻¹) (hY : 1 + Y = (1 - y)⁻¹) (hD : hessDet 1 (-h) τ X Y ≠ 0)
    {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4) (hl : lam 1 (-h) τ B C X Y j = 0) :
    lam 1 (-h⁻¹) (tauS h τ) (BS h B) (CS h τ B C) (-y) (-x) j = 0 := by
  have hDs := hessDet_recip_ne hx hy hh hX hY hD
  have e := Psi_recip B C hx hy hh hX hY hD hj
  rw [Psi, Psi, hl, mul_zero, mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hDs)

/-- **`λ₁* = κ - λ₁`.** -/
theorem lam_recip_one {x y h τ B C X Y : F} (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0) (hh : h ≠ 0)
    (hX : 1 + X = (1 - x)⁻¹) (hY : 1 + Y = (1 - y)⁻¹) (hD : hessDet 1 (-h) τ X Y ≠ 0) :
    lam 1 (-h⁻¹) (tauS h τ) (BS h B) (CS h τ B C) (-y) (-x) 1 =
      kappa h τ B C - lam 1 (-h) τ B C X Y 1 := by
  have hne : ((1 - x) * (1 - y) * h⁻¹ ^ 2) ^ 3 * hessDet 1 (-h) τ X Y ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (fac_ne_zero hx hy hh)) (pow_ne_zero 3 hD)
  have e := Psi_recip_one B C hx hy hh hX hY hD
  rw [Psi, Psi, hessDet_recip hx hy hh hX hY] at e
  apply mul_left_cancel₀ hne
  linear_combination (-1 : F) * e

/-! ## Rational data -/

theorem cast_tauS (h τ : ℚ) : ((tauS h τ : ℚ) : F) = tauS (h : F) (τ : F) := by
  unfold tauS
  push_cast <;> ring

theorem cast_BS (h B : ℚ) : ((BS h B : ℚ) : F) = BS (h : F) (B : F) := by
  unfold BS
  push_cast <;> ring

theorem cast_CS (h τ B C : ℚ) : ((CS h τ B C : ℚ) : F) = CS (h : F) (τ : F) (B : F) (C : F) := by
  unfold CS
  push_cast <;> ring

theorem cast_kappa (h τ B C : ℚ) :
    ((kappa h τ B C : ℚ) : F) = kappa (h : F) (τ : F) (B : F) (C : F) := by
  unfold kappa
  push_cast <;> ring

end NahmDR.Recip
