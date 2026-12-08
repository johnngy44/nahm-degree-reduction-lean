import NahmDR.UnivProdData
import NahmDR.ProdExtra
import NahmDR.UFlat

/-!
# The product curve class `(τ, C/B, r/B²) ≡ (1, -1, 4) mod 7`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition
`canx:up:prop:unitpart`, the curve class of the product curve `XY = 1`.

At a unit place of the class the residue equation `p + t²q ≡ 2ρ` gives `XY ≡ 1`. On the product
chart (`UnivProdDefs.lean`: `W = 1/X`, `δ = τ - (1 + h)²`, `e = 1/B`, `σ = C/B + 1 + h`) the
equations `λ₂ = λ₃ = λ₄ = 0` become `‖Lⱼ(δ, -eh, σ; W)‖ < μ = max(‖δ‖, ‖eh‖, ‖σ‖)` with the
linear forms `Lⱼ` of the flat chart (`prod_row`, `eval_Lprod`):

* `e^{j+1}Ψⱼ` at the point is within `‖Y - W‖` of its value on the curve (Lipschitz);
* on the curve it is `-X^{3j} Lⱼ(δ, -eh, σ; W)` plus `flatOK` terms (`UnivProdData`);
* `Y = W` or `‖Y - W‖ < ‖δ‖` (`ProdExtra.prod_extra`).

So `UFlat.lin_alg` gives `W ≡ 1`: at every unit place `X ≡ 1` and `y ≡ 4` (`prod_point`,
`prod_place`), and there is at most one unit place (`u_card_le_one_prod`). With `UCap` and
`UFlat`: **Theorem 2.2 (i) for `v₇(h) > 0` with a shift pole**, `[K : ℚ] ≤ 2`, without
exception (`finrank_le_two_pole_all`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.UFlat

namespace NahmDR.UProd

/-! ## Cancellation of `WX = 1` -/

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem getD_set_le : ∀ (m : Mon) (i x : ℕ), x ≤ m.getD i 0 → (m.set i x).getD i 0 = x
  | [], i, x, h => by
    have h1 : ([] : Mon).getD i 0 = 0 := rfl
    rw [h1] at h
    have h0 : x = 0 := Nat.le_zero.mp h
    rw [h0]
    rfl
  | _ :: _, 0, _, _ => rfl
  | _ :: es, i + 1, x, h => getD_set_le es i x h

theorem set_set_self : ∀ (m : Mon) (i x y : ℕ), (m.set i x).set i y = m.set i y
  | [], _, _, _ => rfl
  | _ :: _, 0, _, _ => rfl
  | e :: es, i + 1, x, y => congrArg (e :: ·) (set_set_self es i x y)

theorem evalMon_cancel (v : ℕ → R) (h : v 0 * v 26 = 1) :
    ∀ m : Mon, evalMon v (cancelMon m) = evalMon v m
  | [] => rfl
  | b :: es => by
    obtain ⟨a, ha⟩ : ∃ a, a = es.getD 25 0 := ⟨_, rfl⟩
    have hk1 : min a b ≤ a := min_le_left _ _
    have hk2 : min a b ≤ b := min_le_right _ _
    have e1 : evalMon v (b :: es) = v 0 ^ b * evalMonAux v 1 es := rfl
    have e2 : evalMon v (cancelMon (b :: es)) =
        v 0 ^ (b - min a b) * evalMonAux v 1 (es.set 25 (a - min a b)) := by
      rw [ha]
      rfl
    have x1 : evalMonAux v 1 es = v 26 ^ es.getD 25 0 * evalMonAux v 1 (es.set 25 0) :=
      evalMonAux_extract v es 25 1
    have x2 : evalMonAux v 1 (es.set 25 (a - min a b)) =
        v 26 ^ (es.set 25 (a - min a b)).getD 25 0 *
          evalMonAux v 1 ((es.set 25 (a - min a b)).set 25 0) :=
      evalMonAux_extract v (es.set 25 (a - min a b)) 25 1
    have hle : a - min a b ≤ es.getD 25 0 := by
      rw [← ha]
      exact Nat.sub_le _ _
    rw [getD_set_le es 25 (a - min a b) hle, set_set_self] at x2
    rw [← ha] at x1
    have hb : v 0 ^ b = v 0 ^ (b - min a b) * v 0 ^ min a b := by
      rw [← pow_add, Nat.sub_add_cancel hk2]
    have hav : v 26 ^ a = v 26 ^ (a - min a b) * v 26 ^ min a b := by
      rw [← pow_add, Nat.sub_add_cancel hk1]
    have hone : v 0 ^ min a b * v 26 ^ min a b = 1 := by rw [← mul_pow, h, one_pow]
    rw [e1, e2, x1, x2, hb, hav]
    linear_combination (-(v 0 ^ (b - min a b) * v 26 ^ (a - min a b) *
      evalMonAux v 1 (es.set 25 0))) * hone

/-- **Cancelling `WX = 1` does not change the value where `WX = 1`.** -/
theorem eval_cancelXW (v : ℕ → R) (h : v 0 * v 26 = 1) (p : QPoly) :
    eval v (cancelXW p) = eval v p := by
  rw [cancelXW, eval_normalize, eval_eq_sum, eval_eq_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  obtain ⟨m, c⟩ := t
  simp only [Function.comp_apply]
  rw [evalMon_cancel v h]

/-! ## Substitutions that leave the variables outside `[lo, n)` alone -/

theorem applyAll_of_out (v : ℕ → R) {lo n : ℕ} :
    ∀ L : List (ℕ × QPoly), (∀ is ∈ L, lo ≤ is.1 ∧ is.1 < n) →
      ∀ k, (k < lo ∨ n ≤ k) → applyAll v L k = v k
  | [], _, _, _ => rfl
  | (i, s) :: L, h, k, hk => by
    have hi : lo ≤ i ∧ i < n := h (i, s) (by simp)
    rw [applyAll, Function.update_of_ne (show k ≠ i by omega),
      applyAll_of_out v L (fun is his => h is (List.mem_cons_of_mem _ his)) k hk]

/-- **A chain of substitutions** of variables in `[lo, n)` by polynomials in the other
variables. -/
theorem eval_substAll' (v : ℕ → R) {lo n : ℕ} :
    ∀ (L : List (ℕ × QPoly)) (p : QPoly),
      (∀ is ∈ L, (lo ≤ is.1 ∧ is.1 < n) ∧
        ∀ t ∈ is.2, ∀ k, lo ≤ k → k < n → t.1.getD k 0 = 0) →
      eval v (substAll L p) = eval (applyAll v L) p
  | [], _, _ => rfl
  | (i, s) :: L, p, h => by
    have hL : ∀ is ∈ L, (lo ≤ is.1 ∧ is.1 < n) ∧
        ∀ t ∈ is.2, ∀ k, lo ≤ k → k < n → t.1.getD k 0 = 0 :=
      fun is his => h is (List.mem_cons_of_mem _ his)
    have hs := h (i, s) (by simp)
    rw [substAll, eval_substAll' v L _ hL, eval_substVar, applyAll]
    congr 2
    refine eval_congr s fun t ht k hk => ?_
    refine applyAll_of_out v L (fun is his => (hL is his).1) k ?_
    by_contra hin
    push_neg at hin
    exact hk (hs.2 t ht k hin.1 hin.2)

end Alg

/-- The linear part of the product chart is the one of the flat chart at `X := W`, `h := -h`. -/
theorem eval_Lprod (v : ℕ → C7) (h : v 0 * v 26 = 1) (j : ℕ) :
    eval v (Lprod j) = -(v 26 ^ (3 * j)) *
      eval (Function.update (Function.update v 27 (-v 27)) 26 (v 0)) (Lflat j) := by
  have e0 : Function.update v 27 (-v 27) 0 = v 0 := Function.update_of_ne (by norm_num) _ _
  rw [Lprod, eval_cancelXW v h, eval_mul, eval_smul, eval_pow, LflatW, eval_substVar,
    eval_substVar]
  simp only [vX, vh, vW, eval_var, eval_neg, algebraMap_F, e0]
  push_cast
  ring

/-! ## The substitutions -/

theorem pmem6 : ((6 : ℕ), const nvU 1) ∈ prodSubs := by
  unfold prodSubs
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  simp

theorem pmem7 : ((7 : ℕ), sCp) ∈ prodSubs := by
  unfold prodSubs
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  simp

theorem pmemP {k : ℕ} (hk : k ≤ 8) : (8 + k, evalPQ nvU k vX) ∈ prodSubs := by
  unfold prodSubs
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

theorem pmemQ {k : ℕ} (hk : k ≤ 8) : (17 + k, evalPQ nvU k vW) ∈ prodSubs := by
  unfold prodSubs
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

theorem pmem4 : ((4 : ℕ), vh) ∈ prodSubs := by
  unfold prodSubs
  apply List.mem_append_right
  simp

theorem pmem5 : ((5 : ℕ), vX1) ∈ prodSubs := by
  unfold prodSubs
  apply List.mem_append_right
  simp

theorem pmem3 : ((3 : ℕ), s11p) ∈ prodSubs := by
  unfold prodSubs
  apply List.mem_append_right
  simp

theorem pmem2 : ((2 : ℕ), sDp) ∈ prodSubs := by
  unfold prodSubs
  apply List.mem_append_right
  simp

theorem psubs_facts (h : prodSubsChk = true) :
    (∀ is ∈ prodSubs, (2 ≤ is.1 ∧ is.1 < 26) ∧
      ∀ t ∈ is.2, ∀ k, 2 ≤ k → k < 26 → t.1.getD k 0 = 0) ∧
    (∀ is ∈ prodSubs, ∀ t ∈ is.2, ¬ 7 ∣ t.2.den) ∧ (prodSubs.map Prod.fst).Nodup := by
  unfold prodSubsChk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hE : ∀ is ∈ prodSubs, (2 ≤ is.1 ∧ is.1 < 26) ∧
      ∀ t ∈ is.2, midZero t.1 = true ∧ ¬ 7 ∣ t.2.den := by
    intro is his
    have h3 : (decide (2 ≤ is.1 ∧ is.1 < 26) && is.2.all fun t =>
        midZero t.1 && decide (¬ 7 ∣ t.2.den)) = true :=
      List.all_eq_true.mp h1 is his
    rw [Bool.and_eq_true, List.all_eq_true] at h3
    refine ⟨of_decide_eq_true h3.1, fun t ht => ?_⟩
    have h4 : (midZero t.1 && decide (¬ 7 ∣ t.2.den)) = true := h3.2 t ht
    rw [Bool.and_eq_true] at h4
    exact ⟨h4.1, of_decide_eq_true h4.2⟩
  refine ⟨fun is his => ⟨(hE is his).1, fun t ht k hk2 hk26 => ?_⟩,
    fun is his t ht => ((hE is his).2 t ht).2, of_decide_eq_true h2⟩
  have hm : midZero t.1 = true := ((hE is his).2 t ht).1
  have h5 : decide (t.1.getD (k - 2 + 2) 0 = 0) = true :=
    List.all_eq_true.mp hm (k - 2) (List.mem_range.mpr (by omega))
  have h6 : t.1.getD (k - 2 + 2) 0 = 0 := of_decide_eq_true h5
  rwa [Nat.sub_add_cancel hk2] at h6

theorem prod_facts (h : prodChk PsiUs = true) {j : ℕ} (hj : j ∈ [2, 3, 4]) :
    (sub (prodPoly PsiUs j) (Lprod j)).all flatOK = true :=
  List.all_eq_true.mp h j hj

/-! ## One row -/

/-- **One equation `λⱼ = 0` on the product chart**: `‖Lprod j‖ < μ`. -/
theorem prod_row {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4) {X Y W h τ B C : C7} {v : ℕ → C7}
    (hv : FlatPt v) (v0 : v 0 = W) (v26 : v 26 = X) (v27 : v 27 = h)
    (v28 : v 28 = τ - (1 + h) ^ 2) (v29 : v 29 = B⁻¹) (v30 : v 30 = C * B⁻¹ + 1 + h)
    (hXW : W * X = 1) (hY : ‖Y‖ = 1) (hτY : ‖τ + Y‖ = 1)
    (hD : ‖hessDet 1 (-h) τ X Y‖ = 1) (hB0 : B ≠ 0) (hPsi : Psi 1 (-h) τ B C X Y j = 0)
    (hε : ‖Y - W‖ < flatMu v) (hμ : 0 < flatMu v) :
    ‖eval v (Lprod j)‖ < flatMu v := by
  obtain ⟨hdeg, hint, -, -⟩ := checks_split
  obtain ⟨hpsubs, hpchk⟩ := prodChecks_split
  obtain ⟨hs1, hs2, hnd⟩ := psubs_facts hpsubs
  have hj' : j ∈ [2, 3, 4] := by rcases hj with rfl | rfl | rfl <;> simp
  have hj1 : 1 ≤ j := by rcases hj with rfl | rfl | rfl <;> norm_num
  have hj4 : j ≤ 4 := by rcases hj with rfl | rfl | rfl <;> norm_num
  have hXle : ‖X‖ ≤ 1 := by rw [← v26]; exact hv.le 26
  have hWle : ‖W‖ ≤ 1 := by rw [← v0]; exact hv.le 0
  have h1Xle : ‖1 + X‖ ≤ 1 := FlatExtra.nle_add (by simp) hXle
  have hXWv : v 0 * v 26 = 1 := by rw [v0, v26]; exact hXW
  -- the point of the curve
  obtain ⟨w0, hw0def⟩ : ∃ w : ℕ → C7, w = applyAll v prodSubs := ⟨_, rfl⟩
  have hw0 : ∀ i s, (i, s) ∈ prodSubs → w0 i = eval v s := by
    rw [hw0def]
    exact applyAll_mem v prodSubs hnd
  have hw0le : ∀ i, ‖w0 i‖ ≤ 1 := by
    rw [hw0def]
    exact norm_applyAll_le hv.le prodSubs hs2
  have w0_6 : w0 6 = 1 := by rw [hw0 6 _ pmem6, eval_const, algebraMap_F, Rat.cast_one]
  have w0_7 : w0 7 = C * B⁻¹ := by
    rw [hw0 7 _ pmem7]
    simp only [sCp, vs, vh, eval_add, eval_sub, eval_const, eval_var, algebraMap_F, v30, v27]
    push_cast
    ring
  have w0_P : ∀ k ≤ 8, w0 (8 + k) = evalP k X := by
    intro k hk
    rw [hw0 _ _ (pmemP hk), eval_evalPQ', vX, eval_var, v26]
  have w0_Q : ∀ k ≤ 8, w0 (17 + k) = evalP k W := by
    intro k hk
    rw [hw0 _ _ (pmemQ hk), eval_evalPQ', vW, eval_var, v0]
  have w0_4 : w0 4 = h := by rw [hw0 4 _ pmem4, vh, eval_var, v27]
  have w0_5 : w0 5 = 1 + X := by
    rw [hw0 5 _ pmem5]
    simp only [vX1, vX, eval_add, eval_const, eval_var, algebraMap_F, v26, Rat.cast_one]
  have w0_3 : w0 3 = τ + W := by
    rw [hw0 3 _ pmem3]
    simp only [s11p, vd, vh, vW, eval_add, eval_mul, eval_const, eval_var, algebraMap_F, v28,
      v27, v0]
    push_cast
    ring
  have w0_2 : w0 2 = (1 + X) * τ - h * h + (W + 1) := by
    rw [hw0 2 _ pmem2]
    simp only [sDp, vX1, vX, vd, vh, vW, eval_add, eval_sub, eval_mul, eval_const, eval_var,
      algebraMap_F, v28, v27, v26, v0]
    push_cast
    ring
  have w0_29 : w0 29 = B⁻¹ := by
    rw [hw0def, applyAll_of_out v prodSubs (fun is his => (hs1 is his).1) 29
      (Or.inr (by norm_num)), v29]
  -- the true point
  obtain ⟨wa, hwa⟩ : ∃ w : ℕ → C7, ∀ i, w i = if i = 2 then hessDet 1 (-h) τ X Y else
      if i = 3 then τ + Y else if 17 ≤ i ∧ i ≤ 25 then evalP (i - 17) Y else w0 i :=
    ⟨fun i => if i = 2 then hessDet 1 (-h) τ X Y else if i = 3 then τ + Y else
      if 17 ≤ i ∧ i ≤ 25 then evalP (i - 17) Y else w0 i, fun _ => rfl⟩
  obtain ⟨wc, hwc⟩ : ∃ w : ℕ → C7, ∀ i, w i = if i = 6 then B else if i = 7 then C else wa i :=
    ⟨fun i => if i = 6 then B else if i = 7 then C else wa i, fun _ => rfl⟩
  have wa2 : wa 2 = hessDet 1 (-h) τ X Y := by
    rw [hwa, if_pos (rfl : (2 : ℕ) = 2)]
  have wa3 : wa 3 = τ + Y := by
    rw [hwa, if_neg (show (3 : ℕ) ≠ 2 by decide), if_pos (rfl : (3 : ℕ) = 3)]
  have waQ : ∀ k ≤ 8, wa (17 + k) = evalP k Y := by
    intro k hk
    rw [hwa, if_neg (show 17 + k ≠ 2 by omega), if_neg (show 17 + k ≠ 3 by omega),
      if_pos (show 17 ≤ 17 + k ∧ 17 + k ≤ 25 by omega), Nat.add_sub_cancel_left]
  have wa_of : ∀ i, i ≠ 2 → i ≠ 3 → ¬(17 ≤ i ∧ i ≤ 25) → wa i = w0 i := by
    intro i h2 h3 h17
    rw [hwa, if_neg h2, if_neg h3, if_neg h17]
  have wc6 : wc 6 = B := by rw [hwc, if_pos (rfl : (6 : ℕ) = 6)]
  have wc7 : wc 7 = C := by
    rw [hwc, if_neg (show (7 : ℕ) ≠ 6 by decide), if_pos (rfl : (7 : ℕ) = 7)]
  have wc_of : ∀ i, i ≠ 6 → i ≠ 7 → wc i = wa i := by
    intro i h6 h7
    rw [hwc, if_neg h6, if_neg h7]
  have hUV : UVal wc 1 (-h) τ B C X Y := by
    refine ⟨?_, ?_, ?_, ?_, wc6, wc7, ?_, ?_⟩
    · rw [wc_of 2 (by norm_num) (by norm_num), wa2]
    · rw [wc_of 3 (by norm_num) (by norm_num), wa3]
    · rw [wc_of 4 (by norm_num) (by norm_num), wa_of 4 (by norm_num) (by norm_num) (by omega),
        w0_4, neg_neg]
    · rw [wc_of 5 (by norm_num) (by norm_num), wa_of 5 (by norm_num) (by norm_num) (by omega),
        w0_5]
    · intro k hk
      rw [wc_of (8 + k) (by omega) (by omega), wa_of (8 + k) (by omega) (by omega) (by omega),
        w0_P k hk]
    · intro k hk
      rw [wc_of (17 + k) (by omega) (by omega), waQ k hk]
  have hD0 : hessDet 1 (-h) τ X Y ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hD
    exact zero_ne_one hD
  have hPU : eval wc (get PsiUs j) = 0 := by
    rw [eval_PsiU wc hUV hD0 hdeg hj1 hj4, hPsi]
  have hPint := int_facts hint hj'
  -- homogenization at the true point
  have hact : eval wa (eHomog j (get PsiUs j)) = 0 := by
    have hwa6 : wa 6 = 1 := by rw [wa_of 6 (by norm_num) (by norm_num) (by omega), w0_6]
    have hwa29 : wa 29 = B⁻¹ := by rw [wa_of 29 (by norm_num) (by norm_num) (by omega), w0_29]
    have hwc6 : wc 6 * B⁻¹ = 1 := by rw [wc6, mul_inv_cancel₀ hB0]
    have hwa7 : wa 7 = wc 7 * B⁻¹ := by
      rw [wa_of 7 (by norm_num) (by norm_num) (by omega), w0_7, wc7]
    rw [eval_eHomog j (get PsiUs j) (fun t ht => (hPint t ht).2) wa wc hwa6 hwa29 hwc6 hwa7
      (fun i h6 h7 => (wc_of i h6 h7).symm), hPU, mul_zero]
  -- the true point is close to the curve
  have hwale : ∀ i, ‖wa i‖ ≤ 1 := by
    intro i
    rw [hwa]
    split_ifs
    · exact hD.le
    · exact hτY.le
    · exact evalP_le hY.le _
    · exact hw0le i
  have hdiff : ∀ i, ‖wa i - w0 i‖ ≤ ‖Y - W‖ := by
    intro i
    by_cases h2 : i = 2
    · rw [h2, wa2, w0_2]
      have e : hessDet 1 (-h) τ X Y - ((1 + X) * τ - h * h + (W + 1)) =
          (1 + X) * (Y - W) := by
        rw [hessDet]
        linear_combination hXW
      rw [e, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) h1Xle
    by_cases h3 : i = 3
    · rw [h3, wa3, w0_3]
      have e : τ + Y - (τ + W) = Y - W := by ring
      exact le_of_eq (by rw [e])
    by_cases h17 : 17 ≤ i ∧ i ≤ 25
    · have hwi : wa i = evalP (i - 17) Y := by
        rw [hwa, if_neg h2, if_neg h3, if_pos h17]
      have hq := w0_Q (i - 17) (by omega)
      rw [show 17 + (i - 17) = i by omega] at hq
      rw [hwi, hq]
      exact evalP_sub_le hY.le hWle _
    · rw [wa_of i h2 h3 h17, sub_self, norm_zero]
      exact norm_nonneg _
  have hlip : ‖eval wa (eHomog j (get PsiUs j)) - eval w0 (eHomog j (get PsiUs j))‖ ≤
      ‖Y - W‖ := by
    rw [eHomog, eval_normalize, eval_normalize]
    refine norm_eval_sub_le hwale hw0le (norm_nonneg _) hdiff _ fun t ht => ?_
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    exact (hPint t0 ht0).1
  -- substitution and classification
  have hsubst : eval v (prodPoly PsiUs j) = eval w0 (eHomog j (get PsiUs j)) := by
    rw [prodPoly, eval_cancelXW v hXWv, eval_substAll' v prodSubs _ hs1, ← hw0def]
  have hcl : ‖eval v (prodPoly PsiUs j) - eval v (Lprod j)‖ < flatMu v := by
    rw [← eval_sub]
    exact norm_flat_lt hv hμ _ (prod_facts hpchk hj')
  have key : eval v (Lprod j) = -(eval v (prodPoly PsiUs j) - eval v (Lprod j)) +
      -(eval wa (eHomog j (get PsiUs j)) - eval w0 (eHomog j (get PsiUs j))) := by
    rw [hsubst, hact]
    ring
  rw [key]
  exact FlatExtra.nlt_add (by rw [norm_neg]; exact hcl) (by rw [norm_neg]; exact hlip.trans_lt hε)

/-! ## A unit point of the product class -/

/-- The point of the product chart. -/
def prodVal (W X h δ e σ : C7) (i : ℕ) : C7 := if i = 0 then W else flatVal X h δ e σ i

theorem pv0 (W X h δ e σ : C7) : prodVal W X h δ e σ 0 = W := by simp [prodVal]

theorem pv_of (W X h δ e σ : C7) {i : ℕ} (hi : i ≠ 0) :
    prodVal W X h δ e σ i = flatVal X h δ e σ i := by simp [prodVal, hi]

theorem pv26 (W X h δ e σ : C7) : prodVal W X h δ e σ 26 = X := by
  rw [pv_of W X h δ e σ (show (26 : ℕ) ≠ 0 by norm_num)]
  exact fv26 _ _ _ _ _

theorem pv27 (W X h δ e σ : C7) : prodVal W X h δ e σ 27 = h := by
  rw [pv_of W X h δ e σ (show (27 : ℕ) ≠ 0 by norm_num)]
  exact fv27 _ _ _ _ _

theorem pv28 (W X h δ e σ : C7) : prodVal W X h δ e σ 28 = δ := by
  rw [pv_of W X h δ e σ (show (28 : ℕ) ≠ 0 by norm_num)]
  exact fv28 _ _ _ _ _

theorem pv29 (W X h δ e σ : C7) : prodVal W X h δ e σ 29 = e := by
  rw [pv_of W X h δ e σ (show (29 : ℕ) ≠ 0 by norm_num)]
  exact fv29 _ _ _ _ _

theorem pv30 (W X h δ e σ : C7) : prodVal W X h δ e σ 30 = σ := by
  rw [pv_of W X h δ e σ (show (30 : ℕ) ≠ 0 by norm_num)]
  exact fv30 _ _ _ _ _

/-- **At a unit point of the product class, `X ≡ 1` and `y ≡ 4`.** All data in `ℂ₇`. -/
theorem prod_point {N M d : ℕ} {n : ℤ} (hN : Nat.Coprime 7 N) (hd7 : Nat.Coprime 7 d)
    (h7M : 7 ∣ M) (hnd : (7 : ℤ) ∣ (d : ℤ) - n) {x y X Y h τ B C t ρ p q : C7}
    (hXx : X * (1 - x) = x) (hYy : Y * (1 - y) = y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h1x : ‖1 - x‖ = 1) (h1y : ‖1 - y‖ = 1)
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hh : ‖h‖ < 1) (hh0 : h ≠ 0) (hτ1 : ‖τ - 1‖ < 1) (hNh : (N : C7) * h = M)
    (hτd : τ * d = n) (hD : ‖hessDet 1 (-h) τ X Y‖ = 1) (hB1 : 1 < ‖B‖) (ht : t = C * B⁻¹)
    (ht1 : ‖t + 1‖ < 1) (hρ4 : ‖ρ - 4‖ < 1) (hp : p = (1 + X)⁻¹) (hq : q = (τ + Y)⁻¹)
    (R1 : ‖p + t ^ 2 * q - 2 * ρ‖ < 1)
    (hPsi : ∀ j, j = 2 ∨ j = 3 ∨ j = 4 → Psi 1 (-h) τ B C X Y j = 0) :
    ‖X - 1‖ < 1 ∧ ‖y - 4‖ < 1 := by
  have h2n : ‖(2 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 2) (by decide)
  have h7lt : ‖(7 : C7)‖ < 1 := by rw [C7.norm_seven]; norm_num
  -- the letters
  have nX : ‖X‖ = 1 := by
    have e := congrArg norm hXx
    rwa [norm_mul, h1x, mul_one, hx] at e
  have nY : ‖Y‖ = 1 := by
    have e := congrArg norm hYy
    rwa [norm_mul, h1y, mul_one, hy] at e
  have n1X : ‖1 + X‖ = 1 := by
    have e : (1 + X) * (1 - x) = 1 := by linear_combination hXx
    have e2 := congrArg norm e
    rwa [norm_mul, h1x, mul_one, norm_one] at e2
  have n1Y : ‖1 + Y‖ = 1 := by
    have e : (1 + Y) * (1 - y) = 1 := by linear_combination hYy
    have e2 := congrArg norm e
    rwa [norm_mul, h1y, mul_one, norm_one] at e2
  have nτY : ‖τ + Y‖ = 1 := by
    have e : (1 + X) * (τ + Y) = hessDet 1 (-h) τ X Y + h ^ 2 := by
      rw [hessDet]
      ring
    have hsq : ‖h ^ 2‖ < ‖hessDet 1 (-h) τ X Y‖ := by
      rw [hD, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hh two_ne_zero
    have e2 := congrArg norm e
    rw [norm_mul, n1X, one_mul, FlatExtra.nadd_of_lt hsq, hD] at e2
    exact e2
  have hX0 : X ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at nX
    exact zero_ne_one nX
  -- the parameters
  have hB0 : B ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hB1
    linarith
  have he : ‖B⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hB1
  have hδ : ‖τ - (1 + h) ^ 2‖ < 1 := by
    have e : τ - (1 + h) ^ 2 = (τ - 1) + -(h * (2 + h)) := by ring
    have h2h : ‖(2 : C7) + h‖ ≤ 1 := FlatExtra.nle_add h2n.le hh.le
    rw [e]
    refine FlatExtra.nlt_add hτ1 ?_
    rw [norm_neg, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h2h) hh
  have hσc : ‖C * B⁻¹ + 1 + h‖ < 1 := by
    have e : C * B⁻¹ + 1 + h = (t + 1) + h := by rw [ht]
    rw [e]
    exact FlatExtra.nlt_add ht1 hh
  -- the residue equation puts the point near the product curve
  have h1X0 : 1 + X ≠ 0 := fun e => by
    rw [e, norm_zero] at n1X
    exact zero_ne_one n1X
  have hτY0 : τ + Y ≠ 0 := fun e => by
    rw [e, norm_zero] at nτY
    exact zero_ne_one nτY
  have e1 : (1 + X) * p = 1 := by rw [hp, mul_inv_cancel₀ h1X0]
  have e2 : (τ + Y) * q = 1 := by rw [hq, mul_inv_cancel₀ hτY0]
  have np : ‖p‖ = 1 := by rw [hp, norm_inv, n1X, inv_one]
  have nq : ‖q‖ = 1 := by rw [hq, norm_inv, nτY, inv_one]
  have hpq : ‖p + q - 1‖ < 1 := by
    have e : p + q - 1 = (p + t ^ 2 * q - 2 * ρ) +
        (-((t + 1) * (t - 1) * q) + (2 * (ρ - 4) + 7)) := by ring
    have ht2 : ‖t - 1‖ ≤ 1 := by
      have e' : t - 1 = (t + 1) + -2 := by ring
      rw [e']
      exact FlatExtra.nle_add ht1.le (by rw [norm_neg]; exact h2n.le)
    rw [e]
    refine FlatExtra.nlt_add R1 (FlatExtra.nlt_add ?_ (FlatExtra.nlt_add ?_ h7lt))
    · rw [norm_neg, norm_mul, norm_mul, nq, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ht2) ht1
    · rw [norm_mul, h2n, one_mul]
      exact hρ4
  have hXY : ‖X * Y - 1‖ < 1 := by
    have e : p + q - 1 = (τ + Y + (1 + X) - (1 + X) * (τ + Y)) * p * q := by
      linear_combination ((τ + Y) * q - q) * e1 + (1 - p) * e2
    have h1 : ‖τ + Y + (1 + X) - (1 + X) * (τ + Y)‖ < 1 := by
      rw [e, norm_mul, norm_mul, np, nq, mul_one, mul_one] at hpq
      exact hpq
    have e' : X * Y - 1 = -(τ + Y + (1 + X) - (1 + X) * (τ + Y)) + -(X * (τ - 1)) := by ring
    rw [e']
    refine FlatExtra.nlt_add (by rw [norm_neg]; exact h1) ?_
    rw [norm_neg, norm_mul, nX, one_mul]
    exact hτ1
  -- `‖1 - x - y‖ = ‖XY - 1‖`
  have hsxy : (X * Y - 1) * ((1 - x) * (1 - y)) = -(1 - x - y) := by
    linear_combination (Y * (1 - y)) * hXx + x * hYy
  have hns : ‖1 - x - y‖ = ‖X * Y - 1‖ := by
    have e := congrArg norm hsxy
    rw [norm_mul, norm_mul, h1x, h1y, mul_one, mul_one, norm_neg] at e
    exact e.symm
  -- the estimate on the product curve
  have hpe := ProdExtra.prod_extra hN hd7 h7M hnd hx hy E1 E2 (by rw [hns]; exact hXY)
  have hK : ‖((2 * n * N * N - ((2 * N * ((N + M) * d) + 2 * M * ((N + M) * d) : ℕ) : ℤ) : ℤ) :
      C7)‖ = ‖τ - (1 + h) ^ 2‖ := by
    have e : ((2 * n * N * N - ((2 * N * ((N + M) * d) + 2 * M * ((N + M) * d) : ℕ) : ℤ) : ℤ) :
        C7) = 2 * (N : C7) * N * d * (τ - (1 + h) ^ 2) := by
      push_cast
      linear_combination (-(2 * (N : C7) * N)) * hτd +
        (2 * (d : C7) * (2 * N + N * h + M)) * hNh
    rw [e, norm_mul, norm_mul, norm_mul, norm_mul, h2n, C7.norm_natCast_eq_one hN,
      C7.norm_natCast_eq_one hd7]
    ring
  -- `W = 1/X`
  obtain ⟨W, hWdef⟩ : ∃ W : C7, W = X⁻¹ := ⟨_, rfl⟩
  have hXW : W * X = 1 := by rw [hWdef, inv_mul_cancel₀ hX0]
  have nW : ‖W‖ = 1 := by rw [hWdef, norm_inv, nX, inv_one]
  have n1W : ‖1 + W‖ = 1 := by
    have e : (1 + W) * X = 1 + X := by linear_combination hXW
    have e2 := congrArg norm e
    rwa [norm_mul, nX, mul_one, n1X] at e2
  have hYW : ‖Y - W‖ = ‖1 - x - y‖ := by
    have e : X * Y - 1 = X * (Y - W) := by linear_combination hXW
    rw [hns, e, norm_mul, nX, one_mul]
  -- the product chart
  obtain ⟨v, hvdef⟩ : ∃ v : ℕ → C7,
      v = prodVal W X h (τ - (1 + h) ^ 2) B⁻¹ (C * B⁻¹ + 1 + h) := ⟨_, rfl⟩
  have v0 : v 0 = W := by rw [hvdef]; exact pv0 _ _ _ _ _ _
  have v26 : v 26 = X := by rw [hvdef]; exact pv26 _ _ _ _ _ _
  have v27 : v 27 = h := by rw [hvdef]; exact pv27 _ _ _ _ _ _
  have v28 : v 28 = τ - (1 + h) ^ 2 := by rw [hvdef]; exact pv28 _ _ _ _ _ _
  have v29 : v 29 = B⁻¹ := by rw [hvdef]; exact pv29 _ _ _ _ _ _
  have v30 : v 30 = C * B⁻¹ + 1 + h := by rw [hvdef]; exact pv30 _ _ _ _ _ _
  have hvle : ∀ i, ‖v i‖ ≤ 1 := by
    intro i
    by_cases hi : i = 0
    · rw [hi, v0]
      exact nW.le
    · rw [hvdef, pv_of _ _ _ _ _ _ hi]
      exact fv_le nX.le hh.le hδ.le he.le hσc.le i
  have hvf : FlatPt v :=
    ⟨hvle, by rw [v27]; exact hh, by rw [v28]; exact hδ, by rw [v29]; exact he,
      by rw [v30]; exact hσc⟩
  have hμ : 0 < flatMu v := by
    have h1 : 0 < ‖v 29‖ * ‖v 27‖ := by
      rw [v29, v27]
      exact mul_pos (norm_pos_iff.mpr (inv_ne_zero hB0)) (norm_pos_iff.mpr hh0)
    unfold flatMu
    exact lt_of_lt_of_le h1 (le_trans (le_max_right _ _) (le_max_left _ _))
  have hε : ‖Y - W‖ < flatMu v := by
    rw [hYW]
    rcases hpe with h1 | h1
    · have e : 1 - x - y = 0 := by linear_combination (-1 : C7) * h1
      rw [e, norm_zero]
      exact hμ
    · rw [hK, ← v28] at h1
      refine lt_of_lt_of_le h1 ?_
      unfold flatMu
      exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hXWv : v 0 * v 26 = 1 := by rw [v0, v26]; exact hXW
  -- the flat chart at `X := W`, `h := -h`
  obtain ⟨v', hv'def⟩ : ∃ v' : ℕ → C7,
      v' = Function.update (Function.update v 27 (-v 27)) 26 (v 0) := ⟨_, rfl⟩
  have v'26 : v' 26 = W := by rw [hv'def, Function.update_self, v0]
  have v'27 : v' 27 = -h := by
    rw [hv'def, Function.update_of_ne (show (27 : ℕ) ≠ 26 by norm_num), Function.update_self,
      v27]
  have v'of : ∀ i, i ≠ 26 → i ≠ 27 → v' i = v i := by
    intro i h26 h27
    rw [hv'def, Function.update_of_ne h26, Function.update_of_ne h27]
  have hμ' : flatMu v' = flatMu v := by
    unfold flatMu
    rw [v'of 28 (by norm_num) (by norm_num), v'of 29 (by norm_num) (by norm_num),
      v'of 30 (by norm_num) (by norm_num), v'27, norm_neg, v27]
  have hv'le : ∀ i, ‖v' i‖ ≤ 1 := by
    intro i
    by_cases h26 : i = 26
    · rw [h26, v'26]
      exact nW.le
    by_cases h27 : i = 27
    · rw [h27, v'27, norm_neg]
      exact hh.le
    · rw [v'of i h26 h27]
      exact hvle i
  have hrow : ∀ j, j = 2 ∨ j = 3 ∨ j = 4 → ‖eval v' (Lflat j)‖ < flatMu v' := by
    intro j hj
    have h1 := prod_row hj hvf v0 v26 v27 v28 v29 v30 hXW nY nτY hD hB0 (hPsi j hj) hε hμ
    rw [eval_Lprod v hXWv j, ← hv'def, norm_mul, norm_neg, norm_pow, v26, nX, one_pow,
      one_mul] at h1
    rw [hμ']
    exact h1
  have hW1 : ‖W - 1‖ < 1 := by
    have h1 := lin_alg (v := v') (by rw [v'26]; exact nW) (by rw [v'26]; exact n1W) hv'le hrow
    rwa [v'26] at h1
  have hX1 : ‖X - 1‖ < 1 := by
    have e : X - 1 = -(X * (W - 1)) := by linear_combination hXW
    rw [e, norm_neg, norm_mul, nX, one_mul]
    exact hW1
  refine ⟨hX1, ?_⟩
  -- `Y ≡ 1`, so `y = Y/(1 + Y) ≡ 1/2 ≡ 4`
  have hY1 : ‖Y - 1‖ < 1 := by
    have e : Y - 1 = (Y - W) + (W - 1) := by ring
    rw [e]
    exact FlatExtra.nlt_add (by rw [hYW, hns]; exact hXY) hW1
  have h1Y0 : 1 + Y ≠ 0 := fun e => by
    rw [e, norm_zero] at n1Y
    exact zero_ne_one n1Y
  have ey : y * (1 + Y) = Y := by linear_combination -hYy
  have hinv := mul_inv_cancel₀ h1Y0
  have e : y - 4 = -((3 * (Y - 1) + 7) * (1 + Y)⁻¹) := by
    linear_combination (1 + Y)⁻¹ * ey + (4 - y) * hinv
  have h3 : ‖(3 : C7)‖ ≤ 1 := by simpa using FlatExtra.norm_nat_le 3
  rw [e, norm_neg, norm_mul, norm_inv, n1Y, inv_one, mul_one]
  refine FlatExtra.nlt_add ?_ h7lt
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h3) hY1

/-! ## A unit place of the product class -/

variable {K : Type*} [Field K] [CharZero K]

/-- **At a unit place of the product class, `X ≡ 1` and `y ≡ 4`.** -/
theorem prod_place {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s) (hM0 : Nat.Coprime 7 M0)
    (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hd7 : Nat.Coprime 7 d)
    (hq τq Bq Cq rq : ℚ) (hτq : τq = n / d) (h τ : ℤ_[7])
    (hh : (h : ℚ_[7]) = (hq : ℚ_[7])) (hτ : (τ : ℚ_[7]) = (τq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * h = M) {x y X : K} (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam1 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hlam3 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 3 = 0)
    (hlam4 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 4 = 0)
    (hk : 1 < max ‖(Bq : ℚ_[7])‖ ‖(Cq : ℚ_[7])‖)
    (hpr : ‖((τq - 1 : ℚ) : ℚ_[7])‖ < 1 ∧ ‖((Cq / Bq + 1 : ℚ) : ℚ_[7])‖ < 1 ∧
      ‖((rq / Bq ^ 2 - 4 : ℚ) : ℚ_[7])‖ < 1)
    (σ : K →ₐ[ℚ] PadicAlgCl 7) (hUx : ‖emb σ x‖ = 1) (hUy : ‖emb σ y‖ = 1)
    (hU1x : ‖emb σ (1 - x)‖ = 1) (hU1y : ‖emb σ (1 - y)‖ = 1)
    (hUD : ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1) :
    ‖emb σ X - 1‖ < 1 ∧ ‖emb σ y - 4‖ < 1 := by
  have nR : ∀ q : ℚ, ‖(q : C7)‖ = ‖(q : ℚ_[7])‖ := fun q => by rw [← map_ratCast ιQ, norm_ιQ]
  -- the residue equation of `UCapFacts`
  obtain ⟨t, ht⟩ : ∃ t : C7, t = ((Cq / Bq : ℚ) : C7) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : C7, ρ = ((rq / Bq ^ 2 : ℚ) : C7) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : C7, p = (1 + emb σ X)⁻¹ := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q : C7, q = ((τq : C7) + emb σ (y / (1 - y)))⁻¹ := ⟨_, rfl⟩
  obtain ⟨-, -, -, -, -, -, -, R1, -, -⟩ := UCap.ufacts hs hM0 hN hM hq τq Bq Cq rq h τ hh hτ
    hNM hx1 hy1 hX hdet hlam1 hlam2 hlam3 hk σ hUx hUy hU1x hU1y hUD hp hqd ht hρ
  -- the letters
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : X * (1 - x) = x := by
    rw [hX]
    exact div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have hXxc : emb σ X * (1 - emb σ x) = emb σ x := by
    have e := congrArg (emb σ) hXx
    rwa [map_mul, map_sub, map_one] at e
  have hYyc : emb σ (y / (1 - y)) * (1 - emb σ y) = emb σ y := by
    have e := congrArg (emb σ) hYy
    rwa [map_mul, map_sub, map_one] at e
  have h1xc : ‖1 - emb σ x‖ = 1 := by
    have e := hU1x
    rwa [map_sub, map_one] at e
  have h1yc : ‖1 - emb σ y‖ = 1 := by
    have e := hU1y
    rwa [map_sub, map_one] at e
  have E1c : (1 - emb σ x) ^ (2 * N) * emb σ y ^ (2 * M) = emb σ x ^ (2 * N) := by
    have e := congrArg (emb σ) E1
    simpa only [map_mul, map_pow, map_sub, map_one] using e
  have E2c : (1 - emb σ y) ^ (2 * N * d) * emb σ x ^ (2 * M * d) = emb σ y ^ (2 * n * N) := by
    have e := congrArg (emb σ) E2
    simpa only [map_mul, map_pow, map_sub, map_one, map_zpow₀] using e
  -- the parameters
  have hιh : ιC h = (hq : C7) := by
    show ιQ (h : ℚ_[7]) = _
    rw [hh, map_ratCast]
  have hh' : ‖(hq : C7)‖ < 1 := TPlace.norm_hq_lt hs hM0 hN hM hh hNM
  have hNh : (N : C7) * (hq : C7) = (M : C7) := by
    have e := congrArg ιC hNM
    rwa [map_mul, map_natCast, map_natCast, hιh] at e
  have hM00 : M0 ≠ 0 := by
    rintro rfl
    exact absurd hM0 (by decide)
  have hM0' : M ≠ 0 := by
    rw [hM]
    exact Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) hM00
  have hh0 : (hq : C7) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hNh
    exact hM0' (by exact_mod_cast hNh.symm)
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact absurd hd7 (by decide)
  have hdC : (d : C7) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have hτd : (τq : C7) * d = n := by
    rw [hτq, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    exact div_mul_cancel₀ _ hdC
  have hτ1 : ‖(τq : C7) - 1‖ < 1 := by
    have e := hpr.1
    rw [← nR, Rat.cast_sub, Rat.cast_one] at e
    exact e
  have h7M : 7 ∣ M := by
    rw [hM]
    exact Dvd.dvd.mul_right (dvd_pow_self 7 (by omega)) M0
  have hnd : (7 : ℤ) ∣ (d : ℤ) - n := by
    have hdQ : (d : ℚ_[7]) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    have hn' : ‖((n - (d : ℤ) : ℤ) : ℚ_[7])‖ < 1 := by
      have e : ((n - (d : ℤ) : ℤ) : ℚ_[7]) = ((τq - 1 : ℚ) : ℚ_[7]) * (d : ℚ_[7]) := by
        rw [hτq]
        push_cast
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hdQ]
      rw [e, norm_mul, Padic.norm_natCast_eq_one_iff.mpr hd7, mul_one]
      exact hpr.1
    have h7 : (7 : ℤ) ∣ n - (d : ℤ) := by
      exact_mod_cast Padic.norm_intCast_lt_one_iff.mp hn'
    have h7' := dvd_neg.mpr h7
    rwa [neg_sub] at h7'
  -- the shifts
  have htc : t = (Cq : C7) * (Bq : C7)⁻¹ := by rw [ht, Rat.cast_div, div_eq_mul_inv]
  have ht1 : ‖t + 1‖ < 1 := by
    have e := hpr.2.1
    rw [← nR, Rat.cast_add, Rat.cast_one, ← ht] at e
    exact e
  have hρ4 : ‖ρ - 4‖ < 1 := by
    have e := hpr.2.2
    rw [← nR, Rat.cast_sub, Rat.cast_ofNat, ← hρ] at e
    exact e
  have hB0 : (Bq : C7) ≠ 0 := by
    intro h0
    rw [htc, h0, inv_zero, mul_zero, zero_add, norm_one] at ht1
    exact lt_irrefl _ ht1
  have nt : ‖t‖ = 1 := by
    have e : t = -1 + (t + 1) := by ring
    have hlt : ‖t + 1‖ < ‖(-1 : C7)‖ := by rw [norm_neg, norm_one]; exact ht1
    rw [e, FlatExtra.nadd_of_lt hlt, norm_neg, norm_one]
  have hBC : ‖(Cq : C7)‖ = ‖(Bq : C7)‖ := by
    have e : (Cq : C7) = t * (Bq : C7) := by rw [htc, mul_assoc, inv_mul_cancel₀ hB0, mul_one]
    rw [e, norm_mul, nt, one_mul]
  have hB1 : 1 < ‖(Bq : C7)‖ := by
    have hBC' : ‖(Cq : ℚ_[7])‖ = ‖(Bq : ℚ_[7])‖ := by
      rw [← nR, ← nR]
      exact hBC
    rw [hBC', max_self] at hk
    rw [nR]
    exact hk
  -- `D` and the equations `Ψⱼ = 0`
  have hDσ : emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y))) =
      hessDet 1 (-(hq : C7)) (τq : C7) (emb σ X) (emb σ (y / (1 - y))) := by
    rw [map_hessDet (emb σ), map_one (emb σ), map_neg (emb σ), map_ratCast (emb σ),
      map_ratCast (emb σ)]
  have hDc : ‖hessDet 1 (-(hq : C7)) (τq : C7) (emb σ X) (emb σ (y / (1 - y)))‖ = 1 := by
    rw [← hDσ]
    exact hUD
  have hPsi : ∀ j, j = 2 ∨ j = 3 ∨ j = 4 →
      Psi 1 (-(hq : C7)) (τq : C7) (Bq : C7) (Cq : C7) (emb σ X) (emb σ (y / (1 - y))) j =
        0 := by
    intro j hj
    have hl : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) j = 0 := by
      rcases hj with rfl | rfl | rfl
      · exact hlam2
      · exact hlam3
      · exact hlam4
    have l := congrArg (emb σ) hl
    rw [map_lam (emb σ), map_one (emb σ), map_neg (emb σ), map_ratCast (emb σ),
      map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ), map_zero] at l
    rw [Psi, l, mul_zero]
  exact prod_point hN hd7 h7M hnd hXxc hYyc hUx hUy h1xc h1yc E1c E2c hh' hh0 hτ1 hNh hτd hDc
    hB1 htc ht1 hρ4 hp hqd R1 hPsi

/-! ## The count and the theorem -/

variable [FiniteDimensional ℚ K]

/-- **At most one unit place in the product class.** -/
theorem u_card_le_one_prod {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s) (hM0 : Nat.Coprime 7 M0)
    (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hd : 0 < d) (hd7 : Nat.Coprime 7 d)
    (hq τq Bq Cq rq : ℚ) (hτq : τq = n / d) (h τ : ℤ_[7])
    (hh : (h : ℚ_[7]) = (hq : ℚ_[7])) (hτ : (τ : ℚ_[7]) = (τq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * h = M) {x y X : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam1 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hlam3 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 3 = 0)
    (hlam4 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 4 = 0)
    (hk : 1 < max ‖(Bq : ℚ_[7])‖ ‖(Cq : ℚ_[7])‖)
    (hpr : ‖((τq - 1 : ℚ) : ℚ_[7])‖ < 1 ∧ ‖((Cq / Bq + 1 : ℚ) : ℚ_[7])‖ < 1 ∧
      ‖((rq / Bq ^ 2 - 4 : ℚ) : ℚ_[7])‖ < 1) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖emb σ x‖ = 1 ∧
      ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
      ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1).card ≤ 1 := by
  refine UCount.u_embeddings_le_one hs hM0 hN hM hd hd7 hq τq hτq h hh hNM hgen hy0 hx1 hy1 hX
    E1 E2 ?_
  rintro σ σ' ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩
  obtain ⟨hX1, hy2⟩ := prod_place hs hM0 hN hM hd7 hq τq Bq Cq rq hτq h τ hh hτ hNM hx1 hy1 hX
    E1 E2 hdet hlam1 hlam2 hlam3 hlam4 hk hpr σ a1 a3 a2 a4 a5
  obtain ⟨hX1', hy2'⟩ := prod_place hs hM0 hN hM hd7 hq τq Bq Cq rq hτq h τ hh hτ hNM hx1 hy1 hX
    E1 E2 hdet hlam1 hlam2 hlam3 hlam4 hk hpr σ' b1 b3 b2 b4 b5
  refine ⟨?_, ?_⟩
  · have e : emb σ X - emb σ' X = (emb σ X - 1) + -(emb σ' X - 1) := by ring
    rw [e]
    exact FlatExtra.nlt_add hX1 (by rw [norm_neg]; exact hX1')
  · have e : emb σ y - emb σ' y = (emb σ y - 4) + -(emb σ' y - 4) := by ring
    rw [e]
    exact FlatExtra.nlt_add hy2 (by rw [norm_neg]; exact hy2')

/-- **At most one unit place**, for a shift pole. -/
theorem u_card_le_one_all {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s) (hM0 : Nat.Coprime 7 M0)
    (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hd : 0 < d) (hd7 : Nat.Coprime 7 d)
    (hq τq Bq Cq rq : ℚ) (hτq : τq = n / d) (h τ : ℤ_[7])
    (hh : (h : ℚ_[7]) = (hq : ℚ_[7])) (hτ : (τ : ℚ_[7]) = (τq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * h = M) {x y X : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam1 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hlam3 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 3 = 0)
    (hlam4 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 4 = 0)
    (hk : 1 < max ‖(Bq : ℚ_[7])‖ ‖(Cq : ℚ_[7])‖) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖emb σ x‖ = 1 ∧
      ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
      ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1).card ≤ 1 := by
  by_cases hpr : ‖((τq - 1 : ℚ) : ℚ_[7])‖ < 1 ∧ ‖((Cq / Bq + 1 : ℚ) : ℚ_[7])‖ < 1 ∧
      ‖((rq / Bq ^ 2 - 4 : ℚ) : ℚ_[7])‖ < 1
  · exact u_card_le_one_prod hs hM0 hN hM hd hd7 hq τq Bq Cq rq hτq h τ hh hτ hNM hgen hy0 hx1
      hy1 hX E1 E2 hdet hlam1 hlam2 hlam3 hlam4 hk hpr
  · exact UFlat.u_card_le_one' hs hM0 hN hM hd hd7 hq τq Bq Cq rq hτq h τ hh hτ hNM hgen hy0
      hx1 hy1 hX E1 E2 hdet hlam1 hlam2 hlam3 hlam4 hk hpr

/-- **Theorem 2.2 (i) for `v₇(h) > 0` with a shift pole: `[K : ℚ] ≤ 2`.** -/
theorem finrank_le_two_pole_all {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s)
    (hM0 : Nat.Coprime 7 M0) (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hd : 0 < d)
    (hd7 : Nat.Coprime 7 d) (hτ1 : n ≠ d) (hτh : n * N ^ 2 ≠ M ^ 2 * d)
    (hq τq Bq Cq rq : ℚ) (hτq : τq = n / d)
    (h τ : ℤ_[7]) (hh : (h : ℚ_[7]) = (hq : ℚ_[7])) (hτ : (τ : ℚ_[7]) = (τq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * h = M) {x y X : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam1 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hlam3 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 3 = 0)
    (hlam4 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 4 = 0)
    (hk : 1 < max ‖(Bq : ℚ_[7])‖ ‖(Cq : ℚ_[7])‖) :
    Module.finrank ℚ K ≤ 2 :=
  HPos.finrank_le_two_of_ucap hs hM0 hN hM hd hd7 hτ1 hτh hq τq Bq Cq rq hτq h τ hh hτ hNM hgen
    hx0 hy0 hx1 hy1 hX E1 E2 hdet hlam1 hlam2 hlam3
    ((u_card_le_one_all hs hM0 hN hM hd hd7 hq τq Bq Cq rq hτq h τ hh hτ hNM hgen hy0 hx1 hy1 hX
      E1 E2 hdet hlam1 hlam2 hlam3 hlam4 hk).trans (by norm_num))

end NahmDR.UProd
