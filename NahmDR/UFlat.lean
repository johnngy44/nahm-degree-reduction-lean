import NahmDR.UnivData
import NahmDR.FlatExtra
import NahmDR.UCap

/-!
# The flat curve class `(τ, C/B, r/B²) ≡ (0, 1, 0) mod 7`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition
`canx:up:prop:unitpart`, the curve class of the flat family `X + Y + 1 = 0`.

At a unit place of the class the residue equation `p + t²q ≡ 2ρ` puts the point near the flat
curve: `ε = X + Y + 1` is small. In the coordinates `δ = τ + 2h`, `e = 1/B`,
`σ = C/B - 1 - e/2` the equations `λ₂ = λ₃ = λ₄ = 0` become `‖Lⱼ(δ, eh, σ)‖ < μ`, with
`μ = max(‖δ‖, ‖eh‖, ‖σ‖)` (`flat_row`):

* `e^{j+1}Ψⱼ` at the point is the universal `Ψⱼ` at the true values (`UnivCalc`), which is
  within `‖ε‖` of its value on the flat locus (`Univ.norm_eval_sub_le`);
* on the flat locus it is `Lⱼ` plus `flatOK` terms (`UnivData.flatChk`), each smaller than `μ`;
* `ε = 0` or `‖ε‖ < ‖δ‖` (`FlatExtra.flat_extra`).

The reduced matrix of `L₂, L₃, L₄` has determinant `X²(X - 1)(X + 1)/576` and a `7`-integral
adjugate (`redChk`), so `X ≡ 1` (`lin_alg`) and `y ≡ 2` at every unit place (`flat_point`,
`flat_place`), and there is at most one unit place (`u_card_le_one_flat`). With the non-curve
classes of `UCap`: `[K : ℚ] ≤ 2` outside the product class (`finrank_le_two_pole'`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ

namespace NahmDR.UFlat

/-! ## The reduced linear system -/

/-- The rows of the linear part, divided by `X(1 + X)^{5j-1}`. -/
def Lred : ℕ → QPoly
  | 2 => add (add (smul (1 / 2) vd) (mul (mul ve vh) (smul (-1 / 2) vXm)))
      (mul vs (smul (1 / 2) vX1))
  | 3 => add (add (mul vd (smul (1 / 24) (sub (smul 7 vX) (const nvU 4))))
      (mul (mul ve vh) (smul (-1 / 6) q41))) (mul vs (smul (1 / 6) (mul vXm vX1)))
  | 4 => add (add (mul vd (smul (1 / 24)
        (add (sub (smul 3 (pow nvU vX 2)) (smul 6 vX)) (const nvU 1))))
      (mul (mul ve vh) (smul (-1 / 24) (mul vXm
        (add (sub (pow nvU vX 2) (smul 10 vX)) (const nvU 1))))))
      (mul vs (smul (1 / 24) (mul vX1 q41)))
  | _ => []

/-- `X(1 + X)^{5j-1}`. -/
def facQ (j : ℕ) : QPoly := mul vX (pow nvU vX1 (5 * j - 1))

/-- The adjugate of the reduced matrix (rows: `δ, eh, σ`; columns: `j = 2, 3, 4`). -/
def adjQ : ℕ → ℕ → QPoly
  | 0, 0 => smul (-1 / 36) (mul vX (mul vX1 (add (sub (pow nvU vX 2) vX) (const nvU 1))))
  | 0, 1 => smul (1 / 8) (mul vX (mul vXm vX1))
  | 0, 2 => smul (-1 / 6) (mul vX vX1)
  | 1, 0 => smul (1 / 576) (mul vX (mul vX1
      (add (sub (smul 5 (pow nvU vX 2)) (smul 4 vX)) (const nvU 5))))
  | 1, 1 => smul (-1 / 24) (mul vX (mul vXm vX1))
  | 1, 2 => smul (1 / 16) (mul vX vX1)
  | 2, 0 => smul (1 / 576) (mul vX (add (sub (add (smul 5 (pow nvU vX 3))
      (smul 9 (pow nvU vX 2))) (smul 9 vX)) (const nvU 11)))
  | 2, 1 => smul (-1 / 24) (mul vX (mul vXm (add vX (const nvU 2))))
  | 2, 2 => smul (1 / 48) (mul vX (add (smul 3 vX) (const nvU 5)))
  | _, _ => []

/-- The determinant `X²(X - 1)(X + 1)/576`. -/
def detQ : QPoly := smul (1 / 576) (mul (pow nvU vX 2) (mul vXm vX1))

/-- The unknowns `δ, eh, σ`. -/
def varQ : ℕ → QPoly
  | 0 => vd
  | 1 => mul ve vh
  | 2 => vs
  | _ => []

/-- Row `i` of `adj · L`. -/
def adjRow (i : ℕ) : QPoly :=
  add (add (mul (adjQ i 0) (Lred 2)) (mul (adjQ i 1) (Lred 3))) (mul (adjQ i 2) (Lred 4))

/-- `Lⱼ = X(1 + X)^{5j-1} L̃ⱼ`, `adj · L̃ = det · (δ, eh, σ)`, and the adjugate is integral. -/
def redChk : Bool :=
  ([2, 3, 4].all fun j => decide (sub (Lflat j) (mul (facQ j) (Lred j)) = [])) &&
    ([0, 1, 2].all fun i => decide (sub (mul detQ (varQ i)) (adjRow i) = [])) &&
    ([0, 1, 2].all fun i => [0, 1, 2].all fun k =>
      (adjQ i k).all fun t => decide (¬ 7 ∣ t.2.den))

theorem redChk_ok : redChk = true := by
  native_decide

/-! ## Bounds -/

theorem norm_eval_le_one' {v : ℕ → C7} (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∀ p : QPoly, (∀ t ∈ p, ¬ 7 ∣ t.2.den) → ‖eval v p‖ ≤ 1
  | [], _ => by simp
  | (m, c) :: p, hp => by
    rw [eval_cons]
    refine FlatExtra.nle_add ?_
      (norm_eval_le_one' hv p fun t ht => hp t (List.mem_cons_of_mem _ ht))
    rw [norm_mul]
    exact mul_le_one₀ (UTop.norm_coeff_le (hp (m, c) (by simp))) (norm_nonneg _)
      (norm_evalMonAux_le_one hv m 0)

theorem hornerVal_le {x : C7} (hx : ‖x‖ ≤ 1) : ∀ l : List ℤ, ‖hornerVal x l‖ ≤ 1
  | [] => by simp [hornerVal]
  | c :: cs => by
    rw [hornerVal]
    refine FlatExtra.nle_add (FlatExtra.norm_int_le c) ?_
    rw [norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) (hornerVal_le hx cs)

theorem hornerVal_sub_le {x x' : C7} (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) :
    ∀ l : List ℤ, ‖hornerVal x l - hornerVal x' l‖ ≤ ‖x - x'‖
  | [] => by simp [hornerVal]
  | c :: cs => by
    rw [hornerVal, hornerVal]
    have e : (c : C7) + x * hornerVal x cs - ((c : C7) + x' * hornerVal x' cs) =
        x * (hornerVal x cs - hornerVal x' cs) + (x - x') * hornerVal x' cs := by ring
    rw [e]
    refine FlatExtra.nle_add ?_ ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans (hornerVal_sub_le hx hx' cs)
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hornerVal_le hx' cs)

theorem evalP_le {x : C7} (hx : ‖x‖ ≤ 1) (k : ℕ) : ‖evalP k x‖ ≤ 1 := by
  rw [evalP_eq_hornerVal]
  exact hornerVal_le hx _

theorem evalP_sub_le {x x' : C7} (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) (k : ℕ) :
    ‖evalP k x - evalP k x'‖ ≤ ‖x - x'‖ := by
  rw [evalP_eq_hornerVal, evalP_eq_hornerVal]
  exact hornerVal_sub_le hx hx' _

theorem eval_evalPQ' (v : ℕ → C7) (k : ℕ) (u : QPoly) :
    eval v (evalPQ nvU k u) = evalP k (eval v u) := by
  rw [evalPQ, eval_hornerQ, evalP_eq_hornerVal]

theorem eval_eq_of_sub {v : ℕ → C7} {p q : QPoly} (h : sub p q = []) : eval v p = eval v q := by
  have e := congrArg (eval v) h
  rw [eval_sub, eval_nil] at e
  exact sub_eq_zero.mp e

/-! ## Substitutions -/

theorem applyAll_mem (v : ℕ → C7) : ∀ L : List (ℕ × QPoly), (L.map Prod.fst).Nodup →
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
      exact applyAll_mem v L hnd.2 i s h'

theorem norm_applyAll_le {v : ℕ → C7} (hv : ∀ i, ‖v i‖ ≤ 1) : ∀ L : List (ℕ × QPoly),
    (∀ is ∈ L, ∀ t ∈ is.2, ¬ 7 ∣ t.2.den) → ∀ i, ‖applyAll v L i‖ ≤ 1
  | [], _, i => hv i
  | (j, s) :: L, hL, i => by
    rw [applyAll]
    by_cases hij : i = j
    · rw [hij, Function.update_self]
      exact norm_eval_le_one' hv s (hL (j, s) (by simp))
    · rw [Function.update_of_ne hij]
      exact norm_applyAll_le hv L (fun is his => hL is (List.mem_cons_of_mem _ his)) i

theorem mem6 : ((6 : ℕ), const nvU 1) ∈ flatSubs := by
  unfold flatSubs
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  simp

theorem mem7 : ((7 : ℕ), sCf) ∈ flatSubs := by
  unfold flatSubs
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  simp

theorem memP {k : ℕ} (hk : k ≤ 8) : (8 + k, evalPQ nvU k vX) ∈ flatSubs := by
  unfold flatSubs
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

theorem memQ {k : ℕ} (hk : k ≤ 8) : (17 + k, evalPQ nvU k vY0) ∈ flatSubs := by
  unfold flatSubs
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

theorem mem4 : ((4 : ℕ), vh) ∈ flatSubs := by
  unfold flatSubs
  apply List.mem_append_right
  simp

theorem mem5 : ((5 : ℕ), vX1) ∈ flatSubs := by
  unfold flatSubs
  apply List.mem_append_right
  simp

theorem mem3 : ((3 : ℕ), s11f) ∈ flatSubs := by
  unfold flatSubs
  apply List.mem_append_right
  simp

theorem mem2 : ((2 : ℕ), sDf) ∈ flatSubs := by
  unfold flatSubs
  apply List.mem_append_right
  simp

/-! ## The checks, unpacked -/

theorem subs_facts (h : subsChk = true) :
    (∀ is ∈ flatSubs, is.1 < 26 ∧ ∀ t ∈ is.2, ∀ k < 26, t.1.getD k 0 = 0) ∧
    (∀ is ∈ flatSubs, ∀ t ∈ is.2, ¬ 7 ∣ t.2.den) ∧ (flatSubs.map Prod.fst).Nodup := by
  unfold subsChk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hE : ∀ is ∈ flatSubs, is.1 < 26 ∧
      ∀ t ∈ is.2, (t.1.take 26).all (· == 0) = true ∧ ¬ 7 ∣ t.2.den := by
    intro is his
    have h3 : (decide (is.1 < 26) && is.2.all fun t =>
        (t.1.take 26).all (· == 0) && decide (¬ 7 ∣ t.2.den)) = true :=
      List.all_eq_true.mp h1 is his
    rw [Bool.and_eq_true, List.all_eq_true] at h3
    refine ⟨of_decide_eq_true h3.1, fun t ht => ?_⟩
    have h4 : ((t.1.take 26).all (· == 0) && decide (¬ 7 ∣ t.2.den)) = true := h3.2 t ht
    rw [Bool.and_eq_true] at h4
    exact ⟨h4.1, of_decide_eq_true h4.2⟩
  refine ⟨fun is his => ⟨(hE is his).1, fun t ht k hk => ?_⟩,
    fun is his t ht => ((hE is his).2 t ht).2, of_decide_eq_true h2⟩
  exact getD_zero_of_take t.1 26 ((hE is his).2 t ht).1 k hk

theorem int_facts (h : intChk PsiUs = true) {j : ℕ} (hj : j ∈ [2, 3, 4]) :
    ∀ t ∈ get PsiUs j, ¬ 7 ∣ t.2.den ∧ t.1.getD 6 0 + t.1.getD 7 0 ≤ j + 1 := by
  intro t ht
  have h1 : (decide (¬ 7 ∣ t.2.den) && decide (t.1.getD 6 0 + t.1.getD 7 0 ≤ j + 1)) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp h j hj) t ht
  rw [Bool.and_eq_true] at h1
  exact ⟨of_decide_eq_true h1.1, of_decide_eq_true h1.2⟩

theorem flat_facts (h : flatChk PsiUs = true) {j : ℕ} (hj : j ∈ [2, 3, 4]) :
    (sub (flatPoly PsiUs j) (Lflat j)).all flatOK = true :=
  List.all_eq_true.mp h j hj

/-! ## One row -/

/-- The point of the flat chart. -/
def flatVal (X h δ e σ : C7) (i : ℕ) : C7 :=
  if i = 26 then X else if i = 27 then h else if i = 28 then δ else if i = 29 then e else
    if i = 30 then σ else 0

theorem fv26 (X h δ e σ : C7) : flatVal X h δ e σ 26 = X := by simp [flatVal]

theorem fv27 (X h δ e σ : C7) : flatVal X h δ e σ 27 = h := by simp [flatVal]

theorem fv28 (X h δ e σ : C7) : flatVal X h δ e σ 28 = δ := by simp [flatVal]

theorem fv29 (X h δ e σ : C7) : flatVal X h δ e σ 29 = e := by simp [flatVal]

theorem fv30 (X h δ e σ : C7) : flatVal X h δ e σ 30 = σ := by simp [flatVal]

theorem fv_le {X h δ e σ : C7} (hX : ‖X‖ ≤ 1) (hh : ‖h‖ ≤ 1) (hδ : ‖δ‖ ≤ 1) (he : ‖e‖ ≤ 1)
    (hσ : ‖σ‖ ≤ 1) (i : ℕ) : ‖flatVal X h δ e σ i‖ ≤ 1 := by
  unfold flatVal
  split_ifs
  · exact hX
  · exact hh
  · exact hδ
  · exact he
  · exact hσ
  · simp

/-- **One equation `λⱼ = 0` on the flat chart**: `‖Lⱼ(δ, eh, σ)‖ < μ`. -/
theorem flat_row {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4) {X Y h τ B C : C7} {v : ℕ → C7}
    (hv : FlatPt v) (v26 : v 26 = X) (v27 : v 27 = h) (v28 : v 28 = τ + 2 * h)
    (v29 : v 29 = B⁻¹) (v30 : v 30 = C * B⁻¹ - 1 - B⁻¹ / 2) (hY : ‖Y‖ = 1)
    (hτY : ‖τ + Y‖ = 1) (hD : ‖hessDet 1 (-h) τ X Y‖ = 1) (hB0 : B ≠ 0)
    (hPsi : Psi 1 (-h) τ B C X Y j = 0) (hε : ‖X + Y + 1‖ < flatMu v) (hμ : 0 < flatMu v) :
    ‖eval v (Lflat j)‖ < flatMu v := by
  obtain ⟨hdeg, hint, hsubs, hflat⟩ := checks_split
  obtain ⟨hs1, hs2, hnd⟩ := subs_facts hsubs
  have hj' : j ∈ [2, 3, 4] := by rcases hj with rfl | rfl | rfl <;> simp
  have hj1 : 1 ≤ j := by rcases hj with rfl | rfl | rfl <;> norm_num
  have hj4 : j ≤ 4 := by rcases hj with rfl | rfl | rfl <;> norm_num
  have hXle : ‖X‖ ≤ 1 := by rw [← v26]; exact hv.le 26
  have h1Xle : ‖1 + X‖ ≤ 1 := FlatExtra.nle_add (by simp) hXle
  have hY0 : ‖(-1 - X : C7)‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact FlatExtra.nle_add (by simp) (by rw [norm_neg]; exact hXle)
  -- the point of the flat locus
  obtain ⟨w0, hw0def⟩ : ∃ w : ℕ → C7, w = applyAll v flatSubs := ⟨_, rfl⟩
  have hw0 : ∀ i s, (i, s) ∈ flatSubs → w0 i = eval v s := by
    rw [hw0def]
    exact applyAll_mem v flatSubs hnd
  have hw0le : ∀ i, ‖w0 i‖ ≤ 1 := by
    rw [hw0def]
    exact norm_applyAll_le hv.le flatSubs hs2
  have eX : eval v vX = X := by rw [vX, eval_var, v26]
  have w0_6 : w0 6 = 1 := by rw [hw0 6 _ mem6, eval_const, algebraMap_F, Rat.cast_one]
  have w0_7 : w0 7 = C * B⁻¹ := by
    rw [hw0 7 _ mem7]
    simp only [sCf, ve, vs, eval_add, eval_smul, eval_const, eval_var, algebraMap_F, v29, v30]
    push_cast
    ring
  have w0_P : ∀ k ≤ 8, w0 (8 + k) = evalP k X := by
    intro k hk
    rw [hw0 _ _ (memP hk), eval_evalPQ', eX]
  have w0_Q : ∀ k ≤ 8, w0 (17 + k) = evalP k (-1 - X) := by
    intro k hk
    rw [hw0 _ _ (memQ hk), eval_evalPQ']
    congr 1
    simp only [vY0, eval_sub, eval_const, algebraMap_F, eX, Rat.cast_neg, Rat.cast_one]
  have w0_4 : w0 4 = h := by rw [hw0 4 _ mem4, vh, eval_var, v27]
  have w0_5 : w0 5 = 1 + X := by
    rw [hw0 5 _ mem5]
    simp only [vX1, eval_add, eval_const, algebraMap_F, eX, Rat.cast_one]
  have w0_3 : w0 3 = τ - 1 - X := by
    rw [hw0 3 _ mem3]
    simp only [s11f, vY0, vd, vh, eval_add, eval_sub, eval_smul, eval_const, eval_var,
      algebraMap_F, v28, v27, eX]
    push_cast
    ring
  have w0_2 : w0 2 = (1 + X) * (τ - 1 - X) - h * h := by
    rw [hw0 2 _ mem2]
    simp only [sDf, s11f, vX1, vY0, vd, vh, eval_add, eval_sub, eval_mul, eval_smul, eval_const,
      eval_var, algebraMap_F, v28, v27, eX]
    push_cast
    ring
  have w0_29 : w0 29 = B⁻¹ := by
    rw [hw0def, applyAll_of_ge v flatSubs (fun is his => (hs1 is his).1) 29 (by norm_num), v29]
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
  -- the true point is close to the flat locus
  have hwale : ∀ i, ‖wa i‖ ≤ 1 := by
    intro i
    rw [hwa]
    split_ifs
    · exact hD.le
    · exact hτY.le
    · exact evalP_le hY.le _
    · exact hw0le i
  have hdiff : ∀ i, ‖wa i - w0 i‖ ≤ ‖X + Y + 1‖ := by
    intro i
    by_cases h2 : i = 2
    · rw [h2, wa2, w0_2]
      have e : hessDet 1 (-h) τ X Y - ((1 + X) * (τ - 1 - X) - h * h) =
          (1 + X) * (X + Y + 1) := by
        rw [hessDet]
        ring
      rw [e, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) h1Xle
    by_cases h3 : i = 3
    · rw [h3, wa3, w0_3]
      apply le_of_eq
      congr 1
      ring
    by_cases h17 : 17 ≤ i ∧ i ≤ 25
    · have hwi : wa i = evalP (i - 17) Y := by
        rw [hwa, if_neg h2, if_neg h3, if_pos h17]
      have hq := w0_Q (i - 17) (by omega)
      rw [show 17 + (i - 17) = i by omega] at hq
      rw [hwi, hq]
      refine (evalP_sub_le hY.le hY0 _).trans (le_of_eq ?_)
      congr 1
      ring
    · rw [wa_of i h2 h3 h17, sub_self, norm_zero]
      exact norm_nonneg _
  have hlip : ‖eval wa (eHomog j (get PsiUs j)) - eval w0 (eHomog j (get PsiUs j))‖ ≤
      ‖X + Y + 1‖ := by
    rw [eHomog, eval_normalize, eval_normalize]
    refine norm_eval_sub_le hwale hw0le (norm_nonneg _) hdiff _ fun t ht => ?_
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    exact (hPint t0 ht0).1
  -- substitution and classification
  have hsubst : eval v (flatPoly PsiUs j) = eval w0 (eHomog j (get PsiUs j)) := by
    rw [flatPoly, eval_substAll v flatSubs _ hs1, ← hw0def]
  have hcl : ‖eval v (flatPoly PsiUs j) - eval v (Lflat j)‖ < flatMu v := by
    rw [← eval_sub]
    exact norm_flat_lt hv hμ _ (flat_facts hflat hj')
  have key : eval v (Lflat j) = -(eval v (flatPoly PsiUs j) - eval v (Lflat j)) +
      -(eval wa (eHomog j (get PsiUs j)) - eval w0 (eHomog j (get PsiUs j))) := by
    rw [hsubst, hact]
    ring
  rw [key]
  exact FlatExtra.nlt_add (by rw [norm_neg]; exact hcl) (by rw [norm_neg]; exact hlip.trans_lt hε)

/-! ## The linear algebra -/

/-- **`L₂, L₃, L₄` small force `X ≡ 1`.** -/
theorem lin_alg {v : ℕ → C7} (hX : ‖v 26‖ = 1) (h1X : ‖1 + v 26‖ = 1) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hL : ∀ j, j = 2 ∨ j = 3 ∨ j = 4 → ‖eval v (Lflat j)‖ < flatMu v) :
    ‖v 26 - 1‖ < 1 := by
  have hred := redChk_ok
  unfold redChk at hred
  rw [Bool.and_eq_true, Bool.and_eq_true] at hred
  obtain ⟨⟨hfac, hadj⟩, hint⟩ := hred
  have eX : eval v vX = v 26 := by rw [vX, eval_var]
  have eX1 : eval v vX1 = 1 + v 26 := by
    rw [vX1, eval_add, eval_const, algebraMap_F, Rat.cast_one, eX]
  -- the reduced rows
  have hrow : ∀ j, j = 2 ∨ j = 3 ∨ j = 4 → ‖eval v (Lred j)‖ < flatMu v := by
    intro j hj
    have hj' : j ∈ [2, 3, 4] := by rcases hj with rfl | rfl | rfl <;> simp
    have h0 : sub (Lflat j) (mul (facQ j) (Lred j)) = [] :=
      of_decide_eq_true (List.all_eq_true.mp hfac j hj')
    have hf := eval_eq_of_sub (v := v) h0
    rw [eval_mul] at hf
    have hfn : ‖eval v (facQ j)‖ = 1 := by
      rw [facQ, eval_mul, eval_pow, eX, eX1, norm_mul, norm_pow, hX, h1X, one_pow, one_mul]
    have h1 := hL j hj
    rwa [hf, norm_mul, hfn, one_mul] at h1
  -- the adjugate rows
  have hvar : ∀ i, i = 0 ∨ i = 1 ∨ i = 2 →
      ‖eval v detQ * eval v (varQ i)‖ < flatMu v := by
    intro i hi
    have hi' : i ∈ [0, 1, 2] := by rcases hi with rfl | rfl | rfl <;> simp
    have h0 : sub (mul detQ (varQ i)) (adjRow i) = [] :=
      of_decide_eq_true (List.all_eq_true.mp hadj i hi')
    have ha := eval_eq_of_sub (v := v) h0
    rw [eval_mul] at ha
    rw [ha, adjRow, eval_add, eval_add, eval_mul, eval_mul, eval_mul]
    have hk : ∀ k, k ∈ [0, 1, 2] → ‖eval v (adjQ i k)‖ ≤ 1 := by
      intro k hk
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hint i hi') k hk
      exact norm_eval_le_one' hv _ fun t ht => of_decide_eq_true (List.all_eq_true.mp h1 t ht)
    have b0 := hk 0 (by simp)
    have b1 := hk 1 (by simp)
    have b2 := hk 2 (by simp)
    refine FlatExtra.nlt_add (FlatExtra.nlt_add ?_ ?_) ?_
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) b0) (hrow 2 (Or.inl rfl))
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) b1)
        (hrow 3 (Or.inr (Or.inl rfl)))
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) b2)
        (hrow 4 (Or.inr (Or.inr rfl)))
  -- the determinant
  have edet : eval v detQ = ((1 / 576 : ℚ) : C7) * (v 26 ^ 2 * ((v 26 - 1) * (1 + v 26))) := by
    rw [detQ, eval_smul, eval_mul, eval_pow, eval_mul, vXm, eval_sub, eval_const, algebraMap_F,
      algebraMap_F, Rat.cast_one, eX, eX1]
  have h576' : ‖(576 : C7)‖ = 1 := by
    simpa using C7.norm_natCast_eq_one (N := 576) (by decide)
  have h576 : ‖((1 / 576 : ℚ) : C7)‖ = 1 := by
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, norm_div, norm_one, h576', div_one]
  have hdet : ‖eval v detQ‖ = ‖v 26 - 1‖ := by
    rw [edet, norm_mul, h576, one_mul, norm_mul, norm_pow, hX, one_pow, one_mul, norm_mul, h1X,
      mul_one]
  by_contra hX1
  push_neg at hX1
  have hd1 : 1 ≤ ‖eval v detQ‖ := by rw [hdet]; exact hX1
  have hv0 := hvar 0 (Or.inl rfl)
  have hv1 := hvar 1 (Or.inr (Or.inl rfl))
  have hv2 := hvar 2 (Or.inr (Or.inr rfl))
  rw [norm_mul] at hv0 hv1 hv2
  have e0 : ‖eval v (varQ 0)‖ = ‖v 28‖ := by
    rw [show varQ 0 = vd from rfl, vd, eval_var]
  have e1 : ‖eval v (varQ 1)‖ = ‖v 29‖ * ‖v 27‖ := by
    rw [show varQ 1 = mul ve vh from rfl, ve, vh, eval_mul, eval_var, eval_var, norm_mul]
  have e2 : ‖eval v (varQ 2)‖ = ‖v 30‖ := by
    rw [show varQ 2 = vs from rfl, vs, eval_var]
  have k0 : ‖v 28‖ < flatMu v := by
    rw [← e0]
    exact lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) hd1) hv0
  have k1 : ‖v 29‖ * ‖v 27‖ < flatMu v := by
    rw [← e1]
    exact lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) hd1) hv1
  have k2 : ‖v 30‖ < flatMu v := by
    rw [← e2]
    exact lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) hd1) hv2
  have hlt : flatMu v < flatMu v := max_lt (max_lt k0 k1) k2
  exact lt_irrefl _ hlt

/-! ## A unit point of the flat class -/

/-- **At a unit point of the flat class, `X ≡ 1` and `y ≡ 2`.** All data in `ℂ₇`. -/
theorem flat_point {N M d : ℕ} {n : ℤ} (hN : Nat.Coprime 7 N) (hd7 : Nat.Coprime 7 d)
    (h7M : 7 ∣ M) (h7n : (7 : ℤ) ∣ n) {x y X Y h τ B C t ρ p q : C7}
    (hXx : X * (1 - x) = x) (hYy : Y * (1 - y) = y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h1x : ‖1 - x‖ = 1) (h1y : ‖1 - y‖ = 1)
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hh : ‖h‖ < 1) (hh0 : h ≠ 0) (hτ : ‖τ‖ < 1) (hNh : (N : C7) * h = M) (hτd : τ * d = n)
    (hD : ‖hessDet 1 (-h) τ X Y‖ = 1) (hB1 : 1 < ‖B‖) (ht : t = C * B⁻¹)
    (ht1 : ‖t - 1‖ < 1) (hρ1 : ‖ρ‖ < 1) (hp : p = (1 + X)⁻¹) (hq : q = (τ + Y)⁻¹)
    (R1 : ‖p + t ^ 2 * q - 2 * ρ‖ < 1)
    (hPsi : ∀ j, j = 2 ∨ j = 3 ∨ j = 4 → Psi 1 (-h) τ B C X Y j = 0) :
    ‖X - 1‖ < 1 ∧ ‖y - 2‖ < 1 := by
  have h2n : ‖(2 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 2) (by decide)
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
  -- the parameters
  have hB0 : B ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hB1
    linarith
  have he : ‖B⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hB1
  have hδ : ‖τ + 2 * h‖ < 1 := FlatExtra.nlt_add hτ (by rw [norm_mul, h2n, one_mul]; exact hh)
  have hσc : ‖C * B⁻¹ - 1 - B⁻¹ / 2‖ < 1 := by
    have e : C * B⁻¹ - 1 - B⁻¹ / 2 = (t - 1) + -(B⁻¹ * 2⁻¹) := by
      rw [ht]
      ring
    rw [e]
    refine FlatExtra.nlt_add ht1 ?_
    rw [norm_neg, norm_mul, norm_inv (2 : C7), h2n, inv_one, mul_one]
    exact he
  -- the residue equation puts the point near the flat curve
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
  have hpq : ‖p + q‖ < 1 := by
    have e : p + q = (p + t ^ 2 * q - 2 * ρ) + (-((t - 1) * (t + 1) * q) + 2 * ρ) := by ring
    have ht2 : ‖t + 1‖ ≤ 1 := by
      have e' : t + 1 = (t - 1) + 2 := by ring
      rw [e']
      exact FlatExtra.nle_add ht1.le h2n.le
    rw [e]
    refine FlatExtra.nlt_add R1 (FlatExtra.nlt_add ?_ ?_)
    · rw [norm_neg, norm_mul, norm_mul, nq, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ht2) ht1
    · rw [norm_mul, h2n, one_mul]
      exact hρ1
  have hε1 : ‖X + Y + 1‖ < 1 := by
    have e : p + q = (τ + Y + (1 + X)) * p * q := by
      linear_combination (-q) * e1 + (-p) * e2
    have h1 : ‖τ + Y + (1 + X)‖ < 1 := by
      rw [e, norm_mul, norm_mul, np, nq, mul_one, mul_one] at hpq
      exact hpq
    have e' : X + Y + 1 = (τ + Y + (1 + X)) + -τ := by ring
    rw [e']
    exact FlatExtra.nlt_add h1 (by rw [norm_neg]; exact hτ)
  -- `‖xy - 1‖ = ‖ε‖`
  have hεxy : (X + Y + 1) * ((1 - x) * (1 - y)) = -(x * y - 1) := by
    linear_combination (1 - y) * hXx + (1 - x) * hYy
  have hnε : ‖x * y - 1‖ = ‖X + Y + 1‖ := by
    have e := congrArg norm hεxy
    rw [norm_mul, norm_mul, h1x, h1y, mul_one, mul_one, norm_neg] at e
    exact e.symm
  -- the flat estimate
  have hfe := FlatExtra.flat_extra hN hd7 h7M h7n hx hy h1y E1 E2 (by rw [hnε]; exact hε1)
  have hK : ‖((2 * n * N + 4 * M * d : ℤ) : C7)‖ = ‖τ + 2 * h‖ := by
    have e : ((2 * n * N + 4 * M * d : ℤ) : C7) = 2 * (N : C7) * (d : C7) * (τ + 2 * h) := by
      push_cast
      linear_combination (-(2 * (N : C7))) * hτd + (-(4 * (d : C7))) * hNh
    rw [e, norm_mul, norm_mul, norm_mul, h2n, C7.norm_natCast_eq_one hN,
      C7.norm_natCast_eq_one hd7]
    ring
  -- the flat chart
  obtain ⟨v, hvdef⟩ : ∃ v : ℕ → C7, v = flatVal X h (τ + 2 * h) B⁻¹ (C * B⁻¹ - 1 - B⁻¹ / 2) :=
    ⟨_, rfl⟩
  have v26 : v 26 = X := by rw [hvdef]; exact fv26 _ _ _ _ _
  have v27 : v 27 = h := by rw [hvdef]; exact fv27 _ _ _ _ _
  have v28 : v 28 = τ + 2 * h := by rw [hvdef]; exact fv28 _ _ _ _ _
  have v29 : v 29 = B⁻¹ := by rw [hvdef]; exact fv29 _ _ _ _ _
  have v30 : v 30 = C * B⁻¹ - 1 - B⁻¹ / 2 := by rw [hvdef]; exact fv30 _ _ _ _ _
  have hvf : FlatPt v :=
    ⟨by rw [hvdef]; exact fv_le nX.le hh.le hδ.le he.le hσc.le, by rw [v27]; exact hh,
      by rw [v28]; exact hδ, by rw [v29]; exact he, by rw [v30]; exact hσc⟩
  have hμ : 0 < flatMu v := by
    have h1 : 0 < ‖v 29‖ * ‖v 27‖ := by
      rw [v29, v27]
      exact mul_pos (norm_pos_iff.mpr (inv_ne_zero hB0)) (norm_pos_iff.mpr hh0)
    unfold flatMu
    exact lt_of_lt_of_le h1 (le_trans (le_max_right _ _) (le_max_left _ _))
  have hε : ‖X + Y + 1‖ < flatMu v := by
    rw [← hnε]
    rcases hfe with h1 | h1
    · rw [h1, sub_self, norm_zero]
      exact hμ
    · rw [hK, ← v28] at h1
      refine lt_of_lt_of_le h1 ?_
      unfold flatMu
      exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hrow : ∀ j, j = 2 ∨ j = 3 ∨ j = 4 → ‖eval v (Lflat j)‖ < flatMu v := fun j hj =>
    flat_row hj hvf v26 v27 v28 v29 v30 nY nτY hD hB0 (hPsi j hj) hε hμ
  have hX1 : ‖X - 1‖ < 1 := by
    have h1 := lin_alg (v := v) (by rw [v26]; exact nX) (by rw [v26]; exact n1X) hvf.le hrow
    rwa [v26] at h1
  refine ⟨hX1, ?_⟩
  -- `y = Y/(1 + Y) ≡ (-2)/(-1) = 2`
  have h1Y0 : 1 + Y ≠ 0 := fun e => by
    rw [e, norm_zero] at n1Y
    exact zero_ne_one n1Y
  have ey : y * (1 + Y) = Y := by linear_combination -hYy
  have hinv := mul_inv_cancel₀ h1Y0
  have e : y - 2 = -((Y + 2) * (1 + Y)⁻¹) := by
    linear_combination (1 + Y)⁻¹ * ey + (2 - y) * hinv
  rw [e, norm_neg, norm_mul, norm_inv, n1Y, inv_one, mul_one]
  have e' : Y + 2 = (X + Y + 1) + -(X - 1) := by ring
  rw [e']
  exact FlatExtra.nlt_add hε1 (by rw [norm_neg]; exact hX1)

/-! ## A unit place of the flat class -/

variable {K : Type*} [Field K] [CharZero K]

/-- **At a unit place of the flat class, `X ≡ 1` and `y ≡ 2`.** -/
theorem flat_place {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s) (hM0 : Nat.Coprime 7 M0)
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
    (hfl : ‖(τq : ℚ_[7])‖ < 1 ∧ ‖((Cq / Bq - 1 : ℚ) : ℚ_[7])‖ < 1 ∧
      ‖((rq / Bq ^ 2 : ℚ) : ℚ_[7])‖ < 1)
    (σ : K →ₐ[ℚ] PadicAlgCl 7) (hUx : ‖emb σ x‖ = 1) (hUy : ‖emb σ y‖ = 1)
    (hU1x : ‖emb σ (1 - x)‖ = 1) (hU1y : ‖emb σ (1 - y)‖ = 1)
    (hUD : ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1) :
    ‖emb σ X - 1‖ < 1 ∧ ‖emb σ y - 2‖ < 1 := by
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
  have hτc : ‖(τq : C7)‖ < 1 := by
    rw [nR]
    exact hfl.1
  have h7M : 7 ∣ M := by
    rw [hM]
    exact Dvd.dvd.mul_right (dvd_pow_self 7 (by omega)) M0
  have h7n : (7 : ℤ) ∣ n := by
    have hn' : ‖((n : ℤ) : ℚ_[7])‖ < 1 := by
      have e := hfl.1
      rw [hτq, Rat.cast_div, norm_div, Rat.cast_intCast, Rat.cast_natCast,
        Padic.norm_natCast_eq_one_iff.mpr hd7, div_one] at e
      exact e
    exact_mod_cast Padic.norm_intCast_lt_one_iff.mp hn'
  -- the shifts
  have htc : t = (Cq : C7) * (Bq : C7)⁻¹ := by rw [ht, Rat.cast_div, div_eq_mul_inv]
  have ht1 : ‖t - 1‖ < 1 := by
    have e := hfl.2.1
    rw [← nR, Rat.cast_sub, Rat.cast_one, ← ht] at e
    exact e
  have hρ1 : ‖ρ‖ < 1 := by
    have e := hfl.2.2
    rw [← nR, ← hρ] at e
    exact e
  have hB0 : (Bq : C7) ≠ 0 := by
    intro h0
    rw [htc, h0, inv_zero, mul_zero, zero_sub, norm_neg, norm_one] at ht1
    exact lt_irrefl _ ht1
  have nt : ‖t‖ = 1 := by
    have e : t = 1 + (t - 1) := by ring
    rw [e, FlatExtra.nadd_of_lt (x := 1) (y := t - 1) (by rw [norm_one]; exact ht1), norm_one]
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
  exact flat_point hN hd7 h7M h7n hXxc hYyc hUx hUy h1xc h1yc E1c E2c hh' hh0 hτc hNh hτd hDc
    hB1 htc ht1 hρ1 hp hqd R1 hPsi

/-! ## The count and the theorem -/

variable [FiniteDimensional ℚ K]

/-- **At most one unit place in the flat class.** -/
theorem u_card_le_one_flat {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s) (hM0 : Nat.Coprime 7 M0)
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
    (hfl : ‖(τq : ℚ_[7])‖ < 1 ∧ ‖((Cq / Bq - 1 : ℚ) : ℚ_[7])‖ < 1 ∧
      ‖((rq / Bq ^ 2 : ℚ) : ℚ_[7])‖ < 1) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖emb σ x‖ = 1 ∧
      ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
      ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1).card ≤ 1 := by
  refine UCount.u_embeddings_le_one hs hM0 hN hM hd hd7 hq τq hτq h hh hNM hgen hy0 hx1 hy1 hX
    E1 E2 ?_
  rintro σ σ' ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩
  obtain ⟨hX1, hy2⟩ := flat_place hs hM0 hN hM hd7 hq τq Bq Cq rq hτq h τ hh hτ hNM hx1 hy1 hX
    E1 E2 hdet hlam1 hlam2 hlam3 hlam4 hk hfl σ a1 a3 a2 a4 a5
  obtain ⟨hX1', hy2'⟩ := flat_place hs hM0 hN hM hd7 hq τq Bq Cq rq hτq h τ hh hτ hNM hx1 hy1 hX
    E1 E2 hdet hlam1 hlam2 hlam3 hlam4 hk hfl σ' b1 b3 b2 b4 b5
  refine ⟨?_, ?_⟩
  · have e : emb σ X - emb σ' X = (emb σ X - 1) + -(emb σ' X - 1) := by ring
    rw [e]
    exact FlatExtra.nlt_add hX1 (by rw [norm_neg]; exact hX1')
  · have e : emb σ y - emb σ' y = (emb σ y - 2) + -(emb σ' y - 2) := by ring
    rw [e]
    exact FlatExtra.nlt_add hy2 (by rw [norm_neg]; exact hy2')

/-- **At most one unit place**, for a shift pole outside the product class. -/
theorem u_card_le_one' {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s) (hM0 : Nat.Coprime 7 M0)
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
    (hnc1 : ¬ (‖((τq - 1 : ℚ) : ℚ_[7])‖ < 1 ∧ ‖((Cq / Bq + 1 : ℚ) : ℚ_[7])‖ < 1 ∧
      ‖((rq / Bq ^ 2 - 4 : ℚ) : ℚ_[7])‖ < 1)) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖emb σ x‖ = 1 ∧
      ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
      ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1).card ≤ 1 := by
  by_cases hfl : ‖(τq : ℚ_[7])‖ < 1 ∧ ‖((Cq / Bq - 1 : ℚ) : ℚ_[7])‖ < 1 ∧
      ‖((rq / Bq ^ 2 : ℚ) : ℚ_[7])‖ < 1
  · exact u_card_le_one_flat hs hM0 hN hM hd hd7 hq τq Bq Cq rq hτq h τ hh hτ hNM hgen hy0 hx1
      hy1 hX E1 E2 hdet hlam1 hlam2 hlam3 hlam4 hk hfl
  · exact UCap.u_card_le_one hs hM0 hN hM hd hd7 hq τq Bq Cq rq hτq h τ hh hτ hNM hgen hy0 hx1
      hy1 hX E1 E2 hdet hlam1 hlam2 hlam3 hk hfl hnc1

/-- **Theorem 2.2 (i) for `v₇(h) > 0` with a shift pole: `[K : ℚ] ≤ 2`**, outside the product
class `(τ, C/B, r/B²) ≡ (1, -1, 4)` modulo `7`. -/
theorem finrank_le_two_pole' {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s)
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
    (hk : 1 < max ‖(Bq : ℚ_[7])‖ ‖(Cq : ℚ_[7])‖)
    (hnc1 : ¬ (‖((τq - 1 : ℚ) : ℚ_[7])‖ < 1 ∧ ‖((Cq / Bq + 1 : ℚ) : ℚ_[7])‖ < 1 ∧
      ‖((rq / Bq ^ 2 - 4 : ℚ) : ℚ_[7])‖ < 1)) :
    Module.finrank ℚ K ≤ 2 :=
  HPos.finrank_le_two_of_ucap hs hM0 hN hM hd hd7 hτ1 hτh hq τq Bq Cq rq hτq h τ hh hτ hNM hgen
    hx0 hy0 hx1 hy1 hX E1 E2 hdet hlam1 hlam2 hlam3
    ((u_card_le_one' hs hM0 hN hM hd hd7 hq τq Bq Cq rq hτq h τ hh hτ hNM hgen hy0 hx1 hy1 hX E1
      E2 hdet hlam1 hlam2 hlam3 hlam4 hk hnc1).trans (by norm_num))

end NahmDR.UFlat
