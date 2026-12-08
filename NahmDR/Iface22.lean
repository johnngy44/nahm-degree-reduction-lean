import NahmDR.Deep22Pt
import NahmDR.Iface22Data
import NahmDR.Cubic22

/-!
# The shallow and interface places (abstract part)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.2,
"Shallow and interface places". At a nonsoft place with `0 < v(D) ≤ k` the weighted identities

  `h^{3j} Ψⱼ = Cⱼ(L, T, W) + Eⱼ`

of `Wt22.lean` are used through their leading terms. Here `‖L‖ = ‖D‖ β` and `‖W‖ ≤ ‖D‖`.

* `shallow_abs` (`0 < v(D) < k`, that is `‖L‖ > 1`): in `C₂` the term `L³T` dominates unless
  `‖T‖ ≤ ‖D‖`; then the point is cubic, `‖W‖ = ‖D‖`, and in `C₃` the term `L⁴W` dominates.
  So there is no such point. (The paper argues by Hensel uniqueness against the exact branch
  `D = 0`; the weights of the error terms make the direct domination argument available.)
* `iface_cubic_abs` (`v(D) = k`, `‖L‖ = 1`): `T/L` is small, because the ideal
  `(C₂, C₃, C₄)(1, t, z)` contains `t` modulo `7` (the certificate of `Deep22Defs`). So a
  nonsoft interface point is cubic.
* `iface_one_abs`: on the interface `C₁ + E₁` is a unit, so `v₇(r) = -3k`.
* `uniq_abs`: two interface points with the same residue of `h` coincide. With `D = θ w` the
  equations `C₁ + E₁ = ρ h³ w³` and `C₂ + E₂ = 0` have first-order parts with a unit
  determinant: the differences `Δh, Δw` satisfy `‖Δh‖, ‖Δw‖ ≤ σ max(‖Δh‖, ‖Δw‖)` with `σ < 1`.

The chart at a point is in `Iface22Pt.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.Wt22 NahmDR.Deep22

namespace NahmDR.Iface22

/-! ## Norms -/

theorem nm_le {x y : C7} {r : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ r) : ‖x * y‖ ≤ r := by
  rw [norm_mul]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _) hx) hy

theorem nm_le' {x y : C7} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ r := by
  rw [norm_mul]
  exact le_trans (mul_le_of_le_one_right (norm_nonneg _) hy) hx

/-- A positive power of a small integral number is small. -/
theorem pow_small {x : C7} {r : ℝ} (h1 : ‖x‖ ≤ 1) (hs : ‖x‖ ≤ r) (n : ℕ) : ‖x ^ (n + 1)‖ ≤ r := by
  rw [pow_succ]
  exact nm_le (i_pow h1 n) hs

theorem u2 : ‖(2 : C7)‖ = 1 := by simpa using unit_nat (n := 2) (by decide)

theorem i6 : ‖(6 : C7)‖ ≤ 1 := le_of_eq u6

theorem i15 : ‖(15 : C7)‖ ≤ 1 := by simpa using i_nat 15

theorem i18 : ‖(18 : C7)‖ ≤ 1 := by simpa using i_nat 18

theorem i48 : ‖(48 : C7)‖ ≤ 1 := le_of_eq u48

theorem i135 : ‖(135 : C7)‖ ≤ 1 := by simpa using i_nat 135

theorem i405 : ‖(405 : C7)‖ ≤ 1 := by simpa using i_nat 405

theorem i450 : ‖(450 : C7)‖ ≤ 1 := by simpa using i_nat 450

theorem ihalf : ‖(1 / 2 : C7)‖ ≤ 1 := le_of_eq (by rw [norm_div, norm_one, u2, div_one])

theorem i152 : ‖(15 / 2 : C7)‖ ≤ 1 := by
  rw [norm_div, u2, div_one]
  exact i15

theorem ne_of_unit {x : C7} (h : ‖x‖ = 1) : x ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at h
  exact zero_ne_one h

/-! ## Sums over the table of a form -/

/-- The term of `Cⱼ` of a table entry. -/
def tmv (L T W : C7) (t : ℚ × ℕ × ℕ × ℕ) : C7 :=
  (t.1 : C7) * (L ^ t.2.1 * (T ^ t.2.2.1 * W ^ t.2.2.2))

theorem cVal_eq_sum (j : ℕ) (L T W : C7) : cVal j L T W = ((cTab j).map (tmv L T W)).sum :=
  rfl

theorem sum_filter_split {α : Type*} (p : α → Bool) (f : α → C7) :
    ∀ l : List α,
      (l.map f).sum = ((l.filter p).map f).sum + ((l.filter fun t => !p t).map f).sum
  | [] => by simp
  | a :: l => by
    have ih := sum_filter_split p f l
    by_cases h : p a = true
    · have e1 : (a :: l).filter p = a :: l.filter p := by simp [h]
      have e2 : (a :: l).filter (fun t => !p t) = l.filter fun t => !p t := by simp [h]
      rw [e1, e2, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
      ring
    · have e1 : (a :: l).filter p = l.filter p := by simp [h]
      have e2 : (a :: l).filter (fun t => !p t) = a :: l.filter fun t => !p t := by simp [h]
      rw [e1, e2, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
      ring

theorem norm_map_sum_le {α : Type*} (f : α → C7) {M : ℝ} (hM : 0 ≤ M) :
    ∀ l : List α, (∀ t ∈ l, ‖f t‖ ≤ M) → ‖(l.map f).sum‖ ≤ M
  | [], _ => by
    rw [List.map_nil, List.sum_nil, norm_zero]
    exact hM
  | a :: l, h => by
    rw [List.map_cons, List.sum_cons]
    exact nle_add (h a (List.mem_cons.mpr (Or.inl rfl)))
      (norm_map_sum_le f hM l fun t ht => h t (List.mem_cons_of_mem _ ht))

/-- **A form minus its selected terms** is at most the largest of the other terms. -/
theorem cVal_dom (j : ℕ) (p : ℚ × ℕ × ℕ × ℕ → Bool) (L T W : C7) {M : ℝ} (hM : 0 ≤ M)
    (hrest : ∀ t ∈ cTab j, p t = false → ‖tmv L T W t‖ ≤ M) :
    ‖cVal j L T W - (((cTab j).filter p).map (tmv L T W)).sum‖ ≤ M := by
  rw [cVal_eq_sum, sum_filter_split p (tmv L T W) (cTab j), add_sub_cancel_left]
  refine norm_map_sum_le _ hM _ fun t ht => ?_
  obtain ⟨h1, h2⟩ := List.mem_filter.mp ht
  refine hrest t h1 ?_
  simpa using h2

/-- The size of a term. -/
theorem norm_tmv_le (L T W : C7) {t : ℚ × ℕ × ℕ × ℕ} (ht : ¬ 7 ∣ t.1.den) :
    ‖tmv L T W t‖ ≤ ‖L‖ ^ t.2.1 * (‖T‖ ^ t.2.2.1 * ‖W‖ ^ t.2.2.2) := by
  have hc : ‖(t.1 : C7)‖ ≤ 1 := by
    have h := UTop.norm_coeff_le (c := t.1) ht
    rwa [algebraMap_F] at h
  unfold tmv
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  exact mul_le_of_le_one_left (by positivity) hc

/-- The facts from the checks. -/
theorem tab_int {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) {t : ℚ × ℕ × ℕ × ℕ} (ht : t ∈ cTab j) :
    ¬ 7 ∣ t.1.den := by
  have h := ifaceChk_ok
  simp only [ifaceChk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩ := h
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h1 j hj) t ht)

theorem tab_S2 {t : ℚ × ℕ × ℕ × ℕ} (ht : t ∈ cTab 2) (hl : isL31 t = false) :
    t.2.1 ≤ 2 ∧ 1 ≤ t.2.2.1 + t.2.2.2 := by
  have h := ifaceChk_ok
  simp only [ifaceChk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, h2⟩, -⟩, -⟩, -⟩ := h
  have h' : (isL31 t || (decide (t.2.1 ≤ 2) && decide (1 ≤ t.2.2.1 + t.2.2.2))) = true :=
    List.all_eq_true.mp h2 t ht
  rw [hl, Bool.false_or, Bool.and_eq_true] at h'
  exact ⟨of_decide_eq_true h'.1, of_decide_eq_true h'.2⟩

theorem tab_S3 {t : ℚ × ℕ × ℕ × ℕ} (ht : t ∈ cTab 3) (hl : isL41 t = false) :
    t.2.1 ≤ 4 ∧ 2 ≤ t.2.2.1 + t.2.2.2 := by
  have h := ifaceChk_ok
  simp only [ifaceChk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, -⟩, h3⟩, -⟩, -⟩ := h
  have h' : (isL41 t || (decide (t.2.1 ≤ 4) && decide (2 ≤ t.2.2.1 + t.2.2.2))) = true :=
    List.all_eq_true.mp h3 t ht
  rw [hl, Bool.false_or, Bool.and_eq_true] at h'
  exact ⟨of_decide_eq_true h'.1, of_decide_eq_true h'.2⟩

theorem chkWD_ok : intOK wW = true ∧ hasV 33 wW = true := by
  have h := ifaceChk_ok
  simp only [ifaceChk, Bool.and_eq_true] at h
  obtain ⟨-, h5⟩ := h
  unfold chkWD at h5
  rw [Bool.and_eq_true] at h5
  exact h5

/-- The leading term of `C₂` for a large `L`. -/
theorem lead31 (L T W : C7) : (((cTab 2).filter isL31).map (tmv L T W)).sum = L ^ 3 * T := by
  have e : (cTab 2).filter isL31 = [(1, 3, 1, 0)] := rfl
  rw [e]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tmv]
  push_cast
  ring

/-- The leading term of `C₃` for a large `L`. -/
theorem lead41 (L T W : C7) : (((cTab 3).filter isL41).map (tmv L T W)).sum = L ^ 4 * W := by
  have e : (cTab 3).filter isL41 = [(1, 4, 0, 1)] := rfl
  rw [e]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tmv]
  push_cast
  ring

/-- `C₁`. -/
theorem cVal_one (L T W : C7) :
    cVal 1 L T W = 1 / 2 * L ^ 2 + 3 * L * T + 15 / 2 * T ^ 2 + 3 * W := by
  have e : cTab 1 = [(1 / 2, 2, 0, 0), (3, 1, 1, 0), (15 / 2, 0, 2, 0), (3, 0, 0, 1)] := rfl
  unfold cVal
  rw [e]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

/-! ## Real numbers -/

/-- `Rⁱ xᵏ yˡ ≤ R^I δ^N` for `R ≥ 1`, `x, y ≤ δ ≤ 1`, `i ≤ I`, `N ≤ k + l`. -/
theorem mono_bound {R x y δ : ℝ} (hR : 1 ≤ R) (hx0 : 0 ≤ x) (hxδ : x ≤ δ) (hy0 : 0 ≤ y)
    (hyδ : y ≤ δ) (hδ1 : δ ≤ 1) {i k l I N : ℕ} (hi : i ≤ I) (hkl : N ≤ k + l) :
    R ^ i * (x ^ k * y ^ l) ≤ R ^ I * δ ^ N := by
  have hδ0 : 0 ≤ δ := le_trans hx0 hxδ
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have h1 : R ^ i ≤ R ^ I := pow_le_pow_right₀ hR hi
  have h2 : x ^ k ≤ δ ^ k := pow_le_pow_left₀ hx0 hxδ k
  have h3 : y ^ l ≤ δ ^ l := pow_le_pow_left₀ hy0 hyδ l
  have h4 : x ^ k * y ^ l ≤ δ ^ k * δ ^ l :=
    mul_le_mul h2 h3 (pow_nonneg hy0 _) (pow_nonneg hδ0 _)
  have h5 : δ ^ k * δ ^ l ≤ δ ^ N := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hδ0 hδ1 hkl
  exact mul_le_mul h1 (le_trans h4 h5) (mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hy0 _))
    (pow_nonneg hR0 _)

/-- A profile with `x ≤ 1`, `R ≥ 1`, `y ≤ 1`: `x^{n₁} R^{n₂} y^{n₃} ≤ R^I y` for `n₂ ≤ I`,
`n₃ ≥ 1`. -/
theorem prof_one {x R y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hR : 1 ≤ R) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) {n1 n2 n3 I : ℕ} (h2 : n2 ≤ I) (h3 : 1 ≤ n3) :
    x ^ n1 * R ^ n2 * y ^ n3 ≤ R ^ I * y := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have a1 : x ^ n1 ≤ 1 := pow_le_one₀ hx0 hx1
  have a2 : R ^ n2 ≤ R ^ I := pow_le_pow_right₀ hR h2
  have a3 : y ^ n3 ≤ y := by
    have h := pow_le_pow_of_le_one hy0 hy1 h3
    rwa [pow_one] at h
  have a4 : x ^ n1 * R ^ n2 ≤ 1 * R ^ I := mul_le_mul a1 a2 (pow_nonneg hR0 _) zero_le_one
  rw [one_mul] at a4
  exact mul_le_mul a4 a3 (pow_nonneg hy0 _) (pow_nonneg hR0 _)

/-- A profile with `x ≤ y ≤ 1`, `R ≥ 1`: `x^{n₁} R^{n₂} y^{n₃} ≤ R^I y^N` for `n₂ ≤ I`,
`N ≤ n₁ + n₃`. -/
theorem prof_two {x R y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hR : 1 ≤ R) (hy1 : y ≤ 1)
    {n1 n2 n3 I N : ℕ} (h2 : n2 ≤ I) (hN : N ≤ n1 + n3) :
    x ^ n1 * R ^ n2 * y ^ n3 ≤ R ^ I * y ^ N := by
  have h := mono_bound hR hx0 hxy (le_trans hx0 hxy) le_rfl hy1 (i := n2) (k := n1) (l := n3)
    h2 hN
  have e : x ^ n1 * R ^ n2 * y ^ n3 = R ^ n2 * (x ^ n1 * y ^ n3) := by ring
  rw [e]
  exact h

/-! ## The shallow places -/

/-- **No shallow nonsoft point.** `‖L‖ > 1`, `‖T‖ ≤ 1`, `‖W‖ ≤ δ < 1` with equality at a cubic
point, and the errors of the weighted identities. -/
theorem shallow_abs {L T W E2 E3 : C7} {δ : ℝ} (h2 : cVal 2 L T W + E2 = 0)
    (h3 : cVal 3 L T W + E3 = 0) (hR : 1 < ‖L‖) (hT : ‖T‖ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hW : ‖W‖ ≤ δ) (hWu : ‖T‖ < 1 → ‖W‖ = δ) (b2 : ‖E2‖ ≤ ‖L‖ ^ 3 * δ)
    (b3 : ‖T‖ ≤ δ → ‖E3‖ ≤ ‖L‖ ^ 4 * δ ^ 2) : False := by
  have hR0 : 0 < ‖L‖ := lt_trans zero_lt_one hR
  -- `‖T‖ ≤ δ`: otherwise `L³T` dominates in `C₂`
  have hTδ : ‖T‖ ≤ δ := by
    by_contra hcon
    have hlt : δ < ‖T‖ := not_le.mp hcon
    have hTpos : 0 < ‖T‖ := lt_trans hδ0 hlt
    have hrest : ‖cVal 2 L T W - L ^ 3 * T‖ ≤ ‖L‖ ^ 2 * ‖T‖ ^ 1 := by
      rw [← lead31 L T W]
      refine cVal_dom 2 isL31 L T W (by positivity) fun t ht hl => ?_
      obtain ⟨c1, c2⟩ := tab_S2 ht hl
      exact le_trans (norm_tmv_le L T W (tab_int (j := 2) (by decide) ht))
        (mono_bound hR.le (norm_nonneg _) le_rfl (norm_nonneg _) (le_trans hW hlt.le) hT c1 c2)
    rw [pow_one] at hrest
    have hlead : ‖L ^ 3 * T‖ = ‖L‖ ^ 3 * ‖T‖ := by rw [norm_mul, norm_pow]
    have s1 : ‖L‖ ^ 2 * ‖T‖ < ‖L‖ ^ 3 * ‖T‖ := by
      refine mul_lt_mul_of_pos_right ?_ hTpos
      have e : ‖L‖ ^ 3 = ‖L‖ ^ 2 * ‖L‖ := by ring
      rw [e]
      exact lt_mul_of_one_lt_right (pow_pos hR0 2) hR
    have s2 : ‖L‖ ^ 3 * δ < ‖L‖ ^ 3 * ‖T‖ := mul_lt_mul_of_pos_left hlt (pow_pos hR0 3)
    have e : L ^ 3 * T + ((cVal 2 L T W - L ^ 3 * T) + E2) = 0 := by linear_combination h2
    refine no_dom e ?_
    rw [hlead]
    exact nlt_add (lt_of_le_of_lt hrest s1) (lt_of_le_of_lt b2 s2)
  -- the point is cubic and `L⁴W` dominates in `C₃`
  have hT1 : ‖T‖ < 1 := lt_of_le_of_lt hTδ hδ1
  have hWδ : ‖W‖ = δ := hWu hT1
  have hrest : ‖cVal 3 L T W - L ^ 4 * W‖ ≤ ‖L‖ ^ 4 * δ ^ 2 := by
    rw [← lead41 L T W]
    refine cVal_dom 3 isL41 L T W (by positivity) fun t ht hl => ?_
    obtain ⟨c1, c2⟩ := tab_S3 ht hl
    exact le_trans (norm_tmv_le L T W (tab_int (j := 3) (by decide) ht))
      (mono_bound hR.le (norm_nonneg _) hTδ (norm_nonneg _) hW hδ1.le c1 c2)
  have hlead : ‖L ^ 4 * W‖ = ‖L‖ ^ 4 * δ := by rw [norm_mul, norm_pow, hWδ]
  have s1 : ‖L‖ ^ 4 * δ ^ 2 < ‖L‖ ^ 4 * δ := by
    refine mul_lt_mul_of_pos_left ?_ (pow_pos hR0 4)
    have e : δ ^ 2 = δ * δ := by ring
    rw [e]
    exact mul_lt_of_lt_one_right hδ0 hδ1
  have e : L ^ 4 * W + ((cVal 3 L T W - L ^ 4 * W) + E3) = 0 := by linear_combination h3
  refine no_dom e ?_
  rw [hlead]
  exact nlt_add (lt_of_le_of_lt hrest s1) (lt_of_le_of_lt (b3 hTδ) s1)

/-! ## The interface: the point is cubic -/

/-- `t` and `z` are small if the three forms `Cⱼ(1, t, z)` are. -/
theorem tz_small {t z : C7} (it : ‖t‖ ≤ 1) (iz : ‖z‖ ≤ 1) (m2 : ‖cVal 2 1 t z‖ < 1)
    (m3 : ‖cVal 3 1 t z‖ < 1) (m4 : ‖cVal 4 1 t z‖ < 1) : ‖t‖ < 1 ∧ ‖z‖ < 1 := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → C7, w = Deep22.pt2 t z := ⟨_, rfl⟩
  have iw : ∀ i, ‖w i‖ ≤ 1 := by
    rw [hw]
    exact pt2_le it iz
  have w0 : w 0 = t := by rw [hw, pt2_0]
  have w1 : w 1 = z := by rw [hw, pt2_1]
  have v2 : eval w (Pj 2) = cVal 2 1 t z := by rw [hw, eval_Pj]
  have v3 : eval w (Pj 3) = cVal 3 1 t z := by rw [hw, eval_Pj]
  have v4 : eval w (Pj 4) = cVal 4 1 t z := by rw [hw, eval_Pj]
  have hS : ∀ s ∈ [Pj 2, Pj 3, Pj 4], ‖eval w s‖ < 1 := by
    intro s hs
    have hc : s = Pj 2 ∨ s = Pj 3 ∨ s = Pj 4 := by simpa using hs
    rcases hc with h | h | h
    · rw [h, v2]
      exact m2
    · rw [h, v3]
      exact m3
    · rw [h, v4]
      exact m4
  have hI := chkI_ok
  unfold chkI at hI
  rw [Bool.and_eq_true] at hI
  refine ⟨?_, ?_⟩
  · have h := small_step iw hS hI.1
    rwa [xC, eval_var, w0] at h
  · have h := small_step iw hS hI.2
    rwa [xC, eval_var, w1] at h

/-- **A nonsoft interface point is cubic**: `‖L‖ = 1` and small errors give `‖T‖ < 1`. -/
theorem iface_cubic_abs {L T W E2 E3 E4 : C7} (h2 : cVal 2 L T W + E2 = 0)
    (h3 : cVal 3 L T W + E3 = 0) (h4 : cVal 4 L T W + E4 = 0) (uL : ‖L‖ = 1) (hT : ‖T‖ ≤ 1)
    (hW : ‖W‖ ≤ 1) (b2 : ‖E2‖ < 1) (b3 : ‖E3‖ < 1) (b4 : ‖E4‖ < 1) : ‖T‖ < 1 := by
  have hL : L ≠ 0 := ne_of_unit uL
  obtain ⟨t, ht⟩ : ∃ t : C7, t = T / L := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : C7, z = W / L ^ 2 := ⟨_, rfl⟩
  have nt : ‖t‖ = ‖T‖ := by rw [ht, norm_div, uL, div_one]
  have nz : ‖z‖ = ‖W‖ := by rw [hz, norm_div, norm_pow, uL, one_pow, div_one]
  have s2 := cVal_scaleL (j := 2) (by decide) (T := T) (W := W) hL
  have s3 := cVal_scaleL (j := 3) (by decide) (T := T) (W := W) hL
  have s4 := cVal_scaleL (j := 4) (by decide) (T := T) (W := W) hL
  rw [← ht, ← hz] at s2 s3 s4
  obtain ⟨-, n2⟩ := scaled_val hL s2 h2
  obtain ⟨-, n3⟩ := scaled_val hL s3 h3
  obtain ⟨-, n4⟩ := scaled_val hL s4 h4
  rw [uL, one_pow, div_one] at n2 n3 n4
  have r := tz_small (le_of_eq_of_le nt hT) (le_of_eq_of_le nz hW) (by rw [n2]; exact b2)
    (by rw [n3]; exact b3) (by rw [n4]; exact b4)
  rw [← nt]
  exact r.1

/-- **The first coefficient on the interface** is a unit. -/
theorem iface_one_abs {L T W E1 : C7} (uL : ‖L‖ = 1) (sT : ‖T‖ < 1) (sW : ‖W‖ < 1)
    (sE : ‖E1‖ < 1) : ‖cVal 1 L T W + E1‖ = 1 := by
  have e : cVal 1 L T W + E1 = 1 / 2 * L ^ 2 + (3 * L * T + 15 / 2 * T ^ 2 + 3 * W + E1) := by
    rw [cVal_one]
    ring
  have hlead : ‖(1 / 2 : C7) * L ^ 2‖ = 1 := by
    rw [norm_mul, norm_div, norm_one, u2, div_one, norm_pow, uL, one_pow, one_mul]
  have h1 : ‖3 * L * T‖ < 1 := lt_of_le_of_lt (nm_le (i_mul i3 (le_of_eq uL)) le_rfl) sT
  have h2 : ‖15 / 2 * T ^ 2‖ < 1 :=
    lt_of_le_of_lt (nm_le i152 (pow_small sT.le le_rfl 1)) sT
  have h3 : ‖3 * W‖ < 1 := lt_of_le_of_lt (nm_le i3 le_rfl) sW
  have hsm : ‖3 * L * T + 15 / 2 * T ^ 2 + 3 * W + E1‖ < ‖(1 / 2 : C7) * L ^ 2‖ := by
    rw [hlead]
    exact nlt_add (nlt_add (nlt_add h1 h2) h3) sE
  rw [e, ultra_norm_add_of_lt hsm, hlead]

/-! ## The interface: uniqueness in a residue class -/

/-- The residue relation of the first equation: `L² ≡ 2ρ h³ w³`. -/
theorem res_rel {h w ℓ ρ L T W E1 : C7} {σ : ℝ} (hσ1 : σ < 1) (uw : ‖w‖ = 1) (uℓ : ‖ℓ‖ = 1)
    (eL : L = w * ℓ) (sT : ‖T‖ ≤ σ) (sW : ‖W‖ ≤ σ) (sE : ‖E1‖ ≤ σ)
    (e1 : cVal 1 L T W + E1 = ρ * h ^ 3 * w ^ 3) :
    ‖L ^ 2 - 2 * ρ * h ^ 3 * w ^ 3‖ ≤ σ ∧ ‖ℓ ^ 2 - 2 * ρ * h ^ 3 * w‖ ≤ σ := by
  have iL : ‖L‖ ≤ 1 := le_of_eq (by rw [eL, norm_mul, uw, uℓ, one_mul])
  have iT : ‖T‖ ≤ 1 := le_trans sT hσ1.le
  have e : L ^ 2 - 2 * ρ * h ^ 3 * w ^ 3 =
      -(2 * (3 * L * T + 15 / 2 * T ^ 2 + 3 * W + E1)) := by
    rw [cVal_one] at e1
    linear_combination 2 * e1
  have n : ‖L ^ 2 - 2 * ρ * h ^ 3 * w ^ 3‖ ≤ σ := by
    rw [e, norm_neg]
    refine nm_le i2 ?_
    exact nle_add (nle_add (nle_add (nm_le (i_mul i3 iL) sT) (nm_le i152 (pow_small iT sT 1)))
      (nm_le i3 sW)) sE
  refine ⟨n, ?_⟩
  have e' : L ^ 2 - 2 * ρ * h ^ 3 * w ^ 3 = w ^ 2 * (ℓ ^ 2 - 2 * ρ * h ^ 3 * w) := by
    rw [eL]
    ring
  rw [e', norm_mul, norm_pow, uw, one_pow, one_mul] at n
  exact n

/-- **Uniqueness on the interface.** Two solutions of `C₁ + E₁ = ρ h³ w³`, `C₂ + E₂ = 0` with
`L = w ℓ(h)`, `T = T(h)`, small `T, W, E₁`, and `W, E₁, E₂` Lipschitz in `(h, w)` with a small
constant, coincide if `h ≡ h'`. -/
theorem uniq_abs {h h' w w' ℓ ℓ' ℓt τ ρ L L' T T' W W' E1 E1' E2 E2' : C7} {σ : ℝ}
    (hσ1 : σ < 1) (uh : ‖h‖ = 1) (uh' : ‖h'‖ = 1) (uw : ‖w‖ = 1) (uw' : ‖w'‖ = 1)
    (uℓ : ‖ℓ‖ = 1) (uℓ' : ‖ℓ'‖ = 1) (iℓt : ‖ℓt‖ ≤ 1) (uτ : ‖τ‖ = 1) (uρ : ‖ρ‖ = 1)
    (eL : L = w * ℓ) (eL' : L' = w' * ℓ') (eℓ : ℓ - ℓ' = ℓt * (h - h'))
    (eT : T - T' = τ * (h - h')) (sT : ‖T‖ ≤ σ) (sT' : ‖T'‖ ≤ σ) (sW : ‖W‖ ≤ σ)
    (sW' : ‖W'‖ ≤ σ) (sE : ‖E1‖ ≤ σ) (sE' : ‖E1'‖ ≤ σ)
    (lW : ‖W - W'‖ ≤ σ * max ‖h - h'‖ ‖w - w'‖)
    (lE1 : ‖E1 - E1'‖ ≤ σ * max ‖h - h'‖ ‖w - w'‖)
    (lE2 : ‖E2 - E2'‖ ≤ σ * max ‖h - h'‖ ‖w - w'‖)
    (e1 : cVal 1 L T W + E1 = ρ * h ^ 3 * w ^ 3)
    (e1' : cVal 1 L' T' W' + E1' = ρ * h' ^ 3 * w' ^ 3)
    (e2 : cVal 2 L T W + E2 = 0) (e2' : cVal 2 L' T' W' + E2' = 0) (hh : ‖h - h'‖ < 1) :
    h = h' ∧ w = w' := by
  have hσ0 : 0 ≤ σ := le_trans (norm_nonneg _) sT
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = max ‖h - h'‖ ‖w - w'‖ := ⟨_, rfl⟩
  rw [← hε] at lW lE1 lE2
  have hhε : ‖h - h'‖ ≤ ε := by
    rw [hε]
    exact le_max_left _ _
  have hwε : ‖w - w'‖ ≤ ε := by
    rw [hε]
    exact le_max_right _ _
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg _) hhε
  -- integrality
  have uL : ‖L‖ = 1 := by rw [eL, norm_mul, uw, uℓ, one_mul]
  have uL' : ‖L'‖ = 1 := by rw [eL', norm_mul, uw', uℓ', one_mul]
  have iL : ‖L‖ ≤ 1 := le_of_eq uL
  have iL' : ‖L'‖ ≤ 1 := le_of_eq uL'
  have iT : ‖T‖ ≤ 1 := le_trans sT hσ1.le
  have iT' : ‖T'‖ ≤ 1 := le_trans sT' hσ1.le
  have iW : ‖W‖ ≤ 1 := le_trans sW hσ1.le
  have iW' : ‖W'‖ ≤ 1 := le_trans sW' hσ1.le
  have ih : ‖h‖ ≤ 1 := le_of_eq uh
  have ih' : ‖h'‖ ≤ 1 := le_of_eq uh'
  have iw : ‖w‖ ≤ 1 := le_of_eq uw
  have iw' : ‖w'‖ ≤ 1 := le_of_eq uw'
  have iℓ : ‖ℓ‖ ≤ 1 := le_of_eq uℓ
  have iℓ' : ‖ℓ'‖ ≤ 1 := le_of_eq uℓ'
  have iρ : ‖ρ‖ ≤ 1 := le_of_eq uρ
  have iτ : ‖τ‖ ≤ 1 := le_of_eq uτ
  have ihh : ‖h ^ 2 + h * h' + h' ^ 2‖ ≤ 1 :=
    i_add (i_add (i_pow ih 2) (i_mul ih ih')) (i_pow ih' 2)
  -- the residue relations
  obtain ⟨rL, rℓ⟩ := res_rel (h := h) hσ1 uw uℓ eL sT sW sE e1
  obtain ⟨-, rℓ'⟩ := res_rel (h := h') hσ1 uw' uℓ' eL' sT' sW' sE' e1'
  -- `w ≡ w'`
  have nℓ : ‖ℓ - ℓ'‖ ≤ ‖h - h'‖ := by
    rw [eℓ]
    exact nm_le iℓt le_rfl
  have hw1 : ‖w - w'‖ < 1 := by
    have key : 2 * ρ * h ^ 3 * (w - w') =
        (ℓ - ℓ') * (ℓ + ℓ') - 2 * ρ * ((h - h') * (h ^ 2 + h * h' + h' ^ 2)) * w' -
          ((ℓ ^ 2 - 2 * ρ * h ^ 3 * w) - (ℓ' ^ 2 - 2 * ρ * h' ^ 3 * w')) := by ring
    have a1 : ‖(ℓ - ℓ') * (ℓ + ℓ')‖ < 1 :=
      lt_of_le_of_lt (nm_le' nℓ (i_add iℓ iℓ')) hh
    have a2 : ‖2 * ρ * ((h - h') * (h ^ 2 + h * h' + h' ^ 2)) * w'‖ < 1 :=
      lt_of_le_of_lt (nm_le' (nm_le (i_mul i2 iρ) (nm_le' le_rfl ihh)) iw') hh
    have a3 : ‖(ℓ ^ 2 - 2 * ρ * h ^ 3 * w) - (ℓ' ^ 2 - 2 * ρ * h' ^ 3 * w')‖ < 1 :=
      lt_of_le_of_lt (nle_sub' rℓ rℓ') hσ1
    have n : ‖2 * ρ * h ^ 3 * (w - w')‖ < 1 := by
      rw [key]
      exact nlt_sub' (nlt_sub' a1 a2) a3
    rw [norm_mul, norm_mul, norm_mul, norm_pow, u2, uρ, uh, one_pow, one_mul, one_mul,
      one_mul] at n
    exact n
  have hε1 : ε < 1 := by
    rw [hε]
    exact max_lt hh hw1
  -- `L - L'`
  have dL : L - L' = ℓ * (w - w') + w' * (ℓt * (h - h')) := by
    rw [eL, eL']
    linear_combination w' * eℓ
  have nL : ‖L - L'‖ ≤ ε := by
    rw [dL]
    exact nle_add (nm_le iℓ hwε) (nm_le iw' (nm_le iℓt hhε))
  -- the coefficient of `Δw` in the first equation is a unit
  have iML : ‖1 / 2 * (L + L') + 3 * T‖ ≤ 1 :=
    i_add (i_mul ihalf (i_add iL iL')) (i_mul i3 iT)
  obtain ⟨K, hK⟩ : ∃ K : C7,
      K = (1 / 2 * (L + L') + 3 * T) * ℓ - ρ * h ^ 3 * (w ^ 2 + w * w' + w' ^ 2) := ⟨_, rfl⟩
  have uK : ‖K‖ = 1 := by
    have eK : w * K + ρ * h ^ 3 * w ^ 3 =
        (L ^ 2 - 2 * ρ * h ^ 3 * w ^ 3) - 1 / 2 * L * (L - L') + 3 * T * L +
          ρ * h ^ 3 * w * (w - w') * (w' + 2 * w) := by
      rw [hK]
      linear_combination (-(1 / 2 * (L + L') + 3 * T)) * eL
    have c1 : ‖L ^ 2 - 2 * ρ * h ^ 3 * w ^ 3‖ < 1 := lt_of_le_of_lt rL hσ1
    have c2 : ‖1 / 2 * L * (L - L')‖ < 1 :=
      lt_of_le_of_lt (nm_le (i_mul ihalf iL) nL) hε1
    have c3 : ‖3 * T * L‖ < 1 := lt_of_le_of_lt (nm_le' (nm_le i3 sT) iL) hσ1
    have c4 : ‖ρ * h ^ 3 * w * (w - w') * (w' + 2 * w)‖ < 1 :=
      lt_of_le_of_lt
        (nm_le' (nm_le (i_mul (i_mul iρ (i_pow ih 3)) iw) hwε) (i_add iw' (i_mul i2 iw))) hε1
    have hlead : ‖-(ρ * h ^ 3 * w ^ 3)‖ = 1 := by
      rw [norm_neg, norm_mul, norm_mul, norm_pow, norm_pow, uρ, uh, uw, one_pow, one_mul,
        one_mul]
    have hsm : ‖w * K + ρ * h ^ 3 * w ^ 3‖ < ‖-(ρ * h ^ 3 * w ^ 3)‖ := by
      rw [hlead, eK]
      exact nlt_add (nlt_add (nlt_sub' c1 c2) c3) c4
    have e : w * K = -(ρ * h ^ 3 * w ^ 3) + (w * K + ρ * h ^ 3 * w ^ 3) := by ring
    have n : ‖w * K‖ = 1 := by rw [e, ultra_norm_add_of_lt hsm, hlead]
    rw [norm_mul, uw, one_mul] at n
    exact n
  -- the second equation: `Δh` is small
  obtain ⟨AL, hAL⟩ : ∃ AL : C7, AL = T * (L ^ 2 + L * L' + L' ^ 2) + 18 * T ^ 2 * (L + L') +
      135 * T ^ 3 + 6 * W * (L + L') + 96 * T * W := ⟨_, rfl⟩
  obtain ⟨AR, hAR⟩ : ∃ AR : C7, AR = 18 * L' ^ 2 * (T + T') +
      135 * L' * (T ^ 2 + T * T' + T' ^ 2) +
      405 * (T ^ 3 + T ^ 2 * T' + T * T' ^ 2 + T' ^ 3) + 96 * L' * W + 450 * W * (T + T') :=
    ⟨_, rfl⟩
  obtain ⟨AW, hAW⟩ : ∃ AW : C7, AW = 6 * L' ^ 2 + 96 * L' * T' + 450 * T' ^ 2 + 48 * (W + W') :=
    ⟨_, rfl⟩
  have D2 : cVal 2 L T W - cVal 2 L' T' W' =
      AL * (L - L') + (L' ^ 3 + AR) * (T - T') + AW * (W - W') := by
    rw [cVal_two, cVal_two, hAL, hAR, hAW]
    ring
  have nAL : ‖AL‖ ≤ σ := by
    rw [hAL]
    exact nle_add
      (nle_add
        (nle_add
          (nle_add (nm_le' sT (i_add (i_add (i_pow iL 2) (i_mul iL iL')) (i_pow iL' 2)))
            (nm_le' (nm_le i18 (pow_small iT sT 1)) (i_add iL iL')))
          (nm_le i135 (pow_small iT sT 2)))
        (nm_le' (nm_le i6 sW) (i_add iL iL')))
      (nm_le' (nm_le i96 sT) iW)
  have nAR : ‖AR‖ ≤ σ := by
    rw [hAR]
    exact nle_add
      (nle_add
        (nle_add
          (nle_add (nm_le (i_mul i18 (i_pow iL' 2)) (nle_add sT sT'))
            (nm_le (i_mul i135 iL')
              (nle_add (nle_add (pow_small iT sT 1) (nm_le iT sT')) (pow_small iT' sT' 1))))
          (nm_le i405
            (nle_add
              (nle_add (nle_add (pow_small iT sT 2) (nm_le (i_pow iT 2) sT'))
                (nm_le iT (pow_small iT' sT' 1)))
              (pow_small iT' sT' 2))))
        (nm_le (i_mul i96 iL') sW))
      (nm_le' (nm_le i450 sW) (i_add iT iT'))
  have uAT : ‖L' ^ 3 + AR‖ = 1 := by
    have hl : ‖L' ^ 3‖ = 1 := by rw [norm_pow, uL', one_pow]
    have hlt : ‖AR‖ < ‖L' ^ 3‖ := by
      rw [hl]
      exact lt_of_le_of_lt nAR hσ1
    rw [ultra_norm_add_of_lt hlt, hl]
  have iAW : ‖AW‖ ≤ 1 := by
    rw [hAW]
    exact i_add
      (i_add (i_add (i_mul i6 (i_pow iL' 2)) (i_mul (i_mul i96 iL') iT'))
        (i_mul i450 (i_pow iT' 2)))
      (i_mul i48 (i_add iW iW'))
  have nh : ‖h - h'‖ ≤ σ * ε := by
    have k2 : (L' ^ 3 + AR) * τ * (h - h') =
        -(AL * (L - L') + AW * (W - W') + (E2 - E2')) := by
      linear_combination e2 - e2' - D2 - (L' ^ 3 + AR) * eT
    have n : ‖(L' ^ 3 + AR) * τ * (h - h')‖ ≤ σ * ε := by
      rw [k2, norm_neg]
      refine nle_add (nle_add ?_ (nm_le iAW lW)) lE2
      rw [norm_mul]
      exact mul_le_mul nAL nL (norm_nonneg _) hσ0
    rw [norm_mul, norm_mul, uAT, uτ, one_mul, one_mul] at n
    exact n
  -- the first equation: `Δw` is small
  have iMT : ‖3 * L' + 15 / 2 * (T + T')‖ ≤ 1 :=
    i_add (i_mul i3 iL') (i_mul i152 (i_add iT iT'))
  obtain ⟨N, hN⟩ : ∃ N : C7, N = ρ * (h ^ 2 + h * h' + h' ^ 2) * w' ^ 3 -
      (1 / 2 * (L + L') + 3 * T) * w' * ℓt := ⟨_, rfl⟩
  have iN : ‖N‖ ≤ 1 := by
    rw [hN]
    exact i_sub (i_mul (i_mul iρ ihh) (i_pow iw' 3)) (i_mul (i_mul iML iw') iℓt)
  have D1 : cVal 1 L T W - cVal 1 L' T' W' =
      (1 / 2 * (L + L') + 3 * T) * (L - L') + (3 * L' + 15 / 2 * (T + T')) * (T - T') +
        3 * (W - W') := by
    rw [cVal_one, cVal_one]
    ring
  have nw : ‖w - w'‖ ≤ σ * ε := by
    have k1 : K * (w - w') = N * (h - h') - (3 * L' + 15 / 2 * (T + T')) * τ * (h - h') -
        3 * (W - W') - (E1 - E1') := by
      rw [hK, hN]
      linear_combination e1 - e1' - D1 - (1 / 2 * (L + L') + 3 * T) * dL -
        (3 * L' + 15 / 2 * (T + T')) * eT
    have n : ‖K * (w - w')‖ ≤ σ * ε := by
      rw [k1]
      exact nle_sub'
        (nle_sub' (nle_sub' (nm_le iN nh) (nm_le (i_mul iMT iτ) nh)) (nm_le i3 lW)) lE1
    rw [norm_mul, uK, one_mul] at n
    exact n
  -- the conclusion
  have hle : max ‖h - h'‖ ‖w - w'‖ ≤ σ * ε := max_le nh nw
  rw [← hε] at hle
  have hε00 : ε = 0 := by
    by_contra hne
    have hpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hne)
    have hm := mul_lt_self_of_lt_one hpos hσ1
    linarith
  rw [hε00] at hhε hwε
  exact ⟨sub_eq_zero.mp (norm_le_zero_iff.mp hhε), sub_eq_zero.mp (norm_le_zero_iff.mp hwε)⟩

/-! ## Lipschitz bounds for polynomials of the chart -/

theorem norm_pow_sub_pow_le {a b : C7} {ε : ℝ} (hε : 0 ≤ ε) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h : ‖a - b‖ ≤ ε) : ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ ε
  | 0 => by
    rw [pow_zero, pow_zero, sub_self, norm_zero]
    exact hε
  | n + 1 => by
    have e : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by ring
    rw [e]
    exact nle_add (nm_le (i_pow ha n) h) (nm_le' (norm_pow_sub_pow_le hε ha hb h n) hb)

theorem norm_evalMonAux_sub_le {w w' : ℕ → C7} {ε : ℝ} (hε : 0 ≤ ε) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hw' : ∀ i, ‖w' i‖ ≤ 1) (hd : ∀ i, ‖w i - w' i‖ ≤ ε) :
    ∀ (m : Mon) (i : ℕ), ‖evalMonAux w i m - evalMonAux w' i m‖ ≤ ε
  | [], i => by simpa [evalMonAux] using hε
  | e :: es, i => by
    rw [evalMonAux, evalMonAux]
    have k : w i ^ e * evalMonAux w (i + 1) es - w' i ^ e * evalMonAux w' (i + 1) es =
        w i ^ e * (evalMonAux w (i + 1) es - evalMonAux w' (i + 1) es) +
          (w i ^ e - w' i ^ e) * evalMonAux w' (i + 1) es := by ring
    rw [k]
    exact nle_add (nm_le (i_pow (hw i) e) (norm_evalMonAux_sub_le hε hw hw' hd es (i + 1)))
      (nm_le' (norm_pow_sub_pow_le hε (hw i) (hw' i) (hd i) e)
        (norm_evalMonAux_le_one hw' es (i + 1)))

/-- **Integral polynomials are Lipschitz** on the integral points. -/
theorem norm_eval_sub_le {w w' : ℕ → C7} {ε : ℝ} (hε : 0 ≤ ε) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hw' : ∀ i, ‖w' i‖ ≤ 1) (hd : ∀ i, ‖w i - w' i‖ ≤ ε) :
    ∀ p : QPoly, (p.all fun t => decide (¬ 7 ∣ t.2.den)) = true → ‖eval w p - eval w' p‖ ≤ ε
  | [], _ => by
    rw [eval_nil, eval_nil, sub_self, norm_zero]
    exact hε
  | (m, c) :: p, hp => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [eval_cons, eval_cons]
    have k : algebraMap ℚ C7 c * evalMon w m + eval w p -
        (algebraMap ℚ C7 c * evalMon w' m + eval w' p) =
        algebraMap ℚ C7 c * (evalMon w m - evalMon w' m) + (eval w p - eval w' p) := by ring
    rw [k]
    exact nle_add (nm_le (UTop.norm_coeff_le hp.1) (norm_evalMonAux_sub_le hε hw hw' hd m 0))
      (norm_eval_sub_le hε hw hw' hd p hp.2)

/-- **A polynomial all of whose terms contain `D`**: its Lipschitz constant is the size of
`D`. -/
theorem lipD {w w' : ℕ → C7} {p : QPoly} {ε σ : ℝ} (hε : 0 ≤ ε) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hw' : ∀ i, ‖w' i‖ ≤ 1) (hd : ∀ i, ‖w i - w' i‖ ≤ ε) (hp : intOK p = true)
    (hD : hasV 33 p = true) (s : ‖w 33‖ ≤ σ) (hdD : ‖w 33 - w' 33‖ ≤ σ * ε) :
    ‖eval w p - eval w' p‖ ≤ σ * ε := by
  have hσ0 : 0 ≤ σ := le_trans (norm_nonneg _) s
  have hp1 : intOK (lowerV 33 p) = true := by
    refine List.all_eq_true.mpr fun t ht => ?_
    have ht' : t ∈ p.map fun t => (t.1.set 33 (t.1.getD 33 0 - 1), t.2) := ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht'
    exact List.all_eq_true.mp hp u hu
  have e : eval w p - eval w' p = w 33 * (eval w (lowerV 33 p) - eval w' (lowerV 33 p)) +
      (w 33 - w' 33) * eval w' (lowerV 33 p) := by
    rw [eval_lowerV w 33 p hD, eval_lowerV w' 33 p hD]
    ring
  rw [e]
  refine nle_add ?_ (nm_le' hdD (norm_eval_int hw' _ hp1))
  rw [norm_mul]
  exact mul_le_mul s (norm_eval_sub_le hε hw hw' hd _ hp1) (norm_nonneg _) hσ0

/-- Two points of the chart: the differences of the coordinates. -/
theorem ptW_sub_le {h hi q b X Y0 D U V h' hi' q' X' Y0' D' U' V' : C7} {ε : ℝ} (hε : 0 ≤ ε)
    (d0 : ‖h - h'‖ ≤ ε) (d2 : ‖q - q'‖ ≤ ε) (d26 : ‖hi - hi'‖ ≤ ε) (d31 : ‖X - X'‖ ≤ ε)
    (d32 : ‖Y0 - Y0'‖ ≤ ε) (d33 : ‖D - D'‖ ≤ ε) (d34 : ‖U - U'‖ ≤ ε) (d35 : ‖V - V'‖ ≤ ε)
    (i : ℕ) : ‖ptW h hi q b X Y0 D U V i - ptW h' hi' q' b X' Y0' D' U' V' i‖ ≤ ε := by
  by_cases h0 : i = 0
  · rw [h0, pt0, pt0]
    exact d0
  by_cases h2 : i = 2
  · rw [h2, Wt22.pt2, Wt22.pt2]
    exact d2
  by_cases h26 : i = 26
  · rw [h26, pt26, pt26]
    exact d26
  by_cases h30 : i = 30
  · rw [h30, pt30, pt30, sub_self, norm_zero]
    exact hε
  by_cases h31 : i = 31
  · rw [h31, pt31, pt31]
    exact d31
  by_cases h32 : i = 32
  · rw [h32, pt32, pt32]
    exact d32
  by_cases h33 : i = 33
  · rw [h33, pt33, pt33]
    exact d33
  by_cases h34 : i = 34
  · rw [h34, pt34, pt34]
    exact d34
  by_cases h35 : i = 35
  · rw [h35, pt35, pt35]
    exact d35
  rw [pt_else h hi q b X Y0 D U V h0 h2 h26 h30 h31 h32 h33 h34 h35,
    pt_else h' hi' q' b X' Y0' D' U' V' h0 h2 h26 h30 h31 h32 h33 h34 h35, sub_self, norm_zero]
  exact hε

/-- An integral point of the chart. -/
theorem ptW_le_all {h hi q b X Y0 D U V : C7} (ih : ‖h‖ ≤ 1) (ihi : ‖hi‖ ≤ 1) (iq : ‖q‖ ≤ 1)
    (ib : ‖b‖ ≤ 1) (iX : ‖X‖ ≤ 1) (iY : ‖Y0‖ ≤ 1) (iD : ‖D‖ ≤ 1) (iU : ‖U‖ ≤ 1)
    (iV : ‖V‖ ≤ 1) (i : ℕ) : ‖ptW h hi q b X Y0 D U V i‖ ≤ 1 := by
  by_cases h34 : i = 34
  · rw [h34, pt34]
    exact iU
  by_cases h35 : i = 35
  · rw [h35, pt35]
    exact iV
  exact ptW_le ih ihi iq ib iX iY iD i h34 h35

end NahmDR.Iface22
