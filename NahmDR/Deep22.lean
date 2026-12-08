import NahmDR.Deep22Data
import NahmDR.Wt22

/-!
# Lemma 22.2 (deep nonsoft places): the weighted identities have no solution

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.3. Let
`L, T, W` and `E₂, E₃, E₄` be numbers of `ℂ₇` with

  `Cⱼ(L, T, W) + Eⱼ = 0`,  `j = 2, 3, 4`,

where `0 < ‖L‖ < 1`, `W ≠ 0`, `‖W‖ β = ‖L‖` with `β ≥ 7`, and where the errors have the size
of the weighted identities of Section 22.2: `‖Eⱼ‖ ≤ ‖W‖ m^{2j-1}` whenever `‖T‖, ‖L‖ ≤ m`,
`‖W‖ ≤ m²`, `m ≤ 1`. `deep_abs`: there are no such numbers (on the ramified boundary
`‖T‖² = ‖W‖` the bound for `E₄` must be a little better; it is a hypothesis).

The cases, with `x = ‖T‖`, `R = ‖L‖`, `y = ‖W‖`:
* `T_dom` (`R < x`, `y < x²`): `C₂/T⁴ = 405 + small`, and `405` is a unit.
* `W_dom` (`R² < y`, `x² < y`): `C₂/W² = 48 + small`.
* `L_dom` (`x ≤ R`, `y ≤ R²`): with `t = T/L`, `z = W/L²` the three `Pⱼ(t, z) = Cⱼ(1, t, z)`
  are small, so `t, z` are small (the ideal `(P₂, P₃, P₄)` is `(t, z)` modulo `7`); then
  `Pⱼ = t Aⱼ + z Bⱼ` and the errors are multiples of `z`, and the two equations
  `t A₂ + z(B₂ + ê₂) = 0`, `t A₃ + z(B₃ + ê₃) = 0` with `A₂, B₃ + ê₃` units and `A₃` small
  force `t = z = 0`, that is `W = 0`.
* `ramified` (`x² = y`, `R < x`): with `ℓ = L/T`, `Z = W/T² - 1` the Newton polygons of
  `Fⱼ = Cⱼ(ℓ, 1, 1 + Z)` give in turn: `Z` small; `max(‖ℓ‖, ‖Z‖)³ ≥ 1/7` (`F₃`); `‖Z‖ ≤ ‖ℓ‖`
  and `ρ = Z/ℓ ≡ 1` or `4` (`F₂`); `‖ℓ‖³ = 1/7` and `c₃ + κ(ρ)ℓ³` small of higher order (`F₃`);
  and then `F₄` has the leading term `ℓ⁴ Θ(ρ)/γ` with `Θ(ρ)` a unit, which the error cannot
  cancel.

All coefficient facts are the Boolean checks of `Deep22Data.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.Wt22

namespace NahmDR.Deep22

/-! ## Real numbers -/

theorem mul_lt_self_of_lt_one {a b : ℝ} (hb : 0 < b) (ha : a < 1) : a * b < b := by
  nlinarith [mul_pos hb (sub_pos.mpr ha)]

/-- `a < b` from `a² < b²`. -/
theorem lt_of_sq_lt {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hge
  have h1 : b ≤ a := not_lt.mp hge
  have h2 : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb h1 2
  exact absurd h (not_lt.mpr h2)

/-- `a ≤ b` from `a² ≤ b²`. -/
theorem le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt
  have h1 : b < a := not_le.mp hlt
  have h2 : b ^ 2 < a ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h1), mul_nonneg hb (sub_pos.mpr h1).le]
  exact absurd h (not_le.mpr h2)

/-- The size of a term of weight at least `N + 2` that contains `D`. -/
theorem prof_le {x R y m : ℝ} (hx0 : 0 ≤ x) (hxm : x ≤ m) (hR0 : 0 ≤ R) (hRm : R ≤ m)
    (hy0 : 0 ≤ y) (hym : y ≤ m ^ 2) (hm1 : m ≤ 1) {N n1 n2 n3 : ℕ} (h3 : 1 ≤ n3)
    (hw : N + 2 ≤ n1 + n2 + 2 * n3) : x ^ n1 * R ^ n2 * y ^ n3 ≤ y * m ^ N := by
  have hm0 : 0 ≤ m := le_trans hx0 hxm
  have h1 : x ^ n1 ≤ m ^ n1 := pow_le_pow_left₀ hx0 hxm n1
  have h2 : R ^ n2 ≤ m ^ n2 := pow_le_pow_left₀ hR0 hRm n2
  obtain ⟨k, hk⟩ : ∃ k, n3 = k + 1 := ⟨n3 - 1, by omega⟩
  have h4 : y ^ n3 ≤ y * (m ^ 2) ^ k := by
    rw [hk, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hym k) hy0
  have h5 : m ^ n1 * m ^ n2 * (m ^ 2) ^ k ≤ m ^ N := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    exact pow_le_pow_of_le_one hm0 hm1 (by omega)
  have h6 : x ^ n1 * R ^ n2 ≤ m ^ n1 * m ^ n2 :=
    mul_le_mul h1 h2 (pow_nonneg hR0 _) (pow_nonneg hm0 _)
  have h7 : x ^ n1 * R ^ n2 * y ^ n3 ≤ m ^ n1 * m ^ n2 * (y * (m ^ 2) ^ k) :=
    mul_le_mul h6 h4 (pow_nonneg hy0 _) (mul_nonneg (pow_nonneg hm0 _) (pow_nonneg hm0 _))
  have h8 : m ^ n1 * m ^ n2 * (y * (m ^ 2) ^ k) = y * (m ^ n1 * m ^ n2 * (m ^ 2) ^ k) := by ring
  rw [h8] at h7
  exact le_trans h7 (mul_le_mul_of_nonneg_left h5 hy0)

/-! ## Norms in `ℂ₇` -/

theorem i_add {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 := nle_add hx hy

theorem i_neg {x : C7} (hx : ‖x‖ ≤ 1) : ‖-x‖ ≤ 1 := by rwa [norm_neg]

theorem i_sub {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact i_add hx (i_neg hy)

theorem i_mul {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_one₀ hx (norm_nonneg _) hy

theorem i_pow {x : C7} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hx

theorem i_nat (n : ℕ) : ‖(n : C7)‖ ≤ 1 := norm_nat_le n

/-- A natural number prime to `7`, as a rational coefficient. -/
theorem unit_nat {n : ℕ} (hn : Nat.Coprime 7 n) : ‖(n : C7)‖ = 1 := C7.norm_natCast_eq_one hn

/-- A sum that vanishes cannot have a term larger than the rest. -/
theorem no_dom {a b : C7} (h : a + b = 0) (hlt : ‖b‖ < ‖a‖) : False := by
  have e : a = -b := eq_neg_of_add_eq_zero_left h
  rw [e, norm_neg] at hlt
  exact lt_irrefl _ hlt

/-- A coefficient with numerator divisible by `7^v`. -/
theorem norm_ratC_le {c : ℚ} (hc : ¬ 7 ∣ c.den) {v : ℕ} (h7 : (7 : ℤ) ^ v ∣ c.num) :
    ‖algebraMap ℚ C7 c‖ ≤ (7⁻¹ : ℝ) ^ v := by
  obtain ⟨k, hk⟩ := h7
  have hden : ‖((c.den : ℕ) : C7)‖ = 1 :=
    C7.norm_natCast_eq_one ((Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hc)
  rw [algebraMap_F, Rat.cast_def, norm_div, hden, div_one, hk, Int.cast_mul, norm_mul,
    Int.cast_pow, Int.cast_ofNat, norm_pow, C7.norm_seven]
  exact mul_le_of_le_one_right (by positivity) (norm_intC_le_one k)

/-! ## Classes of terms -/

/-- **The size of a polynomial whose terms lie in given classes.** -/
theorem norm_eval_cls {w : ℕ → C7} {μ M : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {L : List ℕ} (hnd : L.Nodup) (hL : ∀ i ∈ L, ‖w i‖ ≤ μ) {p : QPoly} (hint : intOK p = true)
    {cls : List (ℕ × ℕ)} (hcls : clsOK L cls p = true) (hM0 : 0 ≤ M)
    (hM : ∀ vd ∈ cls, (7⁻¹ : ℝ) ^ vd.1 * μ ^ vd.2 ≤ M) : ‖eval w p‖ ≤ M := by
  refine Top5.norm_eval_le_of_terms hM0 p fun t ht => ?_
  have h1 : decide (¬ 7 ∣ t.2.den) = true := List.all_eq_true.mp hint t ht
  have h2 : (cls.any fun vd => numDvd vd.1 t.2 && decide (vd.2 ≤ sdegL L t.1)) = true :=
    List.all_eq_true.mp hcls t ht
  rw [List.any_eq_true] at h2
  obtain ⟨vd, hvd, h3'⟩ := h2
  have h3 : (numDvd vd.1 t.2 && decide (vd.2 ≤ sdegL L t.1)) = true := h3'
  rw [Bool.and_eq_true] at h3
  have h4 : (7 : ℤ) ^ vd.1 ∣ t.2.num := of_decide_eq_true h3.1
  have hc : ‖algebraMap ℚ C7 t.2‖ ≤ (7⁻¹ : ℝ) ^ vd.1 := norm_ratC_le (of_decide_eq_true h1) h4
  have hd : vd.2 ≤ sdegL L t.1 := of_decide_eq_true h3.2
  have hm : ‖evalMon w t.1‖ ≤ μ ^ vd.2 :=
    (Trunc22.norm_evalMon_le_sdeg hw hμ0 L hnd hL t.1).trans (pow_le_pow_of_le_one hμ0 hμ1 hd)
  have h5 : (0 : ℝ) ≤ (7⁻¹ : ℝ) ^ vd.1 := by positivity
  exact le_trans (mul_le_mul hc hm (norm_nonneg _) h5) (hM vd hvd)

/-- A polynomial all of whose terms have positive degree in small variables is small. -/
theorem norm_eval_pos {w : ℕ → C7} {μ : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {L : List ℕ} (hnd : L.Nodup) (hL : ∀ i ∈ L, ‖w i‖ ≤ μ) {p : QPoly} (hint : intOK p = true)
    (hcls : clsOK L [(0, 1)] p = true) : ‖eval w p‖ ≤ μ := by
  refine norm_eval_cls hw hμ0 hμ1 hnd hL hint hcls hμ0 fun vd hvd => ?_
  rw [List.mem_singleton] at hvd
  rw [hvd]
  simp

theorem eval_subN (w : ℕ → C7) (p : QPoly) (c : ℕ) :
    eval w p = (c : C7) + eval w (subN p c) := by
  rw [subN, eval_normalize, eval_sub, eval_cCF]
  ring

/-- **A unit**: a constant prime to `7` plus terms of positive degree in small variables. -/
theorem unit_of_subN {w : ℕ → C7} {μ : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {L : List ℕ} (hnd : L.Nodup) (hL : ∀ i ∈ L, ‖w i‖ ≤ μ) {p : QPoly} {c : ℕ}
    (hc : Nat.Coprime 7 c) (hint : intOK (subN p c) = true)
    (hcls : clsOK L [(0, 1)] (subN p c) = true) : ‖eval w p‖ = 1 := by
  have h1 : ‖eval w (subN p c)‖ ≤ μ := norm_eval_pos hw hμ0 hμ1.le hnd hL hint hcls
  have hcn : ‖(c : C7)‖ = 1 := unit_nat hc
  have hlt : ‖eval w (subN p c)‖ < ‖(c : C7)‖ := by
    rw [hcn]
    exact lt_of_le_of_lt h1 hμ1
  rw [eval_subN w p c, ultra_norm_add_of_lt hlt, hcn]

/-! ## Points with two or three coordinates -/

/-- The point `(a, b)`. -/
def pt2 (a b : C7) (i : ℕ) : C7 := if i = 0 then a else if i = 1 then b else 0

theorem pt2_0 (a b : C7) : pt2 a b 0 = a := by simp [pt2]

theorem pt2_1 (a b : C7) : pt2 a b 1 = b := by simp [pt2]

theorem pt2_le {a b : C7} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (i : ℕ) : ‖pt2 a b i‖ ≤ 1 := by
  unfold pt2
  by_cases h0 : i = 0
  · rw [if_pos h0]
    exact ha
  · rw [if_neg h0]
    by_cases h1 : i = 1
    · rw [if_pos h1]
      exact hb
    · rw [if_neg h1, norm_zero]
      exact zero_le_one

theorem pt2_small {a b : C7} {μ : ℝ} (ha : ‖a‖ ≤ μ) (hb : ‖b‖ ≤ μ) :
    ∀ i ∈ [0, 1], ‖pt2 a b i‖ ≤ μ := by
  intro i hi
  have hc : i = 0 ∨ i = 1 := by simpa using hi
  rcases hc with h | h
  · rw [h, pt2_0]
    exact ha
  · rw [h, pt2_1]
    exact hb

/-- The point `(a, b, c)`. -/
def pt3 (a b c : C7) (i : ℕ) : C7 :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else 0

theorem pt3_0 (a b c : C7) : pt3 a b c 0 = a := by simp [pt3]

theorem pt3_1 (a b c : C7) : pt3 a b c 1 = b := by simp [pt3]

theorem pt3_2 (a b c : C7) : pt3 a b c 2 = c := by simp [pt3]

theorem pt3_le {a b c : C7} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (i : ℕ) :
    ‖pt3 a b c i‖ ≤ 1 := by
  unfold pt3
  by_cases h0 : i = 0
  · rw [if_pos h0]
    exact ha
  · rw [if_neg h0]
    by_cases h1 : i = 1
    · rw [if_pos h1]
      exact hb
    · rw [if_neg h1]
      by_cases h2 : i = 2
      · rw [if_pos h2]
        exact hc
      · rw [if_neg h2, norm_zero]
        exact zero_le_one

theorem pt3_small {a b c : C7} {μ : ℝ} (ha : ‖a‖ ≤ μ) (hb : ‖b‖ ≤ μ) (hc : ‖c‖ ≤ μ) :
    ∀ i ∈ [0, 1, 2], ‖pt3 a b c i‖ ≤ μ := by
  intro i hi
  have hcs : i = 0 ∨ i = 1 ∨ i = 2 := by simpa using hi
  rcases hcs with h | h | h
  · rw [h, pt3_0]
    exact ha
  · rw [h, pt3_1]
    exact hb
  · rw [h, pt3_2]
    exact hc

/-! ## The forms -/

theorem tab_wt {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) {t : ℚ × ℕ × ℕ × ℕ} (ht : t ∈ cTab j) :
    t.2.1 + t.2.2.1 + 2 * t.2.2.2 = 2 * j :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp tabChk_ok j hj) t ht)

/-- **`Cⱼ` is weighted homogeneous** of weight `2j`. -/
theorem cVal_scale {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) (c L T W : C7) :
    cVal j (c * L) (c * T) (c ^ 2 * W) = c ^ (2 * j) * cVal j L T W := by
  unfold cVal
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have h := tab_wt hj ht
  have e : c ^ (2 * j) = c ^ t.2.1 * c ^ t.2.2.1 * (c ^ 2) ^ t.2.2.2 := by
    rw [← pow_mul, ← pow_add, ← pow_add, h]
  beta_reduce
  rw [mul_pow, mul_pow, mul_pow, e]
  ring

/-- `C₂`. -/
theorem cVal_two (L T W : C7) :
    cVal 2 L T W = L ^ 3 * T + 18 * L ^ 2 * T ^ 2 + 135 * L * T ^ 3 + 405 * T ^ 4 +
      6 * L ^ 2 * W + 96 * L * T * W + 450 * T ^ 2 * W + 48 * W ^ 2 := by
  have e : cTab 2 = [(1, 3, 1, 0), (18, 2, 2, 0), (135, 1, 3, 0), (405, 0, 4, 0), (6, 2, 0, 1),
      (96, 1, 1, 1), (450, 0, 2, 1), (48, 0, 0, 2)] := rfl
  unfold cVal
  rw [e]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eval_F0 (ℓ ζ : C7) : eval (pt2 ℓ ζ) F0 = cVal 2 ℓ 1 ζ := by
  rw [F0, eval_formOf]
  simp only [xC, eval_var, eval_cCF, pt2_0, pt2_1, Nat.cast_one]

theorem eval_Pj (j : ℕ) (t z : C7) : eval (pt2 t z) (Pj j) = cVal j 1 t z := by
  rw [Pj, eval_formOf]
  simp only [xC, eval_var, eval_cCF, pt2_0, pt2_1, Nat.cast_one]

theorem eval_Fz (j : ℕ) (ℓ Z : C7) : eval (pt2 ℓ Z) (Fz j) = cVal j ℓ 1 (1 + Z) := by
  rw [Fz, eval_formOf]
  simp only [xC, eval_var, eval_cCF, eval_add, pt2_0, pt2_1, Nat.cast_one]

theorem eval_Fr (j : ℕ) (ℓ ρ : C7) : eval (pt2 ℓ ρ) (Fr j) = cVal j ℓ 1 (1 + ρ * ℓ) := by
  rw [Fr, eval_formOf]
  simp only [xC, eval_var, eval_cCF, eval_add, eval_mul, pt2_0, pt2_1, Nat.cast_one]

theorem eval_Gw (a g c : C7) :
    eval (pt3 a g c) Gw = 48 + 6 * a + 96 * g + 450 * c + a * g + 18 * (g * g) +
      135 * (g * c) + 405 * (c * c) := by
  simp only [Gw, xC, eval_add, eval_mul, eval_smul, eval_var, eval_cCF, algebraMap_F, pt3_0,
    pt3_1, pt3_2] <;> push_cast <;> ring

/-! ## `T` dominates -/

/-- `C₂(ℓ, 1, ζ)` is a unit for small `ℓ, ζ`. -/
theorem unit_F0 {ℓ ζ : C7} (hℓ : ‖ℓ‖ < 1) (hζ : ‖ζ‖ < 1) : ‖cVal 2 ℓ 1 ζ‖ = 1 := by
  have h := chkT_ok
  unfold chkT at h
  rw [Bool.and_eq_true] at h
  rw [← eval_F0]
  exact unit_of_subN (μ := max ‖ℓ‖ ‖ζ‖) (pt2_le hℓ.le hζ.le)
    (le_trans (norm_nonneg _) (le_max_left _ _)) (max_lt hℓ hζ) (by decide)
    (pt2_small (le_max_left _ _) (le_max_right _ _)) (by decide) h.1 h.2

/-- **`T` dominates**: impossible. -/
theorem T_dom {L T W E : C7} (h : cVal 2 L T W + E = 0) (hT : T ≠ 0) (hL : ‖L‖ < ‖T‖)
    (hW : ‖W‖ < ‖T‖ ^ 2) (hE : ‖E‖ < ‖T‖ ^ 4) : False := by
  have hT0 : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hℓ : ‖L / T‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one hT0).mpr hL
  have hζ : ‖W / T ^ 2‖ < 1 := by
    rw [norm_div, norm_pow]
    exact (div_lt_one (pow_pos hT0 2)).mpr hW
  have hs := cVal_scale (j := 2) (by decide) T (L / T) 1 (W / T ^ 2)
  have e1 : T * (L / T) = L := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ L hT]
  have e2 : T ^ 2 * (W / T ^ 2) = W := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ W (pow_ne_zero 2 hT)]
  rw [e1, e2, mul_one, show (2 * 2 : ℕ) = 4 from rfl] at hs
  have hn : ‖cVal 2 L T W‖ = ‖T‖ ^ 4 := by
    rw [hs, norm_mul, norm_pow, unit_F0 hℓ hζ, mul_one]
  exact no_dom h (by rw [hn]; exact hE)

/-! ## `W` dominates -/

/-- **`W` dominates**: impossible. -/
theorem W_dom {L T W E : C7} (h : cVal 2 L T W + E = 0) (hW : W ≠ 0) (hL : ‖L‖ ^ 2 < ‖W‖)
    (hT : ‖T‖ ^ 2 < ‖W‖) (hE : ‖E‖ < ‖W‖ ^ 2) : False := by
  have hW0 : 0 < ‖W‖ := norm_pos_iff.mpr hW
  have ha : ‖L ^ 2 / W‖ < 1 := by
    rw [norm_div, norm_pow]
    exact (div_lt_one hW0).mpr hL
  have hc : ‖T ^ 2 / W‖ < 1 := by
    rw [norm_div, norm_pow]
    exact (div_lt_one hW0).mpr hT
  have hg : ‖L * T / W‖ < 1 := by
    have e : (L * T / W) ^ 2 = L ^ 2 / W * (T ^ 2 / W) := by
      field_simp <;> ring
    have h1 : ‖L * T / W‖ ^ 2 < 1 := by
      rw [← norm_pow, e, norm_mul]
      have h0 := mul_le_mul_of_nonneg_left hc.le (norm_nonneg (L ^ 2 / W))
      rw [mul_one] at h0
      exact lt_of_le_of_lt h0 ha
    by_contra hge
    exact absurd h1 (not_lt.mpr (one_le_pow₀ (not_lt.mp hge)))
  have hk := chkW_ok
  unfold chkW at hk
  rw [Bool.and_eq_true] at hk
  have hu : ‖eval (pt3 (L ^ 2 / W) (L * T / W) (T ^ 2 / W)) Gw‖ = 1 :=
    unit_of_subN (μ := max (max ‖L ^ 2 / W‖ ‖L * T / W‖) ‖T ^ 2 / W‖)
      (pt3_le ha.le hg.le hc.le)
      (le_trans (norm_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _)))
      (max_lt (max_lt ha hg) hc) (by decide)
      (pt3_small (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
      (by decide) hk.1 hk.2
  have e : cVal 2 L T W = W ^ 2 * eval (pt3 (L ^ 2 / W) (L * T / W) (T ^ 2 / W)) Gw := by
    rw [cVal_two, eval_Gw]
    field_simp <;> ring
  have hn : ‖cVal 2 L T W‖ = ‖W‖ ^ 2 := by
    rw [e, norm_mul, norm_pow, hu, mul_one]
  exact no_dom h (by rw [hn]; exact hE)

/-! ## `L` dominates -/

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- A polynomial is the sum of the terms that satisfy a condition and of the other terms. -/
theorem eval_filter_add (w : ℕ → R) (f : Mon × ℚ → Bool) :
    ∀ p : QPoly, eval w p = eval w (p.filter f) + eval w (p.filter fun t => !f t)
  | [] => by simp
  | (m, c) :: p => by
    have ih := eval_filter_add w f p
    by_cases h : f (m, c) = true
    · have e1 : ((m, c) :: p).filter f = (m, c) :: p.filter f := by simp [h]
      have e2 : ((m, c) :: p).filter (fun t => !f t) = p.filter fun t => !f t := by simp [h]
      rw [e1, e2, eval_cons, eval_cons, ih]
      ring
    · have e1 : ((m, c) :: p).filter f = p.filter f := by simp [h]
      have e2 : ((m, c) :: p).filter (fun t => !f t) = (m, c) :: p.filter fun t => !f t := by
        simp [h]
      rw [e1, e2, eval_cons, eval_cons, ih]
      ring

/-- **Dividing by a variable** that every term contains. -/
theorem eval_lowerV (w : ℕ → R) (i : ℕ) (p : QPoly) (h : hasV i p = true) :
    eval w p = w i * eval w (lowerV i p) := by
  rw [lowerV, eval_eq_sum, eval_eq_sum, List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨m, c⟩ := t
  have hm : m.getD i 0 ≠ 0 := of_decide_eq_true (List.all_eq_true.mp h (m, c) ht)
  have hlen : i < m.length := by
    by_contra hge
    exact hm (Cen22.getD_of_length_le m i (by omega))
  simp only [Function.comp_apply]
  have k1 := evalMon_extract w m i
  have k2 := evalMon_extract w (m.set i (m.getD i 0 - 1)) i
  rw [Wt22.getD_set_eq m i _ hlen, Wt22.set_set0] at k2
  rw [k1, k2]
  have e : w i ^ m.getD i 0 = w i * w i ^ (m.getD i 0 - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [e]
  ring

/-- `p = x₀ · (p|_{x₁ = 0}/x₀) + x₁ · ((p - p|_{x₁ = 0})/x₁)`. -/
theorem eval_split (w : ℕ → R) (p : QPoly) (h0 : hasV 0 (noV 1 p) = true)
    (h1 : hasV 1 (withV 1 p) = true) :
    eval w p = w 0 * eval w (lowerV 0 (noV 1 p)) + w 1 * eval w (lowerV 1 (withV 1 p)) := by
  have e : eval w p = eval w (withV 1 p) + eval w (noV 1 p) :=
    eval_filter_add w (fun t => decide (t.1.getD 1 0 ≠ 0)) p
  rw [e, eval_lowerV w 1 (withV 1 p) h1, eval_lowerV w 0 (noV 1 p) h0]
  ring

end Alg

/-- A small step of a derivation, with no units. -/
theorem small_step {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) {S gs : List QPoly} {r : QPoly}
    (hS : ∀ s ∈ S, ‖eval w s‖ < 1) (h : stepOK nvC S [] (smallStep gs r) = true) :
    ‖eval w r‖ < 1 := by
  have h1 := Deriv7.step_sound nvC hw hS (U := []) (fun u hu => by simp at hu) h
  have e : (smallStep gs r).isUnit = false := rfl
  rw [e, if_neg Bool.false_ne_true] at h1
  exact h1

theorem solve_scaled {c x e : C7} (hc : c ≠ 0) (h : c * x + e = 0) : x = -(e / c) := by
  have h1 : c * x = -e := eq_neg_of_add_eq_zero_left h
  rw [← neg_div, eq_div_iff hc, mul_comm]
  exact h1

/-- `Cⱼ(L, T, W) = L^{2j} Cⱼ(1, T/L, W/L²)`. -/
theorem cVal_scaleL {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) {L T W : C7} (hL : L ≠ 0) :
    cVal j L T W = L ^ (2 * j) * cVal j 1 (T / L) (W / L ^ 2) := by
  have hs := cVal_scale hj L 1 (T / L) (W / L ^ 2)
  have e1 : L * (T / L) = T := by rw [← mul_div_assoc, mul_div_cancel_left₀ T hL]
  have e2 : L ^ 2 * (W / L ^ 2) = W := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ W (pow_ne_zero 2 hL)]
  rw [mul_one, e1, e2] at hs
  exact hs

/-- `Cⱼ(L, T, W) = T^{2j} Cⱼ(L/T, 1, W/T²)`. -/
theorem cVal_scaleT {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) {L T W : C7} (hT : T ≠ 0) :
    cVal j L T W = T ^ (2 * j) * cVal j (L / T) 1 (W / T ^ 2) := by
  have hs := cVal_scale hj T (L / T) 1 (W / T ^ 2)
  have e1 : T * (L / T) = L := by rw [← mul_div_assoc, mul_div_cancel_left₀ L hT]
  have e2 : T ^ 2 * (W / T ^ 2) = W := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ W (pow_ne_zero 2 hT)]
  rw [mul_one, e1, e2] at hs
  exact hs

/-- The value of a scaled form: `Cⱼ(…) = -Eⱼ/c^{2j}`, of norm `‖Eⱼ‖/‖c‖^{2j}`. -/
theorem scaled_val {c x V E : C7} {n : ℕ} (hc : c ≠ 0) (hV : V = c ^ n * x) (h : V + E = 0) :
    x = -(E / c ^ n) ∧ ‖x‖ = ‖E‖ / ‖c‖ ^ n := by
  rw [hV] at h
  have e := solve_scaled (pow_ne_zero n hc) h
  refine ⟨e, ?_⟩
  rw [e, norm_neg, norm_div, norm_pow]

/-- **`L` dominates**: impossible. -/
theorem L_dom {L T W E2 E3 E4 : C7} (h2 : cVal 2 L T W + E2 = 0) (h3 : cVal 3 L T W + E3 = 0)
    (h4 : cVal 4 L T W + E4 = 0) (hL : L ≠ 0) (hW : W ≠ 0) (hT : ‖T‖ ≤ ‖L‖)
    (hWL : ‖W‖ ≤ ‖L‖ ^ 2) (e2 : ‖E2‖ < ‖W‖ * ‖L‖ ^ 2) (e3 : ‖E3‖ < ‖W‖ * ‖L‖ ^ 4)
    (e4 : ‖E4‖ < ‖L‖ ^ 8) : False := by
  have hL0 : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hW0 : 0 < ‖W‖ := norm_pos_iff.mpr hW
  obtain ⟨t, ht⟩ : ∃ t : C7, t = T / L := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : C7, z = W / L ^ 2 := ⟨_, rfl⟩
  have it : ‖t‖ ≤ 1 := by
    rw [ht, norm_div]
    exact (div_le_one hL0).mpr hT
  have iz : ‖z‖ ≤ 1 := by
    rw [hz, norm_div, norm_pow]
    exact (div_le_one (pow_pos hL0 2)).mpr hWL
  -- the scaled equations
  have s2 := cVal_scaleL (j := 2) (by decide) (T := T) (W := W) hL
  have s3 := cVal_scaleL (j := 3) (by decide) (T := T) (W := W) hL
  have s4 := cVal_scaleL (j := 4) (by decide) (T := T) (W := W) hL
  rw [← ht, ← hz] at s2 s3 s4
  obtain ⟨q2, n2⟩ := scaled_val hL s2 h2
  obtain ⟨q3, n3⟩ := scaled_val hL s3 h3
  obtain ⟨q4, n4⟩ := scaled_val hL s4 h4
  have b2 : ‖E2‖ < ‖L‖ ^ (2 * 2) := by
    have h := mul_le_mul_of_nonneg_right hWL (pow_nonneg hL0.le 2)
    have e : ‖L‖ ^ 2 * ‖L‖ ^ 2 = ‖L‖ ^ (2 * 2) := by ring
    rw [e] at h
    exact lt_of_lt_of_le e2 h
  have b3 : ‖E3‖ < ‖L‖ ^ (2 * 3) := by
    have h := mul_le_mul_of_nonneg_right hWL (pow_nonneg hL0.le 4)
    have e : ‖L‖ ^ 2 * ‖L‖ ^ 4 = ‖L‖ ^ (2 * 3) := by ring
    rw [e] at h
    exact lt_of_lt_of_le e3 h
  have b4 : ‖E4‖ < ‖L‖ ^ (2 * 4) := by
    have e : ‖L‖ ^ 8 = ‖L‖ ^ (2 * 4) := by ring
    rw [← e]
    exact e4
  have m2 : ‖cVal 2 1 t z‖ < 1 := by
    rw [n2]
    exact (div_lt_one (pow_pos hL0 _)).mpr b2
  have m3 : ‖cVal 3 1 t z‖ < 1 := by
    rw [n3]
    exact (div_lt_one (pow_pos hL0 _)).mpr b3
  have m4 : ‖cVal 4 1 t z‖ < 1 := by
    rw [n4]
    exact (div_lt_one (pow_pos hL0 _)).mpr b4
  -- the point `(t, z)` and the ideal
  obtain ⟨w, hw⟩ : ∃ w : ℕ → C7, w = pt2 t z := ⟨_, rfl⟩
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
  have st : ‖t‖ < 1 := by
    have h := small_step iw hS hI.1
    rwa [xC, eval_var, w0] at h
  have sz : ‖z‖ < 1 := by
    have h := small_step iw hS hI.2
    rwa [xC, eval_var, w1] at h
  -- the linear system at the origin
  have hLk := chkL_ok
  simp only [chkL, Bool.and_eq_true] at hLk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩, l7⟩, l8⟩, l9⟩, l10⟩, l11⟩ := hLk
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = max ‖t‖ ‖z‖ := ⟨_, rfl⟩
  have hμ0 : 0 ≤ μ := by
    rw [hμ]
    exact le_trans (norm_nonneg _) (le_max_left _ _)
  have hμ1 : μ < 1 := by
    rw [hμ]
    exact max_lt st sz
  have hsm : ∀ i ∈ [0, 1], ‖w i‖ ≤ μ := by
    rw [hw, hμ]
    exact pt2_small (le_max_left _ _) (le_max_right _ _)
  have hnd : ([0, 1] : List ℕ).Nodup := by decide
  have d2 : eval w (Pj 2) = w 0 * eval w (PA 2) + w 1 * eval w (PB 2) :=
    eval_split w (Pj 2) l1 l2
  have d3 : eval w (Pj 3) = w 0 * eval w (PA 3) + w 1 * eval w (PB 3) :=
    eval_split w (Pj 3) l3 l4
  obtain ⟨a2, ha2⟩ : ∃ a2 : C7, a2 = eval w (PA 2) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : C7, c2 = eval w (PB 2) := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a3 : C7, a3 = eval w (PA 3) := ⟨_, rfl⟩
  obtain ⟨c3', hc3⟩ : ∃ c3' : C7, c3' = eval w (PB 3) := ⟨_, rfl⟩
  rw [← ha2, ← hc2, w0, w1, v2, q2] at d2
  rw [← ha3, ← hc3, w0, w1, v3, q3] at d3
  have ua2 : ‖a2‖ = 1 := by
    rw [ha2]
    exact unit_of_subN iw hμ0 hμ1 hnd hsm (by decide) l5 l6
  have ic2 : ‖c2‖ ≤ 1 := by
    rw [hc2]
    exact norm_eval_int iw (PB 2) l7
  have sa3 : ‖a3‖ ≤ μ := by
    rw [ha3]
    exact norm_eval_pos iw hμ0 hμ1.le hnd hsm l8 l9
  have uc3 : ‖c3'‖ = 1 := by
    rw [hc3]
    exact unit_of_subN iw hμ0 hμ1 hnd hsm (by decide) l10 l11
  -- the errors are multiples of `z`
  have hWL0 : W * L ^ 2 ≠ 0 := mul_ne_zero hW (pow_ne_zero 2 hL)
  have hWL4 : W * L ^ 4 ≠ 0 := mul_ne_zero hW (pow_ne_zero 4 hL)
  have ez2 : z * (E2 / (W * L ^ 2)) = E2 / L ^ (2 * 2) := by
    rw [hz]
    field_simp <;> ring
  have ez3 : z * (E3 / (W * L ^ 4)) = E3 / L ^ (2 * 3) := by
    rw [hz]
    field_simp <;> ring
  have se2 : ‖E2 / (W * L ^ 2)‖ < 1 := by
    rw [norm_div, norm_mul, norm_pow]
    exact (div_lt_one (mul_pos hW0 (pow_pos hL0 2))).mpr e2
  have se3 : ‖E3 / (W * L ^ 4)‖ < 1 := by
    rw [norm_div, norm_mul, norm_pow]
    exact (div_lt_one (mul_pos hW0 (pow_pos hL0 4))).mpr e3
  have k2 : t * a2 + z * (c2 + E2 / (W * L ^ 2)) = 0 := by
    linear_combination ez2 - d2
  have k3 : t * a3 + z * (c3' + E3 / (W * L ^ 4)) = 0 := by
    linear_combination ez3 - d3
  have nt : ‖t‖ ≤ ‖z‖ := by
    have h := eq_neg_of_add_eq_zero_left k2
    have hn : ‖t * a2‖ = ‖z * (c2 + E2 / (W * L ^ 2))‖ := by rw [h, norm_neg]
    rw [norm_mul, norm_mul, ua2, mul_one] at hn
    rw [hn]
    exact mul_le_of_le_one_right (norm_nonneg _) (i_add ic2 se2.le)
  have nz : ‖z‖ ≤ μ * ‖t‖ := by
    have h := eq_neg_of_add_eq_zero_left k3
    have hn : ‖t * a3‖ = ‖z * (c3' + E3 / (W * L ^ 4))‖ := by rw [h, norm_neg]
    have hlt : ‖E3 / (W * L ^ 4)‖ < ‖c3'‖ := by
      rw [uc3]
      exact se3
    have hu : ‖c3' + E3 / (W * L ^ 4)‖ = 1 := by
      rw [ultra_norm_add_of_lt hlt, uc3]
    rw [norm_mul, norm_mul, hu, mul_one] at hn
    rw [← hn, mul_comm]
    exact mul_le_mul_of_nonneg_right sa3 (norm_nonneg _)
  have ht0 : ‖t‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖t‖ := lt_of_le_of_ne (norm_nonneg t) (Ne.symm hne)
    have h := mul_lt_self_of_lt_one hpos hμ1
    linarith
  have hz0 : z = 0 := by
    rw [ht0, mul_zero] at nz
    exact norm_le_zero_iff.mp nz
  have eW : L ^ 2 * z = W := by
    rw [hz, ← mul_div_assoc, mul_div_cancel_left₀ W (pow_ne_zero 2 hL)]
  rw [hz0, mul_zero] at eW
  exact hW eW.symm

/-! ## The ramified boundary: tools -/

theorem nlt_sub' {x y : C7} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x - y‖ < r := by
  rw [sub_eq_add_neg]
  exact nlt_add hx (by rwa [norm_neg])

theorem nle_sub' {x y : C7} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact nle_add hx (by rwa [norm_neg])

/-- A multiple of an integral number. -/
theorem norm_mul_le_of_int {u x : C7} (hu : ‖u‖ ≤ 1) : ‖u * x‖ ≤ ‖x‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hu

theorem norm_mul_le_of_int' {u x : C7} (hu : ‖u‖ ≤ 1) : ‖x * u‖ ≤ ‖x‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hu

theorem u48 : ‖(48 : C7)‖ = 1 := by simpa using unit_nat (n := 48) (by decide)

theorem i24 : ‖(24 : C7)‖ ≤ 1 := by simpa using i_nat 24

theorem i96 : ‖(96 : C7)‖ ≤ 1 := by simpa using i_nat 96

theorem i4 : ‖(4 : C7)‖ ≤ 1 := by simpa using i_nat 4

theorem c3_eq : (c3 : C7) = 7 * (gam : C7) := by
  unfold c3 gam
  push_cast
  ring

theorem norm_gam : ‖(gam : C7)‖ = 1 := by
  have e : (gam : C7) = ((45189 : ℕ) : C7) / ((2 : ℕ) : C7) := by
    unfold gam
    norm_num
  rw [e, norm_div, unit_nat (n := 45189) (by decide), unit_nat (n := 2) (by decide), div_one]

theorem norm_c3 : ‖(c3 : C7)‖ = 7⁻¹ := by
  rw [c3_eq, norm_mul, C7.norm_seven, norm_gam, mul_one]

section Alg2

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem eval_of_isZero (w : ℕ → R) {p q : QPoly} (h : isZero (sub p q) = true) :
    eval w p = eval w q := by
  have h1 : normalize (sub p q) = [] := of_decide_eq_true h
  have h2 : eval w (normalize (sub p q)) = 0 := by rw [h1, eval_nil]
  rw [eval_normalize, eval_sub] at h2
  exact sub_eq_zero.mp h2

theorem hval6 (x : R) (g : ℕ → R) :
    TData.hval x ((List.range 6).map g) =
      g 0 + x * g 1 + x ^ 2 * g 2 + x ^ 3 * g 3 + x ^ 4 * g 4 + x ^ 5 * g 5 := by
  rw [hval_map_range]
  simp [Finset.sum_range_succ] <;> ring

theorem hval7 (x : R) (g : ℕ → R) :
    TData.hval x ((List.range 7).map g) =
      g 0 + x * g 1 + x ^ 2 * g 2 + x ^ 3 * g 3 + x ^ 4 * g 4 + x ^ 5 * g 5 + x ^ 6 * g 6 := by
  rw [hval_map_range]
  simp [Finset.sum_range_succ] <;> ring

end Alg2

/-- A polynomial with all coefficients divisible by `7`. -/
theorem norm_eval_div7 {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) {p : QPoly} (hint : intOK p = true)
    (hcls : clsOK [] [(1, 0)] p = true) : ‖eval w p‖ ≤ 7⁻¹ := by
  refine norm_eval_cls (μ := 1) hw zero_le_one le_rfl List.nodup_nil (fun i hi => by simp at hi)
    hint hcls (by norm_num) fun vd hvd => ?_
  rw [List.mem_singleton] at hvd
  rw [hvd]
  show (7⁻¹ : ℝ) ^ 1 * 1 ^ 0 ≤ 7⁻¹
  exact le_of_eq (by rw [pow_one, pow_zero, mul_one])

/-- A polynomial with all coefficients divisible by `49`. -/
theorem norm_eval_div49 {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) {p : QPoly} (hint : intOK p = true)
    (hcls : clsOK [] [(2, 0)] p = true) : ‖eval w p‖ ≤ 7⁻¹ * 7⁻¹ := by
  refine norm_eval_cls (μ := 1) hw zero_le_one le_rfl List.nodup_nil (fun i hi => by simp at hi)
    hint hcls (by norm_num) fun vd hvd => ?_
  rw [List.mem_singleton] at hvd
  rw [hvd]
  show (7⁻¹ : ℝ) ^ 2 * 1 ^ 0 ≤ 7⁻¹ * 7⁻¹
  exact le_of_eq (by rw [pow_zero, mul_one, sq])

/-- **The value at a point with `ρ ≡ r`** of a polynomial with `p(·, r) ≡ c (mod 7)`. -/
theorem res_at {p : QPoly} {r c : ℕ} (hint : intOK p = true) (hchk : resAt r c p = true)
    {a ρ : C7} (ha : ‖a‖ ≤ 1) (hρ : ‖ρ - (r : C7)‖ < 1) :
    ‖eval (pt2 a ρ) p - (c : C7)‖ < 1 := by
  have iρ : ‖ρ‖ ≤ 1 := Cen22.int_of_cong hρ
  have ir : ‖(r : C7)‖ ≤ 1 := i_nat r
  have h1 : ‖eval (pt2 a ρ) p - eval (pt2 a (r : C7)) p‖ < 1 := by
    refine UCensus.norm_eval_sub_lt (pt2_le ha iρ) (pt2_le ha ir) (fun i => ?_) p hint
    unfold pt2
    by_cases h0 : i = 0
    · rw [if_pos h0, if_pos h0, sub_self, norm_zero]
      exact zero_lt_one
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : i = 1
      · rw [if_pos h1, if_pos h1]
        exact hρ
      · rw [if_neg h1, if_neg h1, sub_self, norm_zero]
        exact zero_lt_one
  have e : Function.update (pt2 a (r : C7)) 1 (r : C7) = pt2 a (r : C7) := by
    have h := Function.update_eq_self (1 : ℕ) (pt2 a (r : C7))
    rwa [pt2_1] at h
  have h2 : eval (pt2 a (r : C7)) (substVar 1 (cC r) p) = eval (pt2 a (r : C7)) p := by
    rw [eval_substVar, eval_cCF, e]
  have h3 : ‖eval (pt2 a (r : C7)) (normalize (sub (substVar 1 (cC r) p) (cC c)))‖ < 1 :=
    norm_eval_small (pt2_le ha ir) _ hchk
  rw [eval_normalize, eval_sub, eval_cCF, h2] at h3
  have e2 : eval (pt2 a ρ) p - (c : C7) =
      (eval (pt2 a ρ) p - eval (pt2 a (r : C7)) p) + (eval (pt2 a (r : C7)) p - (c : C7)) := by
    ring
  rw [e2]
  exact nlt_add h1 h3

/-- A unit at a point with `ρ ≡ r`. -/
theorem unit_at {p : QPoly} {r c : ℕ} (hc : Nat.Coprime 7 c) (hint : intOK p = true)
    (hchk : resAt r c p = true) {a ρ : C7} (ha : ‖a‖ ≤ 1) (hρ : ‖ρ - (r : C7)‖ < 1) :
    ‖eval (pt2 a ρ) p‖ = 1 := by
  have h := res_at hint hchk ha hρ
  have e : eval (pt2 a ρ) p = (c : C7) + (eval (pt2 a ρ) p - (c : C7)) := by ring
  have hlt : ‖eval (pt2 a ρ) p - (c : C7)‖ < ‖(c : C7)‖ := by
    rw [unit_nat hc]
    exact h
  rw [e, ultra_norm_add_of_lt hlt, unit_nat hc]

/-! ## The ramified boundary -/

/-- **The ramified boundary** `‖T‖² = ‖W‖`: with `ℓ = L/T`, `Z = W/T² - 1` and the errors
`eⱼ = Eⱼ/T^{2j}`, the three equations `Cⱼ(ℓ, 1, 1 + Z) + eⱼ = 0` have no solution with `ℓ` small,
`Z` integral, `‖e₂‖, ‖e₃‖ < 1/7` and `‖e₄‖ < ‖ℓ‖/7`. The bound for `e₄` is only needed when
`Z` is small (which follows from the first equation). -/
theorem ramified {ℓ Z e2 e3 e4 : C7} (hℓ1 : ‖ℓ‖ < 1) (hZ1 : ‖Z‖ ≤ 1)
    (h2 : cVal 2 ℓ 1 (1 + Z) + e2 = 0) (h3 : cVal 3 ℓ 1 (1 + Z) + e3 = 0)
    (h4 : cVal 4 ℓ 1 (1 + Z) + e4 = 0) (he2 : ‖e2‖ < 7⁻¹) (he3 : ‖e3‖ < 7⁻¹)
    (he4 : ‖Z‖ < 1 → ‖e4‖ < ‖ℓ‖ * 7⁻¹) : False := by
  have h7 : (7⁻¹ : ℝ) < 1 := by norm_num
  have h70 : (0 : ℝ) < 7⁻¹ := by norm_num
  have hZk := chkZ_ok
  simp only [chkZ, Bool.and_eq_true] at hZk
  obtain ⟨⟨⟨⟨⟨z1, z2⟩, z3⟩, z4⟩, z5⟩, z6⟩ := hZk
  obtain ⟨w, hw⟩ : ∃ w : ℕ → C7, w = pt2 ℓ Z := ⟨_, rfl⟩
  have iw : ∀ i, ‖w i‖ ≤ 1 := by
    rw [hw]
    exact pt2_le hℓ1.le hZ1
  have w0 : w 0 = ℓ := by rw [hw, pt2_0]
  have w1 : w 1 = Z := by rw [hw, pt2_1]
  have f2 : eval w (Fz 2) = -e2 := by
    rw [hw, eval_Fz]
    exact eq_neg_of_add_eq_zero_left h2
  have f3 : eval w (Fz 3) = -e3 := by
    rw [hw, eval_Fz]
    exact eq_neg_of_add_eq_zero_left h3
  -- Step 0: `Z` is small.
  have sZ : ‖Z‖ < 1 := by
    have hr : ‖eval w (normalize (sub (Fz 2) lead0))‖ ≤ max 7⁻¹ ‖ℓ‖ := by
      refine norm_eval_cls (μ := ‖ℓ‖) iw (norm_nonneg _) hℓ1.le (by decide) ?_ z1 z2
        (le_trans h70.le (le_max_left _ _)) fun vd hvd => ?_
      · intro i hi
        have hi0 : i = 0 := by simpa using hi
        exact le_of_eq (by rw [hi0, w0])
      · have hc : vd = (1, 0) ∨ vd = (0, 1) := by simpa using hvd
        rcases hc with h | h
        · rw [h]
          show (7⁻¹ : ℝ) ^ 1 * ‖ℓ‖ ^ 0 ≤ max 7⁻¹ ‖ℓ‖
          rw [pow_one, pow_zero, mul_one]
          exact le_max_left _ _
        · rw [h]
          show (7⁻¹ : ℝ) ^ 0 * ‖ℓ‖ ^ 1 ≤ max 7⁻¹ ‖ℓ‖
          rw [pow_zero, pow_one, one_mul]
          exact le_max_right _ _
    have el : eval w lead0 = 48 * (Z * Z) := by
      simp only [lead0, xC, eval_smul, eval_mul, eval_var, algebraMap_F, w1] <;> push_cast <;>
        ring
    have h48 : (48 : C7) * (Z * Z) = -e2 - eval w (normalize (sub (Fz 2) lead0)) := by
      rw [← f2, eval_normalize, eval_sub, el]
      ring
    have hn : ‖(48 : C7) * (Z * Z)‖ < 1 := by
      rw [h48]
      refine nlt_sub' ?_ (lt_of_le_of_lt hr (max_lt h7 hℓ1))
      rw [norm_neg]
      exact lt_trans he2 h7
    rw [norm_mul, u48, one_mul, norm_mul] at hn
    by_contra hge
    have h1 : (1 : ℝ) ≤ ‖Z‖ := not_lt.mp hge
    have h2' := mul_le_mul h1 h1 zero_le_one (le_trans zero_le_one h1)
    linarith
  have he4 := he4 sZ
  -- Step 1: `μ₀ = max(‖ℓ‖, ‖Z‖)` has `μ₀³ ≥ 1/7`.
  obtain ⟨μ0, hμ0⟩ : ∃ μ0 : ℝ, μ0 = max ‖ℓ‖ ‖Z‖ := ⟨_, rfl⟩
  have m0 : 0 ≤ μ0 := by
    rw [hμ0]
    exact le_trans (norm_nonneg _) (le_max_left _ _)
  have m1 : μ0 < 1 := by
    rw [hμ0]
    exact max_lt hℓ1 sZ
  have hsm : ∀ i ∈ [0, 1], ‖w i‖ ≤ μ0 := by
    rw [hw, hμ0]
    exact pt2_small (le_max_left _ _) (le_max_right _ _)
  have hnd : ([0, 1] : List ℕ).Nodup := by decide
  have r1 : ‖eval w (subC (Fz 3) c3)‖ ≤ max (7⁻¹ * μ0) (μ0 ^ 3) := by
    refine norm_eval_cls iw m0 m1.le hnd hsm z3 z4
      (le_trans (pow_nonneg m0 3) (le_max_right _ _)) fun vd hvd => ?_
    have hc : vd = (1, 1) ∨ vd = (0, 3) := by simpa using hvd
    rcases hc with h | h
    · rw [h]
      show (7⁻¹ : ℝ) ^ 1 * μ0 ^ 1 ≤ max (7⁻¹ * μ0) (μ0 ^ 3)
      rw [pow_one, pow_one]
      exact le_max_left _ _
    · rw [h]
      show (7⁻¹ : ℝ) ^ 0 * μ0 ^ 3 ≤ max (7⁻¹ * μ0) (μ0 ^ 3)
      rw [pow_zero, one_mul]
      exact le_max_right _ _
  have k3 : (c3 : C7) + (eval w (subC (Fz 3) c3) + e3) = 0 := by
    have e : eval w (Fz 3) = (c3 : C7) + eval w (subC (Fz 3) c3) := by
      rw [subC, eval_normalize, eval_sub, eval_const, algebraMap_F]
      ring
    rw [f3] at e
    linear_combination (-1 : C7) * e
  have hμ3 : 7⁻¹ ≤ μ0 ^ 3 := by
    by_contra hlt
    have hlt' : μ0 ^ 3 < 7⁻¹ := not_le.mp hlt
    have hm := mul_lt_self_of_lt_one h70 m1
    rw [mul_comm] at hm
    have hr : ‖eval w (subC (Fz 3) c3)‖ < 7⁻¹ := lt_of_le_of_lt r1 (max_lt hm hlt')
    exact no_dom k3 (by rw [norm_c3]; exact nlt_add hr he3)
  have μpos : 0 < μ0 := by
    by_contra h
    have h0 : μ0 = 0 := le_antisymm (not_lt.mp h) m0
    rw [h0] at hμ3
    norm_num at hμ3
  -- Step 2: `‖Z‖ ≤ ‖ℓ‖` and `ρ = Z/ℓ ≡ 1` or `4`.
  have r2 : ‖eval w (normalize (sub (Fz 2) quad2))‖ ≤ μ0 ^ 3 := by
    refine norm_eval_cls iw m0 m1.le hnd hsm z5 z6 (pow_nonneg m0 3) fun vd hvd => ?_
    have hc : vd = (1, 0) ∨ vd = (0, 3) := by simpa using hvd
    rcases hc with h | h
    · rw [h]
      show (7⁻¹ : ℝ) ^ 1 * μ0 ^ 0 ≤ μ0 ^ 3
      rw [pow_one, pow_zero, mul_one]
      exact hμ3
    · rw [h]
      show (7⁻¹ : ℝ) ^ 0 * μ0 ^ 3 ≤ μ0 ^ 3
      exact le_of_eq (by rw [pow_zero, one_mul])
  have eq2 : eval w quad2 = 48 * (Z * Z) + (24 * (ℓ * ℓ) + 96 * (ℓ * Z)) := by
    simp only [quad2, xC, eval_add, eval_smul, eval_mul, eval_var, algebraMap_F, w0, w1] <;>
      push_cast <;> ring
  have nQ : ‖eval w quad2‖ ≤ μ0 ^ 3 := by
    have e : eval w quad2 = -e2 - eval w (normalize (sub (Fz 2) quad2)) := by
      rw [← f2, eval_normalize, eval_sub]
      ring
    rw [e]
    refine nle_sub' ?_ r2
    rw [norm_neg]
    exact le_trans he2.le hμ3
  have μ32 : μ0 ^ 3 < μ0 ^ 2 := by
    have h := mul_lt_self_of_lt_one (pow_pos μpos 2) m1
    have e : μ0 * μ0 ^ 2 = μ0 ^ 3 := by ring
    rwa [e] at h
  have hZℓ : ‖Z‖ ≤ ‖ℓ‖ := by
    by_contra hlt
    have hlt' : ‖ℓ‖ < ‖Z‖ := not_le.mp hlt
    have hμZ : μ0 = ‖Z‖ := by
      rw [hμ0]
      exact max_eq_right hlt'.le
    have hZpos : 0 < ‖Z‖ := lt_of_le_of_lt (norm_nonneg _) hlt'
    have hi : ‖(24 : C7) * ℓ + 96 * Z‖ ≤ ‖Z‖ :=
      nle_add (le_trans (norm_mul_le_of_int i24) hlt'.le) (norm_mul_le_of_int i96)
    have hrest : ‖(24 : C7) * (ℓ * ℓ) + 96 * (ℓ * Z)‖ < ‖(48 : C7) * (Z * Z)‖ := by
      have e : (24 : C7) * (ℓ * ℓ) + 96 * (ℓ * Z) = ℓ * (24 * ℓ + 96 * Z) := by ring
      rw [e, norm_mul, norm_mul, u48, one_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
        (mul_lt_mul_of_pos_right hlt' hZpos)
    have hQn : ‖eval w quad2‖ = ‖Z‖ * ‖Z‖ := by
      rw [eq2, ultra_norm_add_of_lt hrest, norm_mul, u48, one_mul, norm_mul]
    rw [hμZ] at μ32 nQ
    rw [hQn] at nQ
    rw [sq] at μ32
    linarith
  have hμℓ : μ0 = ‖ℓ‖ := by
    rw [hμ0]
    exact max_eq_left hZℓ
  rw [hμℓ] at hμ3 μpos μ32 nQ m1
  have hℓ0 : ℓ ≠ 0 := norm_pos_iff.mp μpos
  obtain ⟨ρ, hρ⟩ : ∃ ρ : C7, ρ = Z / ℓ := ⟨_, rfl⟩
  have iρ : ‖ρ‖ ≤ 1 := by
    rw [hρ, norm_div]
    exact (div_le_one μpos).mpr hZℓ
  have eZ : Z = ρ * ℓ := by
    rw [hρ]
    field_simp
  have hρ14 : ‖ρ - ((1 : ℕ) : C7)‖ < 1 ∨ ‖ρ - ((4 : ℕ) : C7)‖ < 1 := by
    have eQ : eval w quad2 = ℓ ^ 2 * (24 + 96 * ρ + 48 * ρ ^ 2) := by
      rw [eq2, eZ]
      ring
    have hq : ‖(24 : C7) + 96 * ρ + 48 * ρ ^ 2‖ ≤ ‖ℓ‖ := by
      rw [eQ, norm_mul, norm_pow] at nQ
      have e : ‖ℓ‖ ^ 3 = ‖ℓ‖ ^ 2 * ‖ℓ‖ := by ring
      rw [e] at nQ
      exact le_of_mul_le_mul_left nQ (pow_pos μpos 2)
    have e : (48 : C7) * ((ρ - 1) * (ρ - 4)) =
        (24 + 96 * ρ + 48 * ρ ^ 2) - 7 * (48 * ρ - 24) := by ring
    have hp : ‖(48 : C7) * ((ρ - 1) * (ρ - 4))‖ < 1 := by
      rw [e]
      refine nlt_sub' (lt_of_le_of_lt hq hℓ1) (lt_of_le_of_lt (norm_seven_mul_le _ ?_) h7)
      exact i_sub (le_trans (norm_mul_le_of_int (by simpa using i_nat 48)) iρ)
        (by simpa using i_nat 24)
    rw [norm_mul, u48, one_mul, norm_mul] at hp
    by_contra hno
    push_neg at hno
    have a1 : (1 : ℝ) ≤ ‖ρ - 1‖ := by simpa using hno.1
    have a4 : (1 : ℝ) ≤ ‖ρ - 4‖ := by simpa using hno.2
    have h := mul_le_mul a1 a4 zero_le_one (le_trans zero_le_one a1)
    linarith
  -- Step 3: the Newton polygon of `F₃` in `ℓ`, at `Z = ρℓ`.
  have hR3 := chkR3_ok
  simp only [chkR3, Bool.and_eq_true] at hR3
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩, p8⟩, p9⟩, p10⟩, p11⟩ := hR3
  obtain ⟨v, hv⟩ : ∃ v : ℕ → C7, v = pt2 ℓ ρ := ⟨_, rfl⟩
  have iv : ∀ i, ‖v i‖ ≤ 1 := by
    rw [hv]
    exact pt2_le hℓ1.le iρ
  have v0 : v 0 = ℓ := by rw [hv, pt2_0]
  have H3 : eval v (Fr 3) = eval v (Gr 3 0) + v 0 * eval v (Gr 3 1) + v 0 ^ 2 * eval v (Gr 3 2) +
      v 0 ^ 3 * eval v (Gr 3 3) + v 0 ^ 4 * eval v (Gr 3 4) + v 0 ^ 5 * eval v (Gr 3 5) := by
    have h := Trunc22.hval_groups v 0 (v 0) (Fr 3) 6 (of_decide_eq_true p1)
    rw [Function.update_eq_self, hval6] at h
    exact h.symm
  have g0 : eval v (Gr 3 0) = (c3 : C7) := by
    rw [eval_of_isZero v p2, eval_const, algebraMap_F]
  obtain ⟨g1, hg1⟩ : ∃ g1 : C7, g1 = eval v (Gr 3 1) := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : C7, g2 = eval v (Gr 3 2) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : C7, κ = eval v (Gr 3 3) := ⟨_, rfl⟩
  obtain ⟨g4, hg4⟩ : ∃ g4 : C7, g4 = eval v (Gr 3 4) := ⟨_, rfl⟩
  obtain ⟨g5, hg5⟩ : ∃ g5 : C7, g5 = eval v (Gr 3 5) := ⟨_, rfl⟩
  have n1 : ‖g1‖ ≤ 7⁻¹ := by
    rw [hg1]
    exact norm_eval_div7 iv p3 p4
  have n2 : ‖g2‖ ≤ 7⁻¹ := by
    rw [hg2]
    exact norm_eval_div7 iv p5 p6
  have n4 : ‖g4‖ ≤ 1 := by
    rw [hg4]
    exact norm_eval_int iv _ p8
  have n5 : ‖g5‖ ≤ 1 := by
    rw [hg5]
    exact norm_eval_int iv _ p9
  have uκ : ‖κ‖ = 1 := by
    rw [hκ, hv]
    rcases hρ14 with h | h
    · exact unit_at (by decide) p7 p10 hℓ1.le h
    · exact unit_at (by decide) p7 p11 hℓ1.le h
  have f3' : eval v (Fr 3) = -e3 := by
    rw [hv, eval_Fr, ← eZ]
    exact eq_neg_of_add_eq_zero_left h3
  rw [g0, ← hg1, ← hg2, ← hκ, ← hg4, ← hg5, v0, f3'] at H3
  -- H3 : -e3 = c3 + ℓ g1 + ℓ² g2 + ℓ³ κ + ℓ⁴ g4 + ℓ⁵ g5
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = ‖ℓ‖ := ⟨_, rfl⟩
  rw [← hμ] at hμ3 μpos μ32 m1 he4
  have μ2 : μ ^ 2 < 1 := by
    have h := mul_lt_self_of_lt_one μpos m1
    have e : μ * μ = μ ^ 2 := by ring
    rw [e] at h
    exact lt_trans h m1
  have b1 : ‖ℓ * g1‖ < 7⁻¹ := by
    rw [norm_mul, ← hμ]
    have h := mul_le_mul_of_nonneg_left n1 μpos.le
    exact lt_of_le_of_lt h (mul_lt_self_of_lt_one h70 m1)
  have b2 : ‖ℓ ^ 2 * g2‖ < 7⁻¹ := by
    rw [norm_mul, norm_pow, ← hμ]
    have h := mul_le_mul_of_nonneg_left n2 (pow_nonneg μpos.le 2)
    exact lt_of_le_of_lt h (mul_lt_self_of_lt_one h70 μ2)
  have b4 : ‖ℓ ^ 4 * g4‖ ≤ μ * μ ^ 3 := by
    rw [norm_mul, norm_pow, ← hμ]
    have h := mul_le_of_le_one_right (pow_nonneg μpos.le 4) n4
    have e : μ ^ 4 = μ * μ ^ 3 := by ring
    exact le_trans h (le_of_eq e)
  have b5 : ‖ℓ ^ 5 * g5‖ ≤ μ ^ 2 * μ ^ 3 := by
    rw [norm_mul, norm_pow, ← hμ]
    have h := mul_le_of_le_one_right (pow_nonneg μpos.le 5) n5
    have e : μ ^ 5 = μ ^ 2 * μ ^ 3 := by ring
    exact le_trans h (le_of_eq e)
  have nA : ‖ℓ ^ 3 * κ‖ = μ ^ 3 := by rw [norm_mul, norm_pow, uκ, mul_one, hμ]
  have p3pos : 0 < μ ^ 3 := pow_pos μpos 3
  have c4 : μ * μ ^ 3 < μ ^ 3 := mul_lt_self_of_lt_one p3pos m1
  have c5 : μ ^ 2 * μ ^ 3 < μ ^ 3 := mul_lt_self_of_lt_one p3pos μ2
  have hμeq : μ ^ 3 = 7⁻¹ := by
    refine le_antisymm ?_ hμ3
    by_contra hgt
    have hgt' : 7⁻¹ < μ ^ 3 := not_le.mp hgt
    have hsum : ℓ ^ 3 * κ +
        ((c3 : C7) + ℓ * g1 + ℓ ^ 2 * g2 + ℓ ^ 4 * g4 + ℓ ^ 5 * g5 + e3) = 0 := by
      linear_combination (-1 : C7) * H3
    refine no_dom hsum ?_
    rw [nA]
    refine nlt_add (nlt_add (nlt_add (nlt_add (nlt_add ?_ (lt_trans b1 hgt')) (lt_trans b2 hgt'))
      (lt_of_le_of_lt b4 c4)) (lt_of_le_of_lt b5 c5)) (lt_trans he3 hgt')
    rw [norm_c3]
    exact hgt'
  rw [hμeq] at b4 b5 c4 c5
  -- `η = c₃ + ℓ³ κ` is smaller than `1/7`.
  obtain ⟨η, hη⟩ : ∃ η : C7, η = (c3 : C7) + ℓ ^ 3 * κ := ⟨_, rfl⟩
  have nη : ‖η‖ < 7⁻¹ := by
    have e : η = -(ℓ * g1 + ℓ ^ 2 * g2 + ℓ ^ 4 * g4 + ℓ ^ 5 * g5 + e3) := by
      rw [hη]
      linear_combination (-1 : C7) * H3
    rw [e, norm_neg]
    exact nlt_add (nlt_add (nlt_add (nlt_add b1 b2) (lt_of_le_of_lt b4 c4))
      (lt_of_le_of_lt b5 c5)) he3
  -- Step 4: the Newton polygon of `F₄`.
  have hR4 := chkR4_ok
  simp only [chkR4, Bool.and_eq_true] at hR4
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩, q8⟩, q9⟩, q10⟩, q11⟩, q12⟩, q13⟩, q14⟩,
    q15⟩ := hR4
  have H4 : eval v (Fr 4) = eval v (Gr 4 0) + v 0 * eval v (Gr 4 1) + v 0 ^ 2 * eval v (Gr 4 2) +
      v 0 ^ 3 * eval v (Gr 4 3) + v 0 ^ 4 * eval v (Gr 4 4) + v 0 ^ 5 * eval v (Gr 4 5) +
      v 0 ^ 6 * eval v (Gr 4 6) := by
    have h := Trunc22.hval_groups v 0 (v 0) (Fr 4) 7 (of_decide_eq_true q1)
    rw [Function.update_eq_self, hval7] at h
    exact h.symm
  obtain ⟨k0, hk0⟩ : ∃ k0 : C7, k0 = eval v (Gr 4 0) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : C7, g = eval v g41 := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k2 : C7, k2 = eval v (Gr 4 2) := ⟨_, rfl⟩
  obtain ⟨k3', hk3⟩ : ∃ k3' : C7, k3' = eval v (Gr 4 3) := ⟨_, rfl⟩
  obtain ⟨k4, hk4⟩ : ∃ k4 : C7, k4 = eval v (Gr 4 4) := ⟨_, rfl⟩
  obtain ⟨k5, hk5⟩ : ∃ k5 : C7, k5 = eval v (Gr 4 5) := ⟨_, rfl⟩
  obtain ⟨k6, hk6⟩ : ∃ k6 : C7, k6 = eval v (Gr 4 6) := ⟨_, rfl⟩
  have e41 : eval v (Gr 4 1) = 7 * g := by
    rw [eval_of_isZero v q5, eval_smul, algebraMap_F, hg]
    push_cast <;> ring
  have m0' : ‖k0‖ ≤ 7⁻¹ * 7⁻¹ := by
    rw [hk0]
    exact norm_eval_div49 iv q2 q3
  have mg : ‖g‖ ≤ 1 := by
    rw [hg]
    exact norm_eval_int iv _ q4
  have m2' : ‖k2‖ ≤ 7⁻¹ := by
    rw [hk2]
    exact norm_eval_div7 iv q6 q7
  have m3' : ‖k3'‖ ≤ 7⁻¹ := by
    rw [hk3]
    exact norm_eval_div7 iv q8 q9
  have m4' : ‖k4‖ ≤ 1 := by
    rw [hk4]
    exact norm_eval_int iv _ q10
  have m5' : ‖k5‖ ≤ 1 := by
    rw [hk5]
    exact norm_eval_int iv _ q11
  have m6' : ‖k6‖ ≤ 1 := by
    rw [hk6]
    exact norm_eval_int iv _ q12
  have f4' : eval v (Fr 4) = -e4 := by
    rw [hv, eval_Fr, ← eZ]
    exact eq_neg_of_add_eq_zero_left h4
  rw [e41, ← hk0, ← hk2, ← hk3, ← hk4, ← hk5, ← hk6, v0, f4'] at H4
  -- H4 : -e4 = k0 + ℓ (7 g) + ℓ² k2 + ℓ³ k3' + ℓ⁴ k4 + ℓ⁵ k5 + ℓ⁶ k6
  have μ3lt : μ ^ 3 < μ := by
    have h := mul_lt_self_of_lt_one μpos μ2
    have e : μ ^ 2 * μ = μ ^ 3 := by ring
    rwa [e] at h
  have t7 : (7⁻¹ : ℝ) < μ := by
    rw [← hμeq]
    exact μ3lt
  have μlt : μ ^ 2 < μ := by
    have h := mul_lt_self_of_lt_one μpos m1
    have e : μ * μ = μ ^ 2 := by ring
    rwa [e] at h
  have d0 : ‖k0‖ < μ * 7⁻¹ := lt_of_le_of_lt m0' (mul_lt_mul_of_pos_right t7 h70)
  have d2 : ‖ℓ ^ 2 * k2‖ < μ * 7⁻¹ := by
    rw [norm_mul, norm_pow, ← hμ]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left m2' (pow_nonneg μpos.le 2))
      (mul_lt_mul_of_pos_right μlt h70)
  have d3 : ‖ℓ ^ 3 * k3'‖ < μ * 7⁻¹ := by
    rw [norm_mul, norm_pow, ← hμ]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left m3' (pow_nonneg μpos.le 3))
      (mul_lt_mul_of_pos_right μ3lt h70)
  have d5 : ‖ℓ ^ 5 * k5‖ < μ * 7⁻¹ := by
    rw [norm_mul, norm_pow, ← hμ]
    have h := mul_le_of_le_one_right (pow_nonneg μpos.le 5) m5'
    have e : μ ^ 5 = μ ^ 2 * 7⁻¹ := by
      rw [← hμeq]
      ring
    exact lt_of_le_of_lt (le_trans h (le_of_eq e)) (mul_lt_mul_of_pos_right μlt h70)
  have d6 : ‖ℓ ^ 6 * k6‖ < μ * 7⁻¹ := by
    rw [norm_mul, norm_pow, ← hμ]
    have h := mul_le_of_le_one_right (pow_nonneg μpos.le 6) m6'
    have e : μ ^ 6 = μ ^ 3 * 7⁻¹ := by
      rw [← hμeq]
      ring
    exact lt_of_le_of_lt (le_trans h (le_of_eq e)) (mul_lt_mul_of_pos_right μ3lt h70)
  -- `Λ = 7g + ℓ³ k4` is smaller than `1/7`.
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : C7, Λ = 7 * g + ℓ ^ 3 * k4 := ⟨_, rfl⟩
  have nΛ : ‖Λ‖ < 7⁻¹ := by
    have e : ℓ * Λ = -(k0 + ℓ ^ 2 * k2 + ℓ ^ 3 * k3' + ℓ ^ 5 * k5 + ℓ ^ 6 * k6 + e4) := by
      rw [hΛ]
      linear_combination (-1 : C7) * H4
    have h : ‖ℓ * Λ‖ < μ * 7⁻¹ := by
      rw [e, norm_neg]
      exact nlt_add (nlt_add (nlt_add (nlt_add (nlt_add d0 d2) d3) d5) d6) he4
    rw [norm_mul, ← hμ] at h
    exact lt_of_mul_lt_mul_left h μpos.le
  -- `ℓ³ Θ = γ Λ - η g`, and `Θ` is a unit.
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : C7, Θ = eval v Theta := ⟨_, rfl⟩
  have eΘ : Θ = (gam : C7) * k4 - κ * g := by
    rw [hΘ, Theta, eval_sub, eval_smul, eval_mul, algebraMap_F, ← hk4, ← hκ, ← hg]
  have uΘ : ‖Θ‖ = 1 := by
    rw [hΘ, hv]
    rcases hρ14 with h | h
    · exact unit_at (by decide) q13 q14 hℓ1.le h
    · exact unit_at (by decide) q13 q15 hℓ1.le h
  have key : ℓ ^ 3 * Θ = (gam : C7) * Λ - η * g := by
    rw [eΘ, hΛ, hη, c3_eq]
    ring
  have hk : ‖ℓ ^ 3 * Θ‖ < 7⁻¹ := by
    rw [key]
    refine nlt_sub' ?_ ?_
    · rw [norm_mul, norm_gam, one_mul]
      exact nΛ
    · exact lt_of_le_of_lt (norm_mul_le_of_int' mg) nη
  rw [norm_mul, norm_pow, uΘ, mul_one, ← hμ, hμeq] at hk
  exact lt_irrefl _ hk

/-! ## The abstract statement -/

theorem sq_lt_sq_of_lt {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : a ^ 2 < b ^ 2 := by
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr h), mul_nonneg ha (sub_pos.mpr h).le]

theorem scaled_norm {c x V E : C7} {n : ℕ} (hV : V = c ^ n * x) (h : V + E = 0) :
    ‖c‖ ^ n * ‖x‖ = ‖E‖ := by
  rw [hV] at h
  have h1 : c ^ n * x = -E := eq_neg_of_add_eq_zero_left h
  rw [← norm_pow, ← norm_mul, h1, norm_neg]

/-- `T` is larger than `L` and `T²` is larger than `W`: impossible (also when `T` is a unit). -/
theorem T_case {L T W E2 : C7} (h2 : cVal 2 L T W + E2 = 0) (hT1 : ‖T‖ ≤ 1) (hL : ‖L‖ < ‖T‖)
    (hW : ‖W‖ < ‖T‖ ^ 2)
    (b2 : ∀ m : ℝ, ‖T‖ ≤ m → ‖L‖ ≤ m → ‖W‖ ≤ m ^ 2 → m ≤ 1 → ‖E2‖ ≤ ‖W‖ * m ^ 3) : False := by
  have hTpos : 0 < ‖T‖ := lt_of_le_of_lt (norm_nonneg _) hL
  have hT0 : T ≠ 0 := norm_pos_iff.mp hTpos
  have hE := b2 ‖T‖ le_rfl hL.le hW.le hT1
  have h1 : ‖W‖ * ‖T‖ ^ 3 < ‖T‖ ^ 2 * ‖T‖ ^ 3 := mul_lt_mul_of_pos_right hW (pow_pos hTpos 3)
  have h2' : ‖T‖ ^ 2 * ‖T‖ ^ 3 ≤ ‖T‖ ^ 4 := by
    have e : ‖T‖ ^ 2 * ‖T‖ ^ 3 = ‖T‖ * ‖T‖ ^ 4 := by ring
    rw [e]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) 4) hT1
  exact T_dom h2 hT0 hL hW (lt_of_le_of_lt hE (lt_of_lt_of_le h1 h2'))

/-- **Lemma 22.2, abstractly**: the three weighted identities have no solution at a deep
nonsoft cubic place. `r4` is the bound for `E₄` on the ramified boundary `‖T‖² = ‖W‖`, where
`W/T²` is congruent to `1`. -/
theorem deep_abs {L T W E2 E3 E4 : C7} {β : ℝ} (hβ : 7 ≤ β)
    (h2 : cVal 2 L T W + E2 = 0) (h3 : cVal 3 L T W + E3 = 0) (h4 : cVal 4 L T W + E4 = 0)
    (hL0 : L ≠ 0) (hL1 : ‖L‖ < 1) (hW0 : W ≠ 0) (hWL : ‖W‖ * β = ‖L‖) (hT1 : ‖T‖ < 1)
    (b2 : ∀ m : ℝ, ‖T‖ ≤ m → ‖L‖ ≤ m → ‖W‖ ≤ m ^ 2 → m ≤ 1 → ‖E2‖ ≤ ‖W‖ * m ^ 3)
    (b3 : ∀ m : ℝ, ‖T‖ ≤ m → ‖L‖ ≤ m → ‖W‖ ≤ m ^ 2 → m ≤ 1 → ‖E3‖ ≤ ‖W‖ * m ^ 5)
    (b4 : ∀ m : ℝ, ‖T‖ ≤ m → ‖L‖ ≤ m → ‖W‖ ≤ m ^ 2 → m ≤ 1 → ‖E4‖ ≤ ‖W‖ * m ^ 7)
    (r4 : ‖T‖ ^ 2 = ‖W‖ → ‖L‖ < ‖T‖ → ‖W / T ^ 2 - 1‖ < 1 →
      ‖E4‖ * 7 < ‖T‖ ^ 7 * ‖L‖) : False := by
  have hR0 : 0 < ‖L‖ := norm_pos_iff.mpr hL0
  have hy0 : 0 < ‖W‖ := norm_pos_iff.mpr hW0
  have hy1 : ‖W‖ < 1 := by
    have h := mul_le_mul_of_nonneg_left (le_trans (by norm_num : (1 : ℝ) ≤ 7) hβ) hy0.le
    rw [mul_one, hWL] at h
    exact lt_of_le_of_lt h hL1
  by_cases hI : ‖W‖ ≤ ‖L‖ ^ 2
  · -- `‖W‖ ≤ ‖L‖²`
    have hTL : ‖T‖ ≤ ‖L‖ := by
      by_contra hlt
      have hlt' : ‖L‖ < ‖T‖ := not_le.mp hlt
      exact T_case h2 hT1.le hlt' (lt_of_le_of_lt hI (sq_lt_sq_of_lt hR0.le hlt')) b2
    have p2 : ‖L‖ ^ 3 < ‖L‖ ^ 2 := by
      have h := mul_lt_self_of_lt_one (pow_pos hR0 2) hL1
      have e : ‖L‖ * ‖L‖ ^ 2 = ‖L‖ ^ 3 := by ring
      rwa [e] at h
    have p4 : ‖L‖ ^ 5 < ‖L‖ ^ 4 := by
      have h := mul_lt_self_of_lt_one (pow_pos hR0 4) hL1
      have e : ‖L‖ * ‖L‖ ^ 4 = ‖L‖ ^ 5 := by ring
      rwa [e] at h
    have p8 : ‖L‖ ^ 2 * ‖L‖ ^ 7 < ‖L‖ ^ 8 := by
      have h := mul_lt_self_of_lt_one (pow_pos hR0 8) hL1
      have e : ‖L‖ * ‖L‖ ^ 8 = ‖L‖ ^ 2 * ‖L‖ ^ 7 := by ring
      rwa [e] at h
    refine L_dom h2 h3 h4 hL0 hW0 hTL hI ?_ ?_ ?_
    · exact lt_of_le_of_lt (b2 ‖L‖ hTL le_rfl hI hL1.le) (mul_lt_mul_of_pos_left p2 hy0)
    · exact lt_of_le_of_lt (b3 ‖L‖ hTL le_rfl hI hL1.le) (mul_lt_mul_of_pos_left p4 hy0)
    · exact lt_of_le_of_lt (b4 ‖L‖ hTL le_rfl hI hL1.le)
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hI (pow_nonneg hR0.le 7)) p8)
  · -- `‖L‖² < ‖W‖`
    have hII : ‖L‖ ^ 2 < ‖W‖ := not_le.mp hI
    rcases lt_trichotomy (‖T‖ ^ 2) ‖W‖ with hlt | heq | hgt
    · -- `W` dominates
      obtain ⟨m, hm0, hm2⟩ : ∃ m : ℝ, 0 ≤ m ∧ m ^ 2 = ‖W‖ :=
        ⟨Real.sqrt ‖W‖, Real.sqrt_nonneg _, Real.sq_sqrt hy0.le⟩
      have hTm : ‖T‖ ≤ m := le_of_sq_le hm0 (by rw [hm2]; exact hlt.le)
      have hLm : ‖L‖ ≤ m := le_of_sq_le hm0 (by rw [hm2]; exact hII.le)
      have hm1 : m < 1 := lt_of_sq_lt zero_le_one (by rw [hm2, one_pow]; exact hy1)
      have hE := b2 m hTm hLm (le_of_eq hm2.symm) hm1.le
      have e : ‖W‖ * m ^ 3 = ‖W‖ * (m * ‖W‖) := by
        rw [← hm2]
        ring
      rw [e] at hE
      have h1 : ‖W‖ * (m * ‖W‖) < ‖W‖ * ‖W‖ :=
        mul_lt_mul_of_pos_left (mul_lt_self_of_lt_one hy0 hm1) hy0
      have e2 : ‖W‖ * ‖W‖ = ‖W‖ ^ 2 := by ring
      rw [e2] at h1
      exact W_dom h2 hW0 hII hlt (lt_of_le_of_lt hE h1)
    · -- the ramified boundary
      have hTpos : 0 < ‖T‖ := by
        rcases (norm_nonneg T).lt_or_eq with h | h
        · exact h
        · exfalso
          have e : ‖W‖ = 0 := by
            rw [← heq, ← h, zero_pow two_ne_zero]
          exact hy0.ne' e
      have hT0 : T ≠ 0 := norm_pos_iff.mp hTpos
      have hLT : ‖L‖ < ‖T‖ := lt_of_sq_lt (norm_nonneg _) (by rw [heq]; exact hII)
      -- `‖T‖ < 1/7`
      have hx7 : ‖T‖ < 7⁻¹ := by
        have h1 : ‖T‖ ^ 2 * β < ‖T‖ := by
          rw [heq, hWL]
          exact hLT
        have e : ‖T‖ ^ 2 * β = ‖T‖ * (‖T‖ * β) := by ring
        rw [e] at h1
        have h3' : ‖T‖ * (‖T‖ * β) < ‖T‖ * 1 := by rwa [mul_one]
        have h4' : ‖T‖ * β < 1 := lt_of_mul_lt_mul_left h3' hTpos.le
        have h5' : ‖T‖ * 7 ≤ ‖T‖ * β := mul_le_mul_of_nonneg_left hβ hTpos.le
        linarith
      -- the scaled variables
      obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : C7, ℓ = L / T := ⟨_, rfl⟩
      obtain ⟨ζ, hζ⟩ : ∃ ζ : C7, ζ = W / T ^ 2 := ⟨_, rfl⟩
      have eL : T * ℓ = L := by rw [hℓ, ← mul_div_assoc, mul_div_cancel_left₀ L hT0]
      have eW : T ^ 2 * ζ = W := by
        rw [hζ, ← mul_div_assoc, mul_div_cancel_left₀ W (pow_ne_zero 2 hT0)]
      have nℓ : ‖T‖ * ‖ℓ‖ = ‖L‖ := by rw [← norm_mul, eL]
      have nζ : ‖ζ‖ = 1 := by
        have h : ‖T‖ ^ 2 * ‖ζ‖ = ‖T‖ ^ 2 * 1 := by
          rw [← norm_pow, ← norm_mul, eW, mul_one, norm_pow, heq]
        exact mul_left_cancel₀ (pow_pos hTpos 2).ne' h
      have sℓ : ‖ℓ‖ < 1 := by
        have h : ‖T‖ * ‖ℓ‖ < ‖T‖ * 1 := by
          rw [nℓ, mul_one]
          exact hLT
        exact lt_of_mul_lt_mul_left h hTpos.le
      have s2 := cVal_scaleT (j := 2) (by decide) (L := L) (W := W) hT0
      have s3 := cVal_scaleT (j := 3) (by decide) (L := L) (W := W) hT0
      have s4 := cVal_scaleT (j := 4) (by decide) (L := L) (W := W) hT0
      rw [← hℓ, ← hζ] at s2 s3 s4
      have n2 := scaled_norm s2 h2
      have n3 := scaled_norm s3 h3
      have n4 := scaled_norm s4 h4
      have hE2 := b2 ‖T‖ le_rfl hLT.le (le_of_eq heq.symm) hT1.le
      have hE3 := b3 ‖T‖ le_rfl hLT.le (le_of_eq heq.symm) hT1.le
      rw [← heq] at hE2 hE3
      have v2 : ‖cVal 2 ℓ 1 ζ‖ < 7⁻¹ := by
        have e : ‖T‖ ^ 2 * ‖T‖ ^ 3 = ‖T‖ ^ (2 * 2) * ‖T‖ := by ring
        rw [e, ← n2] at hE2
        exact lt_of_le_of_lt (le_of_mul_le_mul_left hE2 (pow_pos hTpos _)) hx7
      have v3 : ‖cVal 3 ℓ 1 ζ‖ < 7⁻¹ := by
        have e : ‖T‖ ^ 2 * ‖T‖ ^ 5 = ‖T‖ ^ (2 * 3) * ‖T‖ := by ring
        rw [e, ← n3] at hE3
        exact lt_of_le_of_lt (le_of_mul_le_mul_left hE3 (pow_pos hTpos _)) hx7
      have v4 : ‖ζ - 1‖ < 1 → ‖cVal 4 ℓ 1 ζ‖ < ‖ℓ‖ * 7⁻¹ := by
        intro hζ1
        have hζ1' : ‖W / T ^ 2 - 1‖ < 1 := by
          rw [← hζ]
          exact hζ1
        have h := r4 heq hLT hζ1'
        rw [← n4, ← nℓ] at h
        have e1 : ‖T‖ ^ (2 * 4) * ‖cVal 4 ℓ 1 ζ‖ * 7 = ‖T‖ ^ 8 * (‖cVal 4 ℓ 1 ζ‖ * 7) := by ring
        have e2 : ‖T‖ ^ 7 * (‖T‖ * ‖ℓ‖) = ‖T‖ ^ 8 * ‖ℓ‖ := by ring
        rw [e1, e2] at h
        have h' := lt_of_mul_lt_mul_left h (pow_nonneg hTpos.le 8)
        linarith
      have eζ : (1 : C7) + (ζ - 1) = ζ := by ring
      refine ramified (ℓ := ℓ) (Z := ζ - 1) (e2 := -cVal 2 ℓ 1 ζ) (e3 := -cVal 3 ℓ 1 ζ)
        (e4 := -cVal 4 ℓ 1 ζ) sℓ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact i_sub (le_of_eq nζ) (le_of_eq norm_one)
      · rw [eζ]
        ring
      · rw [eζ]
        ring
      · rw [eζ]
        ring
      · rw [norm_neg]
        exact v2
      · rw [norm_neg]
        exact v3
      · intro hz
        rw [norm_neg]
        exact v4 hz
    · -- `T` dominates
      exact T_case h2 hT1.le (lt_of_sq_lt (norm_nonneg _) (lt_trans hII hgt)) hgt b2

end NahmDR.Deep22
