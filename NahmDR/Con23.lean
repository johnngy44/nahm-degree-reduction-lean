import NahmDR.Con23Data
import NahmDR.Iface22Pt

/-!
# Lemma 23.6: fold depth and common scalar

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.6,
Lemma 23.6. Let `(a, b; b, d)`, the shifts `B, C` and the point `(X, Y)` be in `ℂ₇`, with `b, X, Y`
integral, `h = a + X` and `q_A(h)` units and `D = (a + X)(d + Y) - b²` small and nonzero. Let
`‖θ‖ β = 1` with `β > 1`, let `β₁ = θB`, `β₂ = θC` be integral and not both small, and let
`s = bβ₁ - hβ₂`. If `λ₁ = r` and `λ₂ = λ₃ = 0`, then (`fold_point`)

* `‖s‖ ≤ ‖D‖` (`v(s) ≥ δ`),
* `‖D‖² β ≥ 1` (`δ ≤ κ/2`),
* `β₁` is a unit, and `h θ² r ≡ β₁²/2` modulo the maximal ideal; in particular `‖θ² r‖ = 1`
  (`v(r) = -2κ`).

**The proof** uses the weighted identities `h^{3j} Ψⱼ = Cⱼ(L, T, W) + Eⱼ` of `Wt22.lean` and the
conic form of the errors `Eⱼ` of `Con23Defs.lean`: in the variables `D`, `U = DB` and
`σ = bU - hV = Dθ⁻¹ s` every term of `E₂`, `E₃` and `E₁ - h² D U²/2` has degree in `U` at most its
degree in `D`. With `ρ = ‖D‖`, `‖U‖ ≤ ρβ` and `ω = ‖σ‖ = ‖L‖` such a term is at most
`ρ^{e-u} (ρ²β)ᵘ ωᶠ`.

* `‖s‖ > ρ`, that is `ω > ρ²β`: for `ω < 1` the term `405 T⁴` of `C₂` dominates (`Deep22.T_dom`),
  for `ω > 1` the term `L³T` (`Iface22.shallow_abs`), and for `ω = 1` the reductions of `C₂` and
  `C₃` have no common root (`unit_abs`: `2C₃ - 9LT C₂ ≡ 3T⁶` modulo `7` and `W`).
* `ρ²β < 1`: then `ω < 1` and `405 T⁴` dominates.
* `h³ D³ r - h² D U²/2 = C₁ + (E₁ - h² D U²/2)` has norm `< ρ³β²`, and multiplying by `θ²` gives
  `‖hθ²r - β₁²/2‖ < 1`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.Wt22 NahmDR.Deep22 NahmDR.Iface22

open NahmDR.Cubic22 (qcub)

namespace NahmDR.Con23

/-! ## The substitution `V = (bU - S)/h` -/

theorem eval_wVS (w : ℕ → C7) : eval w wVS = w 26 * (w 30 * w 34 - w 35) := by
  simp only [wVS, wb, wU, xC, eval_mul, eval_sub, eval_var]

theorem eval_exc1 (w : ℕ → C7) : eval w exc1 = 1 / 2 * (w 0 ^ 2 * w 33 * (w 34 * w 34)) := by
  simp only [exc1, wh, wD, wU, xC, eval_smul, eval_mul, eval_pow, eval_var, algebraMap_F] <;>
    push_cast <;> ring

/-- `Eⱼ` in the variables `U, S` is `Eⱼ` at `V = (bU - S)/h`. -/
theorem eval_errS (w : ℕ → C7) (h : w 0 * w 26 = 1) (j : ℕ) :
    eval w (errS j) = eval (Function.update w 35 (w 26 * (w 30 * w 34 - w 35))) (errN j) := by
  rw [errS, UProd.eval_cancelXW w h, eval_substVarB, eval_wVS]

theorem conE_one : conE 1 = normalize (sub (errS 1) exc1) := by
  rw [conE, if_pos rfl]

theorem conE_ne {j : ℕ} (hj : j ≠ 1) : conE j = errS j := by
  rw [conE, if_neg hj]

theorem eval_conE_one (w : ℕ → C7) : eval w (conE 1) = eval w (errS 1) - eval w exc1 := by
  rw [conE_one, eval_normalize, eval_sub]

/-- Changing the coordinate `35` of the point of the chart. -/
theorem ptW_upd (h hi q b X Y0 D U V V' : C7) :
    Function.update (ptW h hi q b X Y0 D U V') 35 V = ptW h hi q b X Y0 D U V := by
  funext i
  by_cases h35 : i = 35
  · rw [h35, Function.update_self, pt35]
  · rw [Function.update_of_ne h35]
    unfold ptW
    rw [if_neg h35, if_neg h35]

/-- **The conic coordinates**: `Eⱼ` at `(U, V)` is `Eⱼ` in the variables `U, S` at
`S = bU - hV`. -/
theorem eval_conv {h hi q b X Y0 D U V : C7} (hhi : h * hi = 1) (j : ℕ) :
    eval (ptW h hi q b X Y0 D U V) (errN j) =
      eval (ptW h hi q b X Y0 D U (b * U - h * V)) (errS j) := by
  have hw : ptW h hi q b X Y0 D U (b * U - h * V) 0 *
      ptW h hi q b X Y0 D U (b * U - h * V) 26 = 1 := by
    rw [pt0, pt26]
    exact hhi
  rw [eval_errS _ hw j, pt26, pt30, pt34, pt35]
  have e : hi * (b * U - (b * U - h * V)) = V := by
    rw [sub_sub_cancel, ← mul_assoc, mul_comm hi h, hhi, one_mul]
  rw [e, ptW_upd]

/-- `E₁ = (E₁ - h² D U²/2) + h² D U²/2`. -/
theorem err_one_eq {h hi q b X Y0 D U V : C7} (hhi : h * hi = 1) :
    eval (ptW h hi q b X Y0 D U V) (errN 1) =
      eval (ptW h hi q b X Y0 D U (b * U - h * V)) (conE 1) + 1 / 2 * (h ^ 2 * D * (U * U)) := by
  rw [eval_conv hhi 1, eval_conE_one, eval_exc1, pt0, pt33, pt34]
  ring

/-! ## The bound for the conic errors -/

/-- An integral point of the chart, apart from `D, U, V`. -/
theorem ptW_int {h hi q b X Y0 D U V : C7} (ih : ‖h‖ ≤ 1) (ihi : ‖hi‖ ≤ 1) (iq : ‖q‖ ≤ 1)
    (ib : ‖b‖ ≤ 1) (iX : ‖X‖ ≤ 1) (iY : ‖Y0‖ ≤ 1) (i : ℕ) (n33 : i ≠ 33) (n34 : i ≠ 34)
    (n35 : i ≠ 35) : ‖ptW h hi q b X Y0 D U V i‖ ≤ 1 := by
  by_cases h0 : i = 0
  · rw [h0, pt0]
    exact ih
  by_cases h2 : i = 2
  · rw [h2, Wt22.pt2]
    exact iq
  by_cases h26 : i = 26
  · rw [h26, pt26]
    exact ihi
  by_cases h30 : i = 30
  · rw [h30, pt30]
    exact ib
  by_cases h31 : i = 31
  · rw [h31, pt31]
    exact iX
  by_cases h32 : i = 32
  · rw [h32, pt32]
    exact iY
  rw [pt_else h hi q b X Y0 D U V h0 h2 h26 h30 h31 h32 n33 n34 n35, norm_zero]
  exact zero_le_one

/-- A monomial at a point that is integral apart from the coordinates `33, 34, 35`. -/
theorem norm_evalMon_con {w : ℕ → C7} (hw : ∀ i, i ≠ 33 → i ≠ 34 → i ≠ 35 → ‖w i‖ ≤ 1)
    (m : Mon) :
    ‖evalMon w m‖ ≤ ‖w 33‖ ^ m.getD 33 0 * ‖w 34‖ ^ m.getD 34 0 * ‖w 35‖ ^ m.getD 35 0 := by
  have k2 := evalMon_extract w m 33
  have k3 := evalMon_extract w (m.set 33 0) 34
  rw [getD_set_ne m 33 34 0 (by norm_num)] at k3
  have k4 := evalMon_extract w ((m.set 33 0).set 34 0) 35
  rw [getD_set_ne (m.set 33 0) 34 35 0 (by norm_num), getD_set_ne m 33 35 0 (by norm_num)] at k4
  have k5 : ‖evalMon w (((m.set 33 0).set 34 0).set 35 0)‖ ≤ 1 := by
    have e : evalMon w (((m.set 33 0).set 34 0).set 35 0) =
        evalMon (Function.update (Function.update (Function.update w 33 0) 34 0) 35 0)
          (((m.set 33 0).set 34 0).set 35 0) := by
      refine evalMon_congr _ fun k hk => ?_
      obtain ⟨hk35, hk'⟩ := getD_set_ne_zero hk
      obtain ⟨hk34, hk''⟩ := getD_set_ne_zero hk'
      obtain ⟨hk33, -⟩ := getD_set_ne_zero hk''
      rw [Function.update_of_ne hk35, Function.update_of_ne hk34, Function.update_of_ne hk33]
    rw [e]
    refine norm_evalMonAux_le_one (fun i => ?_) _ 0
    by_cases h35 : i = 35
    · rw [h35, Function.update_self, norm_zero]
      exact zero_le_one
    · rw [Function.update_of_ne h35]
      by_cases h34 : i = 34
      · rw [h34, Function.update_self, norm_zero]
        exact zero_le_one
      · rw [Function.update_of_ne h34]
        by_cases h33 : i = 33
        · rw [h33, Function.update_self, norm_zero]
          exact zero_le_one
        · rw [Function.update_of_ne h33]
          exact hw i h33 h34 h35
  rw [k2, k3, k4]
  simp only [norm_mul, norm_pow]
  have b1 : ‖w 35‖ ^ m.getD 35 0 * ‖evalMon w (((m.set 33 0).set 34 0).set 35 0)‖ ≤
      ‖w 35‖ ^ m.getD 35 0 :=
    mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) k5
  have b2 := mul_le_mul_of_nonneg_left b1 (pow_nonneg (norm_nonneg (w 34)) (m.getD 34 0))
  have b3 := mul_le_mul_of_nonneg_left b2 (pow_nonneg (norm_nonneg (w 33)) (m.getD 33 0))
  refine le_trans b3 (le_of_eq ?_)
  ring

theorem con_eval_lt {w : ℕ → C7} {M : ℝ} (hM : 0 < M) :
    ∀ p : QPoly, (∀ t ∈ p, ‖algebraMap ℚ C7 t.2‖ * ‖evalMon w t.1‖ < M) → ‖eval w p‖ < M
  | [], _ => by
    rw [eval_nil, norm_zero]
    exact hM
  | (m, c) :: p, h => by
    rw [eval_cons]
    refine nlt_add ?_ (con_eval_lt hM p fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [norm_mul]
    exact h (m, c) (by simp)

/-- **The bound for a conic error.** Every term is `7`-integral, contains `D`, has degree in `U`
at most its degree in `D` and degree at most `j + 1` in `U, S`. -/
theorem conE_lt {j : ℕ} (hc : conChk j = true) {w : ℕ → C7}
    (hw : ∀ i, i ≠ 33 → i ≠ 34 → i ≠ 35 → ‖w i‖ ≤ 1) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ e u f : ℕ, u ≤ e → 1 ≤ e → u + f ≤ j + 1 →
      ‖w 33‖ ^ e * ‖w 34‖ ^ u * ‖w 35‖ ^ f < M) :
    ‖eval w (conE j)‖ < M := by
  have hc' := hc
  simp only [conChk, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨hint, hd⟩, hcon⟩, huv⟩ := hc'
  refine con_eval_lt hM0 _ fun t ht => ?_
  have hc1 : ‖algebraMap ℚ C7 t.2‖ ≤ 1 :=
    UTop.norm_coeff_le (of_decide_eq_true (List.all_eq_true.mp hint t ht))
  have hd1 : t.1.getD 33 0 ≠ 0 := of_decide_eq_true (List.all_eq_true.mp hd t ht)
  have hc2 : t.1.getD 34 0 ≤ t.1.getD 33 0 :=
    of_decide_eq_true (List.all_eq_true.mp hcon t ht)
  have hu1 : t.1.getD 34 0 + t.1.getD 35 0 ≤ j + 1 :=
    of_decide_eq_true (List.all_eq_true.mp huv t ht)
  have hm := norm_evalMon_con hw t.1
  have hlt := hM (t.1.getD 33 0) (t.1.getD 34 0) (t.1.getD 35 0) hc2
    (Nat.one_le_iff_ne_zero.mpr hd1) hu1
  have hx := mul_le_mul hc1 hm (norm_nonneg _) zero_le_one
  rw [one_mul] at hx
  exact lt_of_le_of_lt hx hlt

/-- The bound for `E₂`, `E₃` at a point of the chart. -/
theorem err_con {h hi q b X Y0 D U V : C7} (hhi : h * hi = 1) (ih : ‖h‖ ≤ 1) (ihi : ‖hi‖ ≤ 1)
    (iq : ‖q‖ ≤ 1) (ib : ‖b‖ ≤ 1) (iX : ‖X‖ ≤ 1) (iY : ‖Y0‖ ≤ 1) {j : ℕ} (hj1 : j ≠ 1)
    (hc : conChk j = true) {M : ℝ} (hM : 0 < M)
    (ht : ∀ e u f : ℕ, u ≤ e → 1 ≤ e → u + f ≤ j + 1 →
      ‖D‖ ^ e * ‖U‖ ^ u * ‖b * U - h * V‖ ^ f < M) :
    ‖eval (ptW h hi q b X Y0 D U V) (errN j)‖ < M := by
  rw [eval_conv hhi j, ← conE_ne hj1]
  refine conE_lt hc (fun i n33 n34 n35 => ptW_int ih ihi iq ib iX iY i n33 n34 n35) hM ?_
  rw [pt33, pt34, pt35]
  exact ht

/-! ## The sizes of the terms -/

/-- A conic term when `ρ²β < 1` and `ω ≤ 1`. -/
theorem term_small {ρ ν ω β : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hν0 : 0 ≤ ν) (hν : ν ≤ ρ * β)
    (hP : ρ ^ 2 * β < 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) {e u f : ℕ} (hue : u ≤ e) (he : 1 ≤ e) :
    ρ ^ e * ν ^ u * ω ^ f < 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hue
  have hx0 : 0 ≤ ρ * ν := mul_nonneg hρ0 hν0
  have hx1 : ρ * ν < 1 := by
    have h1 : ρ * ν ≤ ρ * (ρ * β) := mul_le_mul_of_nonneg_left hν hρ0
    have h2 : ρ * (ρ * β) = ρ ^ 2 * β := by ring
    linarith
  have e1 : ρ ^ (u + k) * ν ^ u * ω ^ f = ρ ^ k * (ρ * ν) ^ u * ω ^ f := by ring
  rw [e1]
  have hωf : ω ^ f ≤ 1 := pow_le_one₀ hω0 hω1
  rcases Nat.eq_zero_or_pos u with hu | hu
  · subst hu
    have hk : k ≠ 0 := by omega
    have hlt : ρ ^ k < 1 := pow_lt_one₀ hρ0 hρ1 hk
    rw [pow_zero, mul_one]
    have a1 : ρ ^ k * ω ^ f ≤ ρ ^ k := mul_le_of_le_one_right (pow_nonneg hρ0 _) hωf
    exact lt_of_le_of_lt a1 hlt
  · have hlt : (ρ * ν) ^ u < 1 := pow_lt_one₀ hx0 hx1 (by omega)
    have hρk : ρ ^ k ≤ 1 := pow_le_one₀ hρ0 hρ1.le
    have a1 : ρ ^ k * (ρ * ν) ^ u ≤ (ρ * ν) ^ u := by
      have h := mul_le_mul_of_nonneg_right hρk (pow_nonneg hx0 u)
      rwa [one_mul] at h
    have a2 : ρ ^ k * (ρ * ν) ^ u * ω ^ f ≤ ρ ^ k * (ρ * ν) ^ u :=
      mul_le_of_le_one_right (mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg hx0 _)) hωf
    exact lt_of_le_of_lt (le_trans a2 a1) hlt

/-- A conic term when `ω > 1` and `ω > ρ²β`. -/
theorem term_big {ρ ν ω β : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hν0 : 0 ≤ ν) (hν : ν ≤ ρ * β)
    (hPω : ρ ^ 2 * β < ω) (hω1 : 1 < ω) {e u f : ℕ} (hue : u ≤ e) (he : 1 ≤ e)
    (huf : u + f ≤ 3) : ρ ^ e * ν ^ u * ω ^ f < ω ^ 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hue
  have hx0 : 0 ≤ ρ * ν := mul_nonneg hρ0 hν0
  have hx : ρ * ν < ω := by
    have h1 : ρ * ν ≤ ρ * (ρ * β) := mul_le_mul_of_nonneg_left hν hρ0
    have h2 : ρ * (ρ * β) = ρ ^ 2 * β := by ring
    linarith
  have e1 : ρ ^ (u + k) * ν ^ u * ω ^ f = ρ ^ k * ((ρ * ν) ^ u * ω ^ f) := by ring
  rw [e1]
  have hω0 : 0 < ω := lt_trans zero_lt_one hω1
  have hρk : ρ ^ k ≤ 1 := pow_le_one₀ hρ0 hρ1.le
  have h3 : ω ^ (u + f) ≤ ω ^ 3 := pow_le_pow_right₀ hω1.le huf
  rcases Nat.eq_zero_or_pos u with hu | hu
  · subst hu
    have hk : k ≠ 0 := by omega
    have hlt : ρ ^ k < 1 := pow_lt_one₀ hρ0 hρ1 hk
    rw [pow_zero, one_mul]
    rw [zero_add] at h3
    have a1 : ρ ^ k * ω ^ f < 1 * ω ^ f := mul_lt_mul_of_pos_right hlt (pow_pos hω0 f)
    rw [one_mul] at a1
    exact lt_of_lt_of_le a1 h3
  · have hlt : (ρ * ν) ^ u < ω ^ u := pow_lt_pow_left₀ hx hx0 (by omega)
    have h4 : (ρ * ν) ^ u * ω ^ f < ω ^ u * ω ^ f := mul_lt_mul_of_pos_right hlt (pow_pos hω0 f)
    rw [← pow_add] at h4
    have a1 : ρ ^ k * ((ρ * ν) ^ u * ω ^ f) ≤ (ρ * ν) ^ u * ω ^ f := by
      have h := mul_le_mul_of_nonneg_right hρk
        (mul_nonneg (pow_nonneg hx0 u) (pow_nonneg hω0.le f))
      rwa [one_mul] at h
    exact lt_of_le_of_lt a1 (lt_of_lt_of_le h4 h3)

/-- A conic term when `ω ≤ ρ²β` and `ρ²β ≥ 1`. -/
theorem term_fold {ρ ν ω β : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hν0 : 0 ≤ ν) (hν : ν ≤ ρ * β)
    (hω0 : 0 ≤ ω) (hω : ω ≤ ρ ^ 2 * β) (hP : 1 ≤ ρ ^ 2 * β) {e u f : ℕ} (hue : u ≤ e)
    (huf : u + f ≤ 2) : ρ ^ e * ν ^ u * ω ^ f ≤ (ρ ^ 2 * β) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hue
  have hx0 : 0 ≤ ρ * ν := mul_nonneg hρ0 hν0
  have hx : ρ * ν ≤ ρ ^ 2 * β := by
    have h1 : ρ * ν ≤ ρ * (ρ * β) := mul_le_mul_of_nonneg_left hν hρ0
    have h2 : ρ * (ρ * β) = ρ ^ 2 * β := by ring
    linarith
  have e1 : ρ ^ (u + k) * ν ^ u * ω ^ f = ρ ^ k * ((ρ * ν) ^ u * ω ^ f) := by ring
  rw [e1]
  have hP0 : 0 ≤ ρ ^ 2 * β := le_trans zero_le_one hP
  have a1 : (ρ * ν) ^ u ≤ (ρ ^ 2 * β) ^ u := pow_le_pow_left₀ hx0 hx u
  have a2 : ω ^ f ≤ (ρ ^ 2 * β) ^ f := pow_le_pow_left₀ hω0 hω f
  have a3 : (ρ * ν) ^ u * ω ^ f ≤ (ρ ^ 2 * β) ^ u * (ρ ^ 2 * β) ^ f :=
    mul_le_mul a1 a2 (pow_nonneg hω0 _) (pow_nonneg hP0 _)
  rw [← pow_add] at a3
  have a4 : (ρ ^ 2 * β) ^ (u + f) ≤ (ρ ^ 2 * β) ^ 2 := pow_le_pow_right₀ hP huf
  have hρk : ρ ^ k ≤ 1 := pow_le_one₀ hρ0 hρ1
  have a5 : ρ ^ k * ((ρ * ν) ^ u * ω ^ f) ≤ (ρ * ν) ^ u * ω ^ f := by
    have h := mul_le_mul_of_nonneg_right hρk (mul_nonneg (pow_nonneg hx0 u) (pow_nonneg hω0 f))
    rwa [one_mul] at h
  exact le_trans a5 (le_trans a3 a4)

/-! ## The unit case: no common root of the reductions of `C₂` and `C₃` -/

/-- The terms of `Cⱼ` without `W`. -/
def noW (t : ℚ × ℕ × ℕ × ℕ) : Bool := decide (t.2.2.2 = 0)

theorem leadW2 (L T W : C7) : (((cTab 2).filter noW).map (tmv L T W)).sum =
    L ^ 3 * T + 18 * L ^ 2 * T ^ 2 + 135 * L * T ^ 3 + 405 * T ^ 4 := by
  have e : (cTab 2).filter noW =
      [(1, 3, 1, 0), (18, 2, 2, 0), (135, 1, 3, 0), (405, 0, 4, 0)] := rfl
  rw [e]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tmv]
  push_cast
  ring

theorem leadW3 (L T W : C7) : (((cTab 3).filter noW).map (tmv L T W)).sum =
    9 / 2 * L ^ 4 * T ^ 2 + 144 * L ^ 3 * T ^ 3 + 2025 * L ^ 2 * T ^ 4 + 14580 * L * T ^ 5 +
      89505 / 2 * T ^ 6 := by
  have e : (cTab 3).filter noW =
      [(9 / 2, 4, 2, 0), (144, 3, 3, 0), (2025, 2, 4, 0), (14580, 1, 5, 0),
        (89505 / 2, 0, 6, 0)] := rfl
  rw [e]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tmv]
  push_cast
  ring

/-- The terms with `W` are at most `‖W‖` when `L, T` are units. -/
theorem wpart_le {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) {L T W : C7} (uL : ‖L‖ = 1) (uT : ‖T‖ = 1)
    (hW : ‖W‖ ≤ 1) :
    ‖cVal j L T W - (((cTab j).filter noW).map (tmv L T W)).sum‖ ≤ ‖W‖ := by
  refine cVal_dom j noW L T W (norm_nonneg _) fun t ht hl => ?_
  have hl' : decide (t.2.2.2 = 0) = false := hl
  have h0 : t.2.2.2 ≠ 0 := of_decide_eq_false hl'
  refine le_trans (norm_tmv_le L T W (tab_int hj ht)) ?_
  simp only [uL, uT, one_pow, one_mul]
  have h := pow_le_pow_of_le_one (norm_nonneg W) hW (Nat.one_le_iff_ne_zero.mpr h0)
  rwa [pow_one] at h

theorem i9 : ‖(9 : C7)‖ ≤ 1 := by simpa using i_nat 9

theorem i3645 : ‖(3645 : C7)‖ ≤ 1 := by simpa using i_nat 3645

theorem i12786 : ‖(12786 : C7)‖ ≤ 1 := by simpa using i_nat 12786

theorem u3 : ‖(3 : C7)‖ = 1 := by simpa using unit_nat (n := 3) (by decide)

/-- **The unit case**: `‖L‖ = ‖T‖ = 1` and small `W`, `E₂`, `E₃` are impossible, since
`2P₃ - 9LT P₂ = 3T⁶ + 7(⋯)` for the `W`-free parts `P₂, P₃` of `C₂, C₃`. -/
theorem unit_abs {L T W E2 E3 : C7} (e2 : cVal 2 L T W + E2 = 0) (e3 : cVal 3 L T W + E3 = 0)
    (uL : ‖L‖ = 1) (uT : ‖T‖ = 1) (sW : ‖W‖ < 1) (s2 : ‖E2‖ < 1) (s3 : ‖E3‖ < 1) : False := by
  obtain ⟨P2, hP2⟩ : ∃ P : C7,
      P = L ^ 3 * T + 18 * L ^ 2 * T ^ 2 + 135 * L * T ^ 3 + 405 * T ^ 4 := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ P : C7, P = 9 / 2 * L ^ 4 * T ^ 2 + 144 * L ^ 3 * T ^ 3 +
      2025 * L ^ 2 * T ^ 4 + 14580 * L * T ^ 5 + 89505 / 2 * T ^ 6 := ⟨_, rfl⟩
  have w2 := wpart_le (j := 2) (by decide) uL uT sW.le
  have w3 := wpart_le (j := 3) (by decide) uL uT sW.le
  rw [leadW2, ← hP2] at w2
  rw [leadW3, ← hP3] at w3
  have p2 : ‖P2‖ < 1 := by
    have e : P2 = -(cVal 2 L T W - P2) - E2 := by linear_combination e2
    rw [e]
    have hn : ‖-(cVal 2 L T W - P2)‖ < 1 := by
      rw [norm_neg]
      exact lt_of_le_of_lt w2 sW
    exact nlt_sub' hn s2
  have p3 : ‖P3‖ < 1 := by
    have e : P3 = -(cVal 3 L T W - P3) - E3 := by linear_combination e3
    rw [e]
    have hn : ‖-(cVal 3 L T W - P3)‖ < 1 := by
      rw [norm_neg]
      exact lt_of_le_of_lt w3 sW
    exact nlt_sub' hn s3
  have key : 3 * T ^ 6 + 7 * (18 * L ^ 3 * T ^ 3 + 405 * L ^ 2 * T ^ 4 + 3645 * L * T ^ 5 +
      12786 * T ^ 6) = 2 * P3 - 9 * L * T * P2 := by
    rw [hP2, hP3]
    ring
  have iL : ‖L‖ ≤ 1 := le_of_eq uL
  have iT : ‖T‖ ≤ 1 := le_of_eq uT
  have r1 : ‖2 * P3‖ < 1 := lt_of_le_of_lt (nm_le i2 le_rfl) p3
  have r2 : ‖9 * L * T * P2‖ < 1 := lt_of_le_of_lt (nm_le (i_mul (i_mul i9 iL) iT) le_rfl) p2
  have hR := nlt_sub' r1 r2
  rw [← key] at hR
  have iK : ‖18 * L ^ 3 * T ^ 3 + 405 * L ^ 2 * T ^ 4 + 3645 * L * T ^ 5 + 12786 * T ^ 6‖ ≤ 1 :=
    i_add (i_add (i_add (i_mul (i_mul i18 (i_pow iL 3)) (i_pow iT 3))
      (i_mul (i_mul i405 (i_pow iL 2)) (i_pow iT 4))) (i_mul (i_mul i3645 iL) (i_pow iT 5)))
      (i_mul i12786 (i_pow iT 6))
  have hK : ‖(7 : C7) * (18 * L ^ 3 * T ^ 3 + 405 * L ^ 2 * T ^ 4 + 3645 * L * T ^ 5 +
      12786 * T ^ 6)‖ < 1 := by
    rw [norm_mul, NahmDR.Gauss7.C7.norm_seven]
    have h7 : (7 : ℝ)⁻¹ * ‖18 * L ^ 3 * T ^ 3 + 405 * L ^ 2 * T ^ 4 + 3645 * L * T ^ 5 +
        12786 * T ^ 6‖ ≤ 7⁻¹ := mul_le_of_le_one_right (by norm_num) iK
    have h8 : (7 : ℝ)⁻¹ < 1 := by norm_num
    exact lt_of_le_of_lt h7 h8
  have h3T : ‖(3 : C7) * T ^ 6‖ = 1 := by
    rw [norm_mul, norm_pow, uT, one_pow, mul_one]
    exact u3
  have hlt : ‖(7 : C7) * (18 * L ^ 3 * T ^ 3 + 405 * L ^ 2 * T ^ 4 + 3645 * L * T ^ 5 +
      12786 * T ^ 6)‖ < ‖(3 : C7) * T ^ 6‖ := by
    rw [h3T]
    exact hK
  rw [ultra_norm_add_of_lt hlt, h3T] at hR
  exact lt_irrefl _ hR

/-! ## The abstract argument -/

/-- **The fold depth**: `ω ≤ ρ²β` (that is `‖s‖ ≤ ρ`) and `ρ²β ≥ 1`. -/
theorem fold_core {L T W E2 E3 h D U σ : C7} {β : ℝ} (uh : ‖h‖ = 1) (uT : ‖T‖ = 1)
    (hD0 : D ≠ 0) (sD : ‖D‖ < 1) (hL : L = h * σ) (hW : ‖W‖ ≤ ‖D‖) (hU : ‖U‖ ≤ ‖D‖ * β)
    (e2 : cVal 2 L T W + E2 = 0) (e3 : cVal 3 L T W + E3 = 0)
    (b2 : ∀ M : ℝ, 0 < M → (∀ e u f : ℕ, u ≤ e → 1 ≤ e → u + f ≤ 3 →
      ‖D‖ ^ e * ‖U‖ ^ u * ‖σ‖ ^ f < M) → ‖E2‖ < M)
    (b3 : ∀ M : ℝ, 0 < M → (∀ e u f : ℕ, u ≤ e → 1 ≤ e → u + f ≤ 4 →
      ‖D‖ ^ e * ‖U‖ ^ u * ‖σ‖ ^ f < M) → ‖E3‖ < M) :
    ‖σ‖ ≤ ‖D‖ ^ 2 * β ∧ 1 ≤ ‖D‖ ^ 2 * β := by
  have hρ0 : 0 < ‖D‖ := norm_pos_iff.mpr hD0
  have hT0 : T ≠ 0 := ne_of_unit uT
  have nL : ‖L‖ = ‖σ‖ := by rw [hL, norm_mul, uh, one_mul]
  have sW : ‖W‖ < 1 := lt_of_le_of_lt hW sD
  -- `ρ²β < 1` and `ω < 1`: `405 T⁴` dominates in `C₂`
  have small : ‖D‖ ^ 2 * β < 1 → ‖σ‖ < 1 → False := by
    intro hP hω
    have t2 : ‖E2‖ < 1 := b2 1 zero_lt_one fun e u f hue he _ =>
      term_small hρ0.le sD (norm_nonneg _) hU hP (norm_nonneg _) hω.le hue he
    have hLT : ‖L‖ < ‖T‖ := by
      rw [uT, nL]
      exact hω
    have hWT : ‖W‖ < ‖T‖ ^ 2 := by
      rw [uT, one_pow]
      exact sW
    have hET : ‖E2‖ < ‖T‖ ^ 4 := by
      rw [uT, one_pow]
      exact t2
    exact T_dom e2 hT0 hLT hWT hET
  have hω : ‖σ‖ ≤ ‖D‖ ^ 2 * β := by
    by_contra hcon
    have hPω : ‖D‖ ^ 2 * β < ‖σ‖ := not_le.mp hcon
    rcases lt_trichotomy ‖σ‖ 1 with h1 | h1 | h1
    · exact small (lt_trans hPω h1) h1
    · -- `ω = 1`
      have hP : ‖D‖ ^ 2 * β < 1 := lt_of_lt_of_eq hPω h1
      have t2 : ‖E2‖ < 1 := b2 1 zero_lt_one fun e u f hue he _ =>
        term_small hρ0.le sD (norm_nonneg _) hU hP (norm_nonneg _) (le_of_eq h1) hue he
      have t3 : ‖E3‖ < 1 := b3 1 zero_lt_one fun e u f hue he _ =>
        term_small hρ0.le sD (norm_nonneg _) hU hP (norm_nonneg _) (le_of_eq h1) hue he
      exact unit_abs e2 e3 (nL.trans h1) uT sW t2 t3
    · -- `ω > 1`: `L³T` dominates in `C₂`
      have hL1 : 1 < ‖L‖ := by
        rw [nL]
        exact h1
      have hσ3 : 0 < ‖σ‖ ^ 3 := pow_pos (lt_trans zero_lt_one h1) 3
      have t2 : ‖E2‖ < ‖L‖ ^ 3 := by
        rw [nL]
        exact b2 _ hσ3 fun e u f hue he huf =>
          term_big hρ0.le sD (norm_nonneg _) hU hPω h1 hue he huf
      have hL3 : 0 < ‖L‖ ^ 3 := by
        rw [nL]
        exact hσ3
      have hq : ‖E2‖ / ‖L‖ ^ 3 < 1 := (div_lt_one hL3).mpr t2
      have hδ1 : max ‖D‖ (‖E2‖ / ‖L‖ ^ 3) < 1 := max_lt sD hq
      have hb2 : ‖E2‖ ≤ ‖L‖ ^ 3 * max ‖D‖ (‖E2‖ / ‖L‖ ^ 3) := by
        have e : ‖L‖ ^ 3 * (‖E2‖ / ‖L‖ ^ 3) = ‖E2‖ := by
          rw [← mul_div_assoc, mul_div_cancel_left₀ _ hL3.ne']
        have h2 : ‖L‖ ^ 3 * (‖E2‖ / ‖L‖ ^ 3) ≤ ‖L‖ ^ 3 * max ‖D‖ (‖E2‖ / ‖L‖ ^ 3) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hL3.le
        rw [e] at h2
        exact h2
      have nT : ¬‖T‖ < 1 := by
        rw [uT]
        exact lt_irrefl 1
      exact shallow_abs (δ := max ‖D‖ (‖E2‖ / ‖L‖ ^ 3)) e2 e3 hL1 (le_of_eq uT)
        (lt_of_lt_of_le hρ0 (le_max_left _ _)) hδ1 (le_trans hW (le_max_left _ _))
        (fun hT1 => absurd hT1 nT) hb2 (fun hTδ => absurd (lt_of_le_of_lt hTδ hδ1) nT)
  refine ⟨hω, ?_⟩
  by_contra hcon
  have hP : ‖D‖ ^ 2 * β < 1 := not_le.mp hcon
  exact small hP (lt_of_le_of_lt hω hP)

/-- **The first coefficient at a fold point**: `‖C₁ + (E₁ - h² D U²/2)‖ < ρ³β²`. -/
theorem fold_first {L T W E h D U σ : C7} {β : ℝ} (uh : ‖h‖ = 1) (uT : ‖T‖ = 1) (hD0 : D ≠ 0)
    (sD : ‖D‖ < 1) (hβ : 1 < β) (hL : L = h * σ) (hW : ‖W‖ ≤ ‖D‖) (hU : ‖U‖ ≤ ‖D‖ * β)
    (hω : ‖σ‖ ≤ ‖D‖ ^ 2 * β) (hP : 1 ≤ ‖D‖ ^ 2 * β)
    (b1 : ∀ M : ℝ, 0 < M → (∀ e u f : ℕ, u ≤ e → 1 ≤ e → u + f ≤ 2 →
      ‖D‖ ^ e * ‖U‖ ^ u * ‖σ‖ ^ f < M) → ‖E‖ < M) :
    ‖cVal 1 L T W + E‖ < ‖D‖ ^ 3 * β ^ 2 := by
  have hρ0 : 0 < ‖D‖ := norm_pos_iff.mpr hD0
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hP0 : 0 ≤ ‖D‖ ^ 2 * β := le_trans zero_le_one hP
  have nL : ‖L‖ = ‖σ‖ := by rw [hL, norm_mul, uh, one_mul]
  have hMpos : 0 < ‖D‖ ^ 3 * β ^ 2 := mul_pos (pow_pos hρ0 3) (pow_pos hβ0 2)
  have hM : (‖D‖ ^ 2 * β) ^ 2 < ‖D‖ ^ 3 * β ^ 2 := by
    have e : (‖D‖ ^ 2 * β) ^ 2 = ‖D‖ * (‖D‖ ^ 3 * β ^ 2) := by ring
    rw [e]
    exact mul_lt_of_lt_one_left hMpos sD
  have hP1 : ‖D‖ ^ 2 * β ≤ (‖D‖ ^ 2 * β) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hP hP0
    have e1 : 1 * (‖D‖ ^ 2 * β) = ‖D‖ ^ 2 * β := one_mul _
    have e2 : (‖D‖ ^ 2 * β) * (‖D‖ ^ 2 * β) = (‖D‖ ^ 2 * β) ^ 2 := (sq _).symm
    rw [e1, e2] at h
    exact h
  have c1 : ‖cVal 1 L T W‖ ≤ (‖D‖ ^ 2 * β) ^ 2 := by
    rw [cVal_one]
    have a1 : ‖1 / 2 * L ^ 2‖ ≤ (‖D‖ ^ 2 * β) ^ 2 := by
      refine nm_le ihalf ?_
      rw [norm_pow, nL]
      exact pow_le_pow_left₀ (norm_nonneg _) hω 2
    have a2 : ‖3 * L * T‖ ≤ (‖D‖ ^ 2 * β) ^ 2 := by
      rw [norm_mul, norm_mul, nL, uT, mul_one]
      have h := mul_le_mul i3 hω (norm_nonneg _) zero_le_one
      rw [one_mul] at h
      exact le_trans h hP1
    have a3 : ‖15 / 2 * T ^ 2‖ ≤ (‖D‖ ^ 2 * β) ^ 2 := by
      refine nm_le i152 ?_
      rw [norm_pow, uT, one_pow]
      exact one_le_pow₀ hP
    have a4 : ‖3 * W‖ ≤ (‖D‖ ^ 2 * β) ^ 2 :=
      nm_le i3 (le_trans hW (le_trans sD.le (le_trans hP hP1)))
    exact nle_add (nle_add (nle_add a1 a2) a3) a4
  have hE : ‖E‖ < ‖D‖ ^ 3 * β ^ 2 :=
    b1 _ hMpos fun e u f hue _ huf =>
      lt_of_le_of_lt (term_fold hρ0.le sD.le (norm_nonneg _) hU (norm_nonneg _) hω hP hue huf) hM
  exact nlt_add (lt_of_le_of_lt c1 hM) hE

/-- Multiplying the first coefficient by `θ²`. -/
theorem scale_fold {h D θ r B : C7} {β : ℝ} (uh : ‖h‖ = 1) (hD0 : D ≠ 0) (hθ : ‖θ‖ * β = 1)
    (hk : ‖h ^ 3 * (D ^ 3 * r) - 1 / 2 * (h ^ 2 * D * (D * B * (D * B)))‖ < ‖D‖ ^ 3 * β ^ 2) :
    ‖h * (θ ^ 2 * r) - (θ * B) ^ 2 / 2‖ < 1 := by
  have hθpos : 0 < ‖θ‖ := by
    rcases (norm_nonneg θ).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, zero_mul] at hθ
      exact absurd hθ zero_ne_one
  have e : θ ^ 2 * (h ^ 3 * (D ^ 3 * r) - 1 / 2 * (h ^ 2 * D * (D * B * (D * B)))) =
      h ^ 2 * D ^ 3 * (h * (θ ^ 2 * r) - (θ * B) ^ 2 / 2) := by ring
  have n1 : ‖θ ^ 2 * (h ^ 3 * (D ^ 3 * r) - 1 / 2 * (h ^ 2 * D * (D * B * (D * B))))‖ <
      ‖D‖ ^ 3 := by
    rw [norm_mul, norm_pow]
    have h1 := mul_lt_mul_of_pos_left hk (pow_pos hθpos 2)
    have e2 : ‖θ‖ ^ 2 * (‖D‖ ^ 3 * β ^ 2) = ‖D‖ ^ 3 * (‖θ‖ * β) ^ 2 := by ring
    rw [e2, hθ, one_pow, mul_one] at h1
    exact h1
  rw [e, norm_mul, norm_mul, norm_pow, norm_pow, uh, one_pow, one_mul] at n1
  have hD3 : 0 < ‖D‖ ^ 3 := pow_pos (norm_pos_iff.mpr hD0) 3
  have n2 : ‖D‖ ^ 3 * ‖h * (θ ^ 2 * r) - (θ * B) ^ 2 / 2‖ < ‖D‖ ^ 3 * 1 := by
    rw [mul_one]
    exact n1
  exact lt_of_mul_lt_mul_left n2 hD3.le

/-! ## Lemma 23.6 at a point -/

theorem int_HW {b h X Y0 : C7} (ib : ‖b‖ ≤ 1) (ih : ‖h‖ ≤ 1) (iX : ‖X‖ ≤ 1) (iY0 : ‖Y0‖ ≤ 1) :
    ‖HW b h X Y0‖ ≤ 1 := by
  have i24' : ‖(1 / 24 : C7)‖ ≤ 1 := le_of_eq (by rw [norm_div, norm_one, u24, div_one])
  unfold HW
  exact i_mul i24' (i_mul (i_mul ib (i_mul iX (i_add i1 iX))) (i_mul (int_dq ib ih iX iY0) ih))

/-- `σ = bU - hV = D(bB - hC)`. -/
def sigOf (a b d B C X Y : C7) : C7 :=
  b * (hessDet a b d X Y * B) - (a + X) * (hessDet a b d X Y * C)

/-- **Lemma 23.6 (fold depth and common scalar)** at a point: with `h = a + X` and `q_A(h)`
units, `0 < v(D)`, `β₁ = θB`, `β₂ = θC` integral and not both small, `‖θ‖ β = 1`, `λ₁ = r` and
`λ₂ = λ₃ = 0`: `v(s) ≥ v(D)` for `s = bβ₁ - hβ₂`, `2v(D) ≤ v(β)`, `β₁` is a unit,
`hθ²r ≡ β₁²/2` and `v(θ²r) = 0`. -/
theorem fold_point {a b d B C X Y θ r : C7} {β : ℝ} (ib : ‖b‖ ≤ 1) (uh : ‖a + X‖ = 1)
    (iX : ‖X‖ ≤ 1) (iY : ‖Y‖ ≤ 1) (uq : ‖qcub a b d (a + X)‖ = 1)
    (hD0 : hessDet a b d X Y ≠ 0) (sD : ‖hessDet a b d X Y‖ < 1) (hβ : 1 < β)
    (hθ : ‖θ‖ * β = 1) (iu : ‖θ * B‖ ≤ 1) (hprim : ‖θ * B‖ = 1 ∨ ‖θ * C‖ = 1)
    (h1 : lam a b d B C X Y 1 = r) (h2 : lam a b d B C X Y 2 = 0)
    (h3 : lam a b d B C X Y 3 = 0) :
    ‖b * (θ * B) - (a + X) * (θ * C)‖ ≤ ‖hessDet a b d X Y‖ ∧
      1 ≤ ‖hessDet a b d X Y‖ ^ 2 * β ∧ ‖θ * B‖ = 1 ∧
        ‖(a + X) * (θ ^ 2 * r) - (θ * B) ^ 2 / 2‖ < 1 ∧ ‖θ ^ 2 * r‖ = 1 := by
  have hh : a + X ≠ 0 := ne_of_unit uh
  have hhi : (a + X) * (a + X)⁻¹ = 1 := mul_inv_cancel₀ hh
  have hβ0 : (0 : ℝ) < β := lt_trans zero_lt_one hβ
  have ih : ‖a + X‖ ≤ 1 := le_of_eq uh
  have ihi : ‖(a + X)⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, uh, inv_one])
  have iY0 : ‖Y0of a b d X Y‖ ≤ 1 := int_Y0 uh iY sD.le
  have iq : ‖qof a b d X Y‖ ≤ 1 := int_q ib ih iX iY0
  have uT : ‖Tof a b d X Y‖ = 1 := by rw [norm_Tof, qof_eq hh, uq]
  have hW : ‖Wof a b d X Y‖ ≤ ‖hessDet a b d X Y‖ := by
    unfold Wof
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (int_HW ib ih iX iY0)
  have hB : ‖B‖ ≤ β := by
    have e : ‖B‖ = β * ‖θ * B‖ := by rw [norm_mul, ← mul_assoc, mul_comm β, hθ, one_mul]
    rw [e]
    exact mul_le_of_le_one_right hβ0.le iu
  have hU : ‖hessDet a b d X Y * B‖ ≤ ‖hessDet a b d X Y‖ * β := norm_DB hB
  have hL : Lof a b d B C X Y = (a + X) * sigOf a b d B C X Y := rfl
  -- the weighted identities
  have w1 : (a + X) ^ 3 * (hessDet a b d X Y ^ 3 * r) =
      cVal 1 (Lof a b d B C X Y) (Tof a b d X Y) (Wof a b d X Y) +
        eval (ptOf a b d B C X Y) (errN 1) := by
    have h := weighted_pt (B := B) (C := C) hh hD0 (j := 1) (by decide)
    rw [← h1]
    exact h
  have z2 : Psi a b d B C X Y 2 = 0 := by rw [Psi, h2, mul_zero]
  have z3 : Psi a b d B C X Y 3 = 0 := by rw [Psi, h3, mul_zero]
  have w2 : cVal 2 (Lof a b d B C X Y) (Tof a b d X Y) (Wof a b d X Y) +
      eval (ptOf a b d B C X Y) (errN 2) = 0 := by
    have h := weighted_pt (B := B) (C := C) hh hD0 (j := 2) (by decide)
    rw [z2, mul_zero] at h
    exact h.symm
  have w3 : cVal 3 (Lof a b d B C X Y) (Tof a b d X Y) (Wof a b d X Y) +
      eval (ptOf a b d B C X Y) (errN 3) = 0 := by
    have h := weighted_pt (B := B) (C := C) hh hD0 (j := 3) (by decide)
    rw [z3, mul_zero] at h
    exact h.symm
  -- the conic errors
  have bnd : ∀ j, j ≠ 1 → conChk j = true → ∀ M : ℝ, 0 < M →
      (∀ e u f : ℕ, u ≤ e → 1 ≤ e → u + f ≤ j + 1 →
        ‖hessDet a b d X Y‖ ^ e * ‖hessDet a b d X Y * B‖ ^ u * ‖sigOf a b d B C X Y‖ ^ f < M) →
      ‖eval (ptOf a b d B C X Y) (errN j)‖ < M :=
    fun j hj1 hc M hM ht => err_con hhi ih ihi iq ib iX iY0 hj1 hc hM ht
  obtain ⟨hω, hP⟩ := fold_core uh uT hD0 sD hL hW hU w2 w3
    (bnd 2 (by decide) (conChk_ok (by decide))) (bnd 3 (by decide) (conChk_ok (by decide)))
  -- `v(s) ≥ δ`
  have nσ : ‖sigOf a b d B C X Y‖ =
      ‖hessDet a b d X Y‖ * β * ‖b * (θ * B) - (a + X) * (θ * C)‖ := by
    have e : θ * sigOf a b d B C X Y =
        hessDet a b d X Y * (b * (θ * B) - (a + X) * (θ * C)) := by
      unfold sigOf
      ring
    have n := congrArg norm e
    rw [norm_mul, norm_mul] at n
    have e2 : ‖sigOf a b d B C X Y‖ = β * (‖θ‖ * ‖sigOf a b d B C X Y‖) := by
      rw [← mul_assoc, mul_comm β, hθ, one_mul]
    rw [e2, n]
    ring
  have hρ0 : 0 < ‖hessDet a b d X Y‖ := norm_pos_iff.mpr hD0
  have hs : ‖b * (θ * B) - (a + X) * (θ * C)‖ ≤ ‖hessDet a b d X Y‖ := by
    rw [nσ] at hω
    have e : ‖hessDet a b d X Y‖ ^ 2 * β =
        ‖hessDet a b d X Y‖ * β * ‖hessDet a b d X Y‖ := by ring
    rw [e] at hω
    exact le_of_mul_le_mul_left hω (mul_pos hρ0 hβ0)
  -- `β₁` is a unit
  have uB : ‖θ * B‖ = 1 := by
    rcases hprim with hB1 | hC1
    · exact hB1
    · by_contra hne
      have hlt : ‖θ * B‖ < 1 := lt_of_le_of_ne iu hne
      have e : (a + X) * (θ * C) = b * (θ * B) - (b * (θ * B) - (a + X) * (θ * C)) := by ring
      have n1 : ‖(a + X) * (θ * C)‖ = 1 := by rw [norm_mul, uh, hC1, one_mul]
      have n2 : ‖b * (θ * B) - (b * (θ * B) - (a + X) * (θ * C))‖ < 1 :=
        nlt_sub' (lt_of_le_of_lt (nm_le ib le_rfl) hlt) (lt_of_le_of_lt hs sD)
      rw [← e, n1] at n2
      exact lt_irrefl _ n2
  -- the first coefficient
  have hE1 : eval (ptOf a b d B C X Y) (errN 1) =
      eval (ptW (a + X) (a + X)⁻¹ (qof a b d X Y) b X (Y0of a b d X Y) (hessDet a b d X Y)
        (hessDet a b d X Y * B) (sigOf a b d B C X Y)) (conE 1) +
        1 / 2 * ((a + X) ^ 2 * hessDet a b d X Y *
          (hessDet a b d X Y * B * (hessDet a b d X Y * B))) :=
    err_one_eq hhi
  have b1 : ∀ M : ℝ, 0 < M → (∀ e u f : ℕ, u ≤ e → 1 ≤ e → u + f ≤ 2 →
      ‖hessDet a b d X Y‖ ^ e * ‖hessDet a b d X Y * B‖ ^ u * ‖sigOf a b d B C X Y‖ ^ f < M) →
      ‖eval (ptW (a + X) (a + X)⁻¹ (qof a b d X Y) b X (Y0of a b d X Y) (hessDet a b d X Y)
        (hessDet a b d X Y * B) (sigOf a b d B C X Y)) (conE 1)‖ < M := by
    intro M hM ht
    refine conE_lt (conChk_ok (by decide))
      (fun i n33 n34 n35 => ptW_int ih ihi iq ib iX iY0 i n33 n34 n35) hM ?_
    rw [pt33, pt34, pt35]
    exact ht
  have hrest := fold_first uh uT hD0 sD hβ hL hW hU hω hP b1
  have key : ‖(a + X) ^ 3 * (hessDet a b d X Y ^ 3 * r) -
      1 / 2 * ((a + X) ^ 2 * hessDet a b d X Y *
        (hessDet a b d X Y * B * (hessDet a b d X Y * B)))‖ <
      ‖hessDet a b d X Y‖ ^ 3 * β ^ 2 := by
    have e : (a + X) ^ 3 * (hessDet a b d X Y ^ 3 * r) -
        1 / 2 * ((a + X) ^ 2 * hessDet a b d X Y *
          (hessDet a b d X Y * B * (hessDet a b d X Y * B))) =
        cVal 1 (Lof a b d B C X Y) (Tof a b d X Y) (Wof a b d X Y) +
          eval (ptW (a + X) (a + X)⁻¹ (qof a b d X Y) b X (Y0of a b d X Y) (hessDet a b d X Y)
            (hessDet a b d X Y * B) (sigOf a b d B C X Y)) (conE 1) := by
      rw [w1, hE1]
      ring
    rw [e]
    exact hrest
  have hfold : ‖(a + X) * (θ ^ 2 * r) - (θ * B) ^ 2 / 2‖ < 1 := scale_fold uh hD0 hθ key
  have hr : ‖θ ^ 2 * r‖ = 1 := by
    have u2B : ‖(θ * B) ^ 2 / 2‖ = 1 := by rw [norm_div, norm_pow, uB, one_pow, u2, div_one]
    have e : (a + X) * (θ ^ 2 * r) =
        (θ * B) ^ 2 / 2 + ((a + X) * (θ ^ 2 * r) - (θ * B) ^ 2 / 2) := by ring
    have hlt : ‖(a + X) * (θ ^ 2 * r) - (θ * B) ^ 2 / 2‖ < ‖(θ * B) ^ 2 / 2‖ := by
      rw [u2B]
      exact hfold
    have n := congrArg norm e
    rw [ultra_norm_add_of_lt hlt, u2B, norm_mul, uh, one_mul] at n
    exact n
  exact ⟨hs, hP, uB, hfold, hr⟩


/-! ## Lemma 23.5: the scalar pole barrier -/

/-- **Lemma 23.5 (scalar pole barrier)** at a point: with `h = a + X` and `s = bβ₁ - hβ₂` units,
`0 < v(D)`, `λ₁ = r` and `v(θ² r) ≥ 0` (`v(r) ≥ -2κ`): `v(D) ≥ κ`, that is `‖D‖ β ≤ 1`. -/
theorem barrier_point {a b d B C X Y θ r : C7} {β : ℝ} (ib : ‖b‖ ≤ 1) (uh : ‖a + X‖ = 1)
    (iX : ‖X‖ ≤ 1) (iY : ‖Y‖ ≤ 1) (hD0 : hessDet a b d X Y ≠ 0)
    (sD : ‖hessDet a b d X Y‖ < 1) (hβ : 1 < β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β)
    (hC : ‖C‖ ≤ β) (hs : ‖b * (θ * B) - (a + X) * (θ * C)‖ = 1)
    (h1 : lam a b d B C X Y 1 = r) (hr : ‖θ ^ 2 * r‖ ≤ 1) :
    ‖hessDet a b d X Y‖ * β ≤ 1 := by
  by_contra hcon
  obtain ⟨R, hRd⟩ : ∃ R : ℝ, R = ‖hessDet a b d X Y‖ * β := ⟨_, rfl⟩
  have hR : 1 < R := by
    rw [hRd]
    exact not_le.mp hcon
  have hh : a + X ≠ 0 := ne_of_unit uh
  have hβ0 : (0 : ℝ) < β := lt_trans zero_lt_one hβ
  have hρ0 : 0 < ‖hessDet a b d X Y‖ := norm_pos_iff.mpr hD0
  have ih : ‖a + X‖ ≤ 1 := le_of_eq uh
  have ihi : ‖(a + X)⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, uh, inv_one])
  have iY0 : ‖Y0of a b d X Y‖ ≤ 1 := int_Y0 uh iY sD.le
  have iq : ‖qof a b d X Y‖ ≤ 1 := int_q ib ih iX iY0
  have nL : ‖Lof a b d B C X Y‖ = R := by
    rw [hRd]
    exact norm_Lof uh hθ hs
  have iT : ‖Tof a b d X Y‖ ≤ 1 := by
    rw [norm_Tof]
    exact iq
  have hW : ‖Wof a b d X Y‖ ≤ ‖hessDet a b d X Y‖ := by
    unfold Wof
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (int_HW ib ih iX iY0)
  have iU : ‖hessDet a b d X Y * B‖ ≤ R := by
    rw [hRd]
    exact norm_DB hB
  have iV : ‖hessDet a b d X Y * C‖ ≤ R := by
    rw [hRd]
    exact norm_DB hC
  -- the weighted identity
  have w1 : (a + X) ^ 3 * (hessDet a b d X Y ^ 3 * r) =
      cVal 1 (Lof a b d B C X Y) (Tof a b d X Y) (Wof a b d X Y) +
        eval (ptOf a b d B C X Y) (errN 1) := by
    have h := weighted_pt (B := B) (C := C) hh hD0 (j := 1) (by decide)
    rw [← h1]
    exact h
  -- the error is below `R² ‖D‖`
  have hE : ‖eval (ptOf a b d B C X Y) (errN 1)‖ ≤ R ^ 2 * ‖hessDet a b d X Y‖ :=
    Wt22.err_le (wtChk_ok (j := 1) (by decide)) ih ihi iq ib iX iY0 sD.le iU iV
      fun n1 n2 n3 h2 h3 _ =>
        prof_one (norm_nonneg _) iq hR.le (norm_nonneg _) sD.le (I := 2) h2 h3
  have hR2 : R < R ^ 2 := by nlinarith
  have hR1 : (1 : ℝ) < R ^ 2 := lt_trans hR hR2
  have hDR : R ^ 2 * ‖hessDet a b d X Y‖ < R ^ 2 :=
    mul_lt_of_lt_one_right (pow_pos (lt_trans zero_lt_one hR) 2) sD
  -- the leading term `L²/2` dominates
  have hlead : ‖(1 / 2 : C7) * Lof a b d B C X Y ^ 2‖ = R ^ 2 := by
    rw [norm_mul, norm_div, norm_one, u2, div_one, one_mul, norm_pow, nL]
  have a2 : ‖3 * Lof a b d B C X Y * Tof a b d X Y‖ < R ^ 2 := by
    rw [norm_mul, norm_mul, nL]
    have h := mul_le_mul (mul_le_mul i3 (le_refl R) (by linarith) zero_le_one) iT
      (norm_nonneg _) (by linarith)
    rw [one_mul, mul_one] at h
    exact lt_of_le_of_lt h hR2
  have a3 : ‖15 / 2 * Tof a b d X Y ^ 2‖ < R ^ 2 :=
    lt_of_le_of_lt (i_mul i152 (i_pow iT 2)) hR1
  have a4 : ‖3 * Wof a b d X Y‖ < R ^ 2 :=
    lt_of_le_of_lt (nm_le i3 hW) (lt_trans sD hR1)
  have a5 : ‖eval (ptOf a b d B C X Y) (errN 1)‖ < R ^ 2 := lt_of_le_of_lt hE hDR
  have hrest : ‖3 * Lof a b d B C X Y * Tof a b d X Y + 15 / 2 * Tof a b d X Y ^ 2 +
      3 * Wof a b d X Y + eval (ptOf a b d B C X Y) (errN 1)‖ < R ^ 2 :=
    nlt_add (nlt_add (nlt_add a2 a3) a4) a5
  have hlt : ‖3 * Lof a b d B C X Y * Tof a b d X Y + 15 / 2 * Tof a b d X Y ^ 2 +
      3 * Wof a b d X Y + eval (ptOf a b d B C X Y) (errN 1)‖ <
      ‖(1 / 2 : C7) * Lof a b d B C X Y ^ 2‖ := by
    rw [hlead]
    exact hrest
  have e : cVal 1 (Lof a b d B C X Y) (Tof a b d X Y) (Wof a b d X Y) +
      eval (ptOf a b d B C X Y) (errN 1) =
      (1 / 2 : C7) * Lof a b d B C X Y ^ 2 + (3 * Lof a b d B C X Y * Tof a b d X Y +
        15 / 2 * Tof a b d X Y ^ 2 + 3 * Wof a b d X Y + eval (ptOf a b d B C X Y) (errN 1)) := by
    rw [cVal_one]
    ring
  have hval : ‖(a + X) ^ 3 * (hessDet a b d X Y ^ 3 * r)‖ = R ^ 2 := by
    rw [w1, e, ultra_norm_add_of_lt hlt, hlead]
  -- but `‖r‖ ≤ β²`
  have hrβ : ‖r‖ ≤ β ^ 2 := by
    have e2 : ‖r‖ = β ^ 2 * ‖θ ^ 2 * r‖ := by
      rw [norm_mul, norm_pow, ← mul_assoc, ← mul_pow, mul_comm β, hθ, one_pow, one_mul]
    rw [e2]
    have h := mul_le_mul_of_nonneg_left hr (sq_nonneg β)
    rwa [mul_one] at h
  have hsmall : ‖(a + X) ^ 3 * (hessDet a b d X Y ^ 3 * r)‖ ≤
      R ^ 2 * ‖hessDet a b d X Y‖ := by
    rw [norm_mul, norm_pow, uh, one_pow, one_mul, norm_mul, norm_pow, hRd]
    have h := mul_le_mul_of_nonneg_left hrβ (pow_nonneg (norm_nonneg (hessDet a b d X Y)) 3)
    calc ‖hessDet a b d X Y‖ ^ 3 * ‖r‖ ≤ ‖hessDet a b d X Y‖ ^ 3 * β ^ 2 := h
      _ = (‖hessDet a b d X Y‖ * β) ^ 2 * ‖hessDet a b d X Y‖ := by ring
  rw [hval] at hsmall
  linarith

end NahmDR.Con23
