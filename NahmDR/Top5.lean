import NahmDR.Univ5Data
import NahmDR.Univ5Calc
import NahmDR.UFlat

/-!
# The leading shift forms at a point with a shift pole

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 22.2 and
22.4. For an arbitrary matrix `A = (a, b; b, d)` the coefficient numerator `Ψⱼ` is a polynomial
of degree `j + 1` in the shifts `B, C`. This file isolates its part of top shift degree, as a
sublist of the universal `Ψⱼ` of `Univ5Defs.lean`, and proves the residue equation it satisfies
at a determinant-unit point with a shift pole.

* `sPart n p`, `sRest n p`: the terms of shift degree `n` and the other terms;
  `eval_split`, `eval_scaleBC_sPart` (the part of degree `n` is homogeneous of degree `n`).
* `top_form_le`: if `p` vanishes at a point whose shifts are at most `β > 1`, the other
  variables are integral and the terms of lower shift degree have norm at most `β^j`, then the
  top part at the shifts scaled by `θ`, `‖θ‖ β = 1`, has norm at most `‖θ‖`.
* `uval5`: the point of the universal calculator for `(a, b, d; B, C; X, Y)`.
* `psi_top_le`: let `a, b, d, X, Y` be integral in `ℂ₇`, `D ≠ 0`, `‖B‖, ‖C‖ ≤ β`, `β > 1`,
  `‖θ‖ β = 1`. If `Ψⱼ = 0` (`j = 2, 3, 4`), the top part of the universal `Ψⱼ` at the shifts
  `(θB, θC)` has norm at most `‖θ‖ < 1`. In the residue field these are the equations
  `Q_{2,3} = Q_{3,4} = Q_{4,5} = 0` of the leading-support calculation, up to the unit `Dʲ⁺¹`.

No new computation: the integrality and the degree bound of the universal `Ψ₂, Ψ₃, Ψ₄` are the
check `intChk5` of `Univ5Data.lean`. The cases `j = 1` (integrality of `Ψ₁`) and `j = 5` (a
single `7` in the denominators, at shift degree `0`) need one more check on the same data and
are not in this file.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5

namespace NahmDR.Top5

/-- The shift degree of a monomial: the exponents of `B` and `C` (variables `6, 7`). -/
def sdeg (m : Mon) : ℕ := m.getD 6 0 + m.getD 7 0

/-- The part of shift degree `n`. -/
def sPart (n : ℕ) (p : QPoly) : QPoly := p.filter fun t => decide (sdeg t.1 = n)

/-- The other terms. -/
def sRest (n : ℕ) (p : QPoly) : QPoly := p.filter fun t => !decide (sdeg t.1 = n)

/-! ## Splitting and scaling -/

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem eval_split (v : ℕ → R) (n : ℕ) :
    ∀ p : QPoly, eval v p = eval v (sPart n p) + eval v (sRest n p)
  | [] => by simp [sPart, sRest]
  | (m, c) :: p => by
    have ih := eval_split v n p
    by_cases h : sdeg m = n
    · have e1 : sPart n ((m, c) :: p) = (m, c) :: sPart n p := by simp [sPart, h]
      have e2 : sRest n ((m, c) :: p) = sRest n p := by simp [sRest, h]
      rw [e1, e2, eval_cons, eval_cons, ih]
      ring
    · have e1 : sPart n ((m, c) :: p) = sPart n p := by simp [sPart, h]
      have e2 : sRest n ((m, c) :: p) = (m, c) :: sRest n p := by simp [sRest, h]
      rw [e1, e2, eval_cons, eval_cons, ih]
      ring

/-- Scale the shift variables by `θ`. -/
def scaleBC (θ : R) (w : ℕ → R) : ℕ → R :=
  Function.update (Function.update w 6 (θ * w 6)) 7 (θ * w 7)

theorem evalMon_scaleBC (θ : R) (w : ℕ → R) (m : Mon) :
    evalMon (scaleBC θ w) m = θ ^ sdeg m * evalMon w m := by
  have h76 : (6 : ℕ) ≠ 7 := by norm_num
  rw [scaleBC, evalMon_update, evalMon_update, getD_set_ne m 7 6 0 h76, evalMon_extract w m 7,
    evalMon_extract w (m.set 7 0) 6, getD_set_ne m 7 6 0 h76, sdeg]
  ring

/-- **The part of shift degree `n` is homogeneous of degree `n` in the shifts.** -/
theorem eval_scaleBC_sPart (θ : R) (w : ℕ → R) (n : ℕ) :
    ∀ p : QPoly, eval (scaleBC θ w) (sPart n p) = θ ^ n * eval w (sPart n p)
  | [] => by simp [sPart]
  | (m, c) :: p => by
    have ih := eval_scaleBC_sPart θ w n p
    by_cases h : sdeg m = n
    · have e1 : sPart n ((m, c) :: p) = (m, c) :: sPart n p := by simp [sPart, h]
      rw [e1, eval_cons, eval_cons, ih, evalMon_scaleBC, h]
      ring
    · have e1 : sPart n ((m, c) :: p) = sPart n p := by simp [sPart, h]
      rw [e1, ih]

end Alg

/-! ## Bounds in `ℂ₇` -/

/-- A monomial at a point whose shift variables are bounded by `β`. -/
theorem norm_evalMon_le_pow {w : ℕ → C7} {β : ℝ} (hβ : 1 ≤ β)
    (hw : ∀ k, k ≠ 6 → k ≠ 7 → ‖w k‖ ≤ 1) (h6 : ‖w 6‖ ≤ β) (h7 : ‖w 7‖ ≤ β) (m : Mon) :
    ‖evalMon w m‖ ≤ β ^ sdeg m := by
  have h76 : (6 : ℕ) ≠ 7 := by norm_num
  have h67 : (7 : ℕ) ≠ 6 := by norm_num
  have hβ0 : 0 ≤ β := by linarith
  have x : evalMon w m =
      w 7 ^ m.getD 7 0 * (w 6 ^ m.getD 6 0 * evalMon w ((m.set 7 0).set 6 0)) := by
    rw [evalMon_extract w m 7, evalMon_extract w (m.set 7 0) 6, getD_set_ne m 7 6 0 h76]
  -- the remaining monomial does not involve the shift variables
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℕ → C7, w0 = Function.update (Function.update w 6 1) 7 1 :=
    ⟨_, rfl⟩
  have hw0le : ∀ i, ‖w0 i‖ ≤ 1 := by
    intro i
    rw [hw0]
    by_cases i7 : i = 7
    · rw [i7, Function.update_self]
      exact le_of_eq norm_one
    · rw [Function.update_of_ne i7]
      by_cases i6 : i = 6
      · rw [i6, Function.update_self]
        exact le_of_eq norm_one
      · rw [Function.update_of_ne i6]
        exact hw i i6 i7
  have y : evalMon w ((m.set 7 0).set 6 0) = evalMon w0 ((m.set 7 0).set 6 0) := by
    refine evalMon_congr _ fun k hk => ?_
    have k6 : k ≠ 6 := by
      rintro rfl
      exact hk (getD_set_self _ _)
    have k7 : k ≠ 7 := by
      rintro rfl
      apply hk
      rw [getD_set_ne (m.set 7 0) 6 7 0 h67]
      exact getD_set_self m 7
    rw [hw0, Function.update_of_ne k7, Function.update_of_ne k6]
  have z : ‖evalMon w ((m.set 7 0).set 6 0)‖ ≤ 1 := by
    rw [y]
    exact norm_evalMonAux_le_one hw0le _ 0
  rw [x, norm_mul, norm_mul, norm_pow, norm_pow, sdeg]
  calc ‖w 7‖ ^ m.getD 7 0 * (‖w 6‖ ^ m.getD 6 0 * ‖evalMon w ((m.set 7 0).set 6 0)‖)
      ≤ β ^ m.getD 7 0 * (β ^ m.getD 6 0 * 1) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h7 _)
          (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h6 _) z (norm_nonneg _)
            (pow_nonneg hβ0 _))
          (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) (pow_nonneg hβ0 _)
    _ = β ^ (m.getD 6 0 + m.getD 7 0) := by ring

theorem norm_eval_le_of_terms {w : ℕ → C7} {M : ℝ} (hM : 0 ≤ M) :
    ∀ p : QPoly, (∀ t ∈ p, ‖algebraMap ℚ C7 t.2‖ * ‖evalMon w t.1‖ ≤ M) → ‖eval w p‖ ≤ M
  | [], _ => by
    rw [eval_nil, norm_zero]
    exact hM
  | (m, c) :: p, h => by
    rw [eval_cons]
    refine FlatExtra.nle_add ?_
      (norm_eval_le_of_terms hM p fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [norm_mul]
    exact h (m, c) (by simp)

/-- **The top form is small.** If `p` vanishes at `w`, the shift variables are at most `β` and
`‖θ‖ β = 1`, then the part of shift degree `j + 1`, at the scaled shifts, is at most `‖θ‖`. -/
theorem top_form_le (j : ℕ) (p : QPoly) {w : ℕ → C7} {θ : C7} {β : ℝ} (hβ : 1 < β)
    (hθ : ‖θ‖ * β = 1) (hw : ∀ k, k ≠ 6 → k ≠ 7 → ‖w k‖ ≤ 1) (h6 : ‖w 6‖ ≤ β)
    (h7 : ‖w 7‖ ≤ β)
    (hterm : ∀ t ∈ p, sdeg t.1 ≠ j + 1 → ‖algebraMap ℚ C7 t.2‖ * β ^ sdeg t.1 ≤ β ^ j)
    (h0 : eval w p = 0) :
    ‖eval (scaleBC θ w) (sPart (j + 1) p)‖ ≤ ‖θ‖ := by
  have hβ0 : 0 < β := by linarith
  have hsplit := eval_split w (j + 1) p
  rw [h0] at hsplit
  have htop : eval w (sPart (j + 1) p) = -eval w (sRest (j + 1) p) := by
    linear_combination (-1 : C7) * hsplit
  have hrest : ‖eval w (sRest (j + 1) p)‖ ≤ β ^ j := by
    refine norm_eval_le_of_terms (pow_nonneg hβ0.le j) _ fun t ht => ?_
    have hm : t ∈ p ∧ (!decide (sdeg t.1 = j + 1)) = true := by
      unfold sRest at ht
      exact List.mem_filter.mp ht
    have hne : sdeg t.1 ≠ j + 1 := by
      intro he
      have h2 := hm.2
      rw [he] at h2
      simp at h2
    calc ‖algebraMap ℚ C7 t.2‖ * ‖evalMon w t.1‖
        ≤ ‖algebraMap ℚ C7 t.2‖ * β ^ sdeg t.1 :=
          mul_le_mul_of_nonneg_left (norm_evalMon_le_pow hβ.le hw h6 h7 t.1) (norm_nonneg _)
      _ ≤ β ^ j := hterm t hm.1 hne
  rw [eval_scaleBC_sPart, htop, norm_mul, norm_neg, norm_pow]
  calc ‖θ‖ ^ (j + 1) * ‖eval w (sRest (j + 1) p)‖ ≤ ‖θ‖ ^ (j + 1) * β ^ j :=
        mul_le_mul_of_nonneg_left hrest (pow_nonneg (norm_nonneg _) _)
    _ = ‖θ‖ * (‖θ‖ * β) ^ j := by ring
    _ = ‖θ‖ := by rw [hθ, one_pow, mul_one]

/-! ## The point of the universal calculator -/

section Point

variable {F : Type*} [Field F] [CharZero F]

/-- The values of the universal variables at a matrix, shifts and a point. -/
def uval5 (a b d B C X Y : F) (i : ℕ) : F :=
  if i = 2 then hessDet a b d X Y else if i = 3 then d + Y else if i = 4 then -b else
    if i = 5 then a + X else if i = 6 then B else if i = 7 then C else
      if 8 ≤ i ∧ i ≤ 18 then evalP (i - 8) X else
        if 19 ≤ i ∧ i ≤ 29 then evalP (i - 19) Y else 0

theorem uv2 (a b d B C X Y : F) : uval5 a b d B C X Y 2 = hessDet a b d X Y := by
  simp [uval5]

theorem uv3 (a b d B C X Y : F) : uval5 a b d B C X Y 3 = d + Y := by simp [uval5]

theorem uv4 (a b d B C X Y : F) : uval5 a b d B C X Y 4 = -b := by simp [uval5]

theorem uv5 (a b d B C X Y : F) : uval5 a b d B C X Y 5 = a + X := by simp [uval5]

theorem uv6 (a b d B C X Y : F) : uval5 a b d B C X Y 6 = B := by simp [uval5]

theorem uv7 (a b d B C X Y : F) : uval5 a b d B C X Y 7 = C := by simp [uval5]

theorem uv_P (a b d B C X Y : F) {i : ℕ} (h1 : 8 ≤ i) (h2 : i ≤ 18) :
    uval5 a b d B C X Y i = evalP (i - 8) X := by
  rw [uval5, if_neg (show i ≠ 2 by omega), if_neg (show i ≠ 3 by omega),
    if_neg (show i ≠ 4 by omega), if_neg (show i ≠ 5 by omega), if_neg (show i ≠ 6 by omega),
    if_neg (show i ≠ 7 by omega), if_pos (show 8 ≤ i ∧ i ≤ 18 from ⟨h1, h2⟩)]

theorem uv_Q (a b d B C X Y : F) {i : ℕ} (h1 : 19 ≤ i) (h2 : i ≤ 29) :
    uval5 a b d B C X Y i = evalP (i - 19) Y := by
  rw [uval5, if_neg (show i ≠ 2 by omega), if_neg (show i ≠ 3 by omega),
    if_neg (show i ≠ 4 by omega), if_neg (show i ≠ 5 by omega), if_neg (show i ≠ 6 by omega),
    if_neg (show i ≠ 7 by omega), if_neg (show ¬(8 ≤ i ∧ i ≤ 18) by omega),
    if_pos (show 19 ≤ i ∧ i ≤ 29 from ⟨h1, h2⟩)]

theorem uv_out (a b d B C X Y : F) {i : ℕ} (h : i < 2 ∨ 29 < i) :
    uval5 a b d B C X Y i = 0 := by
  rw [uval5, if_neg (show i ≠ 2 by omega), if_neg (show i ≠ 3 by omega),
    if_neg (show i ≠ 4 by omega), if_neg (show i ≠ 5 by omega), if_neg (show i ≠ 6 by omega),
    if_neg (show i ≠ 7 by omega), if_neg (show ¬(8 ≤ i ∧ i ≤ 18) by omega),
    if_neg (show ¬(19 ≤ i ∧ i ≤ 29) by omega)]

/-- The point is a point of the universal calculator. -/
theorem uval5_UVal (a b d B C X Y : F) : UVal5 (uval5 a b d B C X Y) a b d B C X Y := by
  refine ⟨uv2 _ _ _ _ _ _ _, uv3 _ _ _ _ _ _ _, uv4 _ _ _ _ _ _ _, uv5 _ _ _ _ _ _ _,
    uv6 _ _ _ _ _ _ _, uv7 _ _ _ _ _ _ _, ?_, ?_⟩
  · intro k hk
    rw [uv_P a b d B C X Y (show 8 ≤ 8 + k by omega) (show 8 + k ≤ 18 by omega),
      Nat.add_sub_cancel_left]
  · intro k hk
    rw [uv_Q a b d B C X Y (show 19 ≤ 19 + k by omega) (show 19 + k ≤ 29 by omega),
      Nat.add_sub_cancel_left]

/-- Off the shift variables the point does not depend on the shifts. -/
theorem uval5_congr (a b d X Y : F) {B C B' C' : F} {i : ℕ} (h6 : i ≠ 6) (h7 : i ≠ 7) :
    uval5 a b d B C X Y i = uval5 a b d B' C' X Y i := by
  unfold uval5
  rw [if_neg h6, if_neg h7, if_neg h6, if_neg h7]

theorem scaleBC_uval5 (θ a b d B C X Y : F) :
    scaleBC θ (uval5 a b d B C X Y) = uval5 a b d (θ * B) (θ * C) X Y := by
  funext i
  unfold scaleBC
  by_cases h7 : i = 7
  · rw [h7, Function.update_self, uv7, uv7]
  · rw [Function.update_of_ne h7]
    by_cases h6 : i = 6
    · rw [h6, Function.update_self, uv6, uv6]
    · rw [Function.update_of_ne h6]
      exact uval5_congr a b d X Y h6 h7

end Point

theorem norm_uval5_le {a b d B C X Y : C7} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ∀ k, k ≠ 6 → k ≠ 7 → ‖uval5 a b d B C X Y k‖ ≤ 1 := by
  intro k k6 k7
  have h1 : ‖a + X‖ ≤ 1 := FlatExtra.nle_add ha hX
  have h2 : ‖d + Y‖ ≤ 1 := FlatExtra.nle_add hd hY
  have hD : ‖hessDet a b d X Y‖ ≤ 1 := by
    rw [hessDet, sub_eq_add_neg]
    refine FlatExtra.nle_add ?_ ?_
    · rw [norm_mul]
      exact mul_le_one₀ h1 (norm_nonneg _) h2
    · rw [norm_neg, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hb
  have hcases : k < 2 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ (8 ≤ k ∧ k ≤ 18) ∨
      (19 ≤ k ∧ k ≤ 29) ∨ 29 < k := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · rw [uv_out a b d B C X Y (Or.inl h), norm_zero]
    exact zero_le_one
  · rw [h, uv2]
    exact hD
  · rw [h, uv3]
    exact h2
  · rw [h, uv4, norm_neg]
    exact hb
  · rw [h, uv5]
    exact h1
  · rw [uv_P a b d B C X Y h.1 h.2]
    exact UFlat.evalP_le hX _
  · rw [uv_Q a b d B C X Y h.1 h.2]
    exact UFlat.evalP_le hY _
  · rw [uv_out a b d B C X Y (Or.inr h), norm_zero]
    exact zero_le_one

/-! ## The residue equations -/

theorem int5_facts (h : intChk5 Psi5s = true) {j : ℕ} (hj : j ∈ [2, 3, 4]) :
    ∀ t ∈ get Psi5s j, ¬ 7 ∣ t.2.den ∧ t.1.getD 6 0 + t.1.getD 7 0 ≤ j + 1 := by
  intro t ht
  have h1 : (decide (¬ 7 ∣ t.2.den) && decide (t.1.getD 6 0 + t.1.getD 7 0 ≤ j + 1)) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp h j hj) t ht
  rw [Bool.and_eq_true] at h1
  exact ⟨of_decide_eq_true h1.1, of_decide_eq_true h1.2⟩

/-- **The residue equation of `Ψⱼ = 0` at a point with a shift pole**, `j = 2, 3, 4`: the part
of top shift degree of the universal `Ψⱼ`, at the shifts `(θB, θC)`, is at most `‖θ‖`. -/
theorem psi_top_le {a b d B C X Y θ : C7} {β : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hd : ‖d‖ ≤ 1) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (hD : hessDet a b d X Y ≠ 0) (hβ : 1 < β)
    (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4)
    (hPsi : Psi a b d B C X Y j = 0) :
    ‖eval (uval5 a b d (θ * B) (θ * C) X Y) (sPart (j + 1) (get Psi5s j))‖ ≤ ‖θ‖ := by
  obtain ⟨hdeg, hint, -, -⟩ := univ5_split
  have hj' : j ∈ [2, 3, 4] := by rcases hj with rfl | rfl | rfl <;> simp
  have hj1 : 1 ≤ j := by rcases hj with rfl | rfl | rfl <;> norm_num
  have hj5 : j ≤ 5 := by rcases hj with rfl | rfl | rfl <;> norm_num
  have hβ0 : 0 ≤ β := by linarith
  have h0 : eval (uval5 a b d B C X Y) (get Psi5s j) = 0 := by
    rw [eval_Psi5 _ (uval5_UVal a b d B C X Y) hD hdeg hj1 hj5, hPsi]
  have h6 : ‖uval5 a b d B C X Y 6‖ ≤ β := by
    rw [uv6]
    exact hB
  have h7 : ‖uval5 a b d B C X Y 7‖ ≤ β := by
    rw [uv7]
    exact hC
  rw [← scaleBC_uval5]
  refine top_form_le j (get Psi5s j) hβ hθ (norm_uval5_le ha hb hd hX hY) h6 h7 ?_ h0
  intro t ht hne
  obtain ⟨hden, hdg⟩ := int5_facts hint hj' t ht
  have hle : sdeg t.1 ≤ j := by
    unfold sdeg at hne ⊢
    omega
  calc ‖algebraMap ℚ C7 t.2‖ * β ^ sdeg t.1 ≤ 1 * β ^ j :=
        mul_le_mul (UTop.norm_coeff_le hden) (pow_le_pow_right₀ hβ.le hle)
          (pow_nonneg hβ0 _) zero_le_one
    _ = β ^ j := one_mul _

end NahmDR.Top5
