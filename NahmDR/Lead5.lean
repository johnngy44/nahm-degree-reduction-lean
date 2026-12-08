import NahmDR.Top5Data

/-!
# The equations of orders one to five on the shift chart

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 22.4 and
22.5. Let `A = (a, b; b, d)` be integral in `ℂ₇`, let `X, Y` be integral with `D ≠ 0`, and let
the shifts have a pole: `‖B‖, ‖C‖ ≤ β`, `β > 1`, `‖θ‖ β = 1`. Put `(u, v) = (θB, θC)`. The
equation of order `j` on the shift chart is `θ^{j+1} Ψⱼ`, a polynomial in `u, v` and `θ`.

* `psi_expand5`: for `j = 1, …, 5` (and `β ≥ 7` if `j = 5`),

    `‖topⱼ(u, v) + θ · subⱼ(u, v) - θ^{j+1} Ψⱼ‖ ≤ ‖θ‖²`,

  where `topⱼ`, `subⱼ` are the literals `tops`, `subs` of `Top5Defs.lean`: the parts of shift
  degree `j + 1` and `j` of the universal `Ψⱼ`. These are the leading and the first normal
  terms of Section 22.5; the parts of lower shift degree are of order `θ²`. For `j = 5` the
  shift-free part has a `7` in its denominators and contributes at most `7‖θ‖⁶ ≤ ‖θ‖⁵`.
* `tops_sub_le`: the same to first order, `‖topⱼ(u, v) - θ^{j+1} Ψⱼ‖ ≤ ‖θ‖`.
* `top_le_of_psi_zero`, `top_one_le`: the residue equations of the leading-support calculation,
  `‖topⱼ(u, v)‖ ≤ ‖θ‖` if `Ψⱼ = 0`, and `‖top₁(u, v) - θ² r D³‖ ≤ ‖θ‖` if `λ₁ = r`.

Here `top₁ = D² Q_{1,2}` and `topⱼ = D^{j+1} Q_{j,j+1}` in the notation of the paper. The
inputs are the checks of `Univ5Data.lean` and `Top5Data.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5

namespace NahmDR.Lead5

/-- The terms of shift degree below `n`. -/
def sLow (n : ℕ) (p : QPoly) : QPoly := p.filter fun t => decide (sdeg t.1 < n)

/-! ## The three parts of a polynomial -/

theorem sPart_cons_pos {n : ℕ} {m : Mon} (c : ℚ) (p : QPoly) (h : sdeg m = n) :
    sPart n ((m, c) :: p) = (m, c) :: sPart n p := by
  simp [sPart, h]

theorem sPart_cons_neg {n : ℕ} {m : Mon} (c : ℚ) (p : QPoly) (h : sdeg m ≠ n) :
    sPart n ((m, c) :: p) = sPart n p := by
  simp [sPart, h]

theorem sLow_cons_pos {n : ℕ} {m : Mon} (c : ℚ) (p : QPoly) (h : sdeg m < n) :
    sLow n ((m, c) :: p) = (m, c) :: sLow n p := by
  simp [sLow, h]

theorem sLow_cons_neg {n : ℕ} {m : Mon} (c : ℚ) (p : QPoly) (h : ¬ sdeg m < n) :
    sLow n ((m, c) :: p) = sLow n p := by
  simp [sLow, h]

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem eval_of_sub (v : ℕ → R) {p q : QPoly} (h : sub p q = []) : eval v p = eval v q := by
  have e := congrArg (eval v) h
  rw [eval_sub, eval_nil] at e
  exact sub_eq_zero.mp e

/-- A polynomial of shift degree at most `n + 1` is the sum of its parts of degree `n + 1`, of
degree `n` and of degree below `n`. -/
theorem eval_split3 (v : ℕ → R) (n : ℕ) :
    ∀ p : QPoly, (∀ t ∈ p, sdeg t.1 ≤ n + 1) →
      eval v p = eval v (sPart (n + 1) p) + eval v (sPart n p) + eval v (sLow n p)
  | [], _ => by simp [sPart, sLow]
  | (m, c) :: p, h => by
    have ih := eval_split3 v n p fun t ht => h t (List.mem_cons_of_mem _ ht)
    have hm : sdeg m ≤ n + 1 := h (m, c) (by simp)
    have hcases : sdeg m = n + 1 ∨ sdeg m = n ∨ sdeg m < n := by omega
    rcases hcases with h1 | h1 | h1
    · have n2 : sdeg m ≠ n := by omega
      have n3 : ¬ sdeg m < n := by omega
      rw [sPart_cons_pos c p h1, sPart_cons_neg c p n2, sLow_cons_neg c p n3, eval_cons,
        eval_cons, ih]
      ring
    · have n1 : sdeg m ≠ n + 1 := by omega
      have n3 : ¬ sdeg m < n := by omega
      rw [sPart_cons_neg c p n1, sPart_cons_pos c p h1, sLow_cons_neg c p n3, eval_cons,
        eval_cons, ih]
      ring
    · have n1 : sdeg m ≠ n + 1 := by omega
      have n2 : sdeg m ≠ n := by omega
      rw [sPart_cons_neg c p n1, sPart_cons_neg c p n2, sLow_cons_pos c p h1, eval_cons,
        eval_cons, ih]
      ring

end Alg

/-! ## The scaled expansion -/

section Scaled

variable {w : ℕ → C7} {θ : C7} {β : ℝ}

/-- **First order.** If the terms of `p` of shift degree other than `j + 1` are at most `β^j`,
then `θ^{j+1} p(B, C)` is its top part at `(θB, θC)`, up to `‖θ‖`. -/
theorem top_form_sub_le (j : ℕ) (p : QPoly) (hβ : 1 < β) (hθ : ‖θ‖ * β = 1)
    (hw : ∀ k, k ≠ 6 → k ≠ 7 → ‖w k‖ ≤ 1) (h6 : ‖w 6‖ ≤ β) (h7 : ‖w 7‖ ≤ β)
    (hterm : ∀ t ∈ p, sdeg t.1 ≠ j + 1 → ‖algebraMap ℚ C7 t.2‖ * β ^ sdeg t.1 ≤ β ^ j) :
    ‖eval (scaleBC θ w) (sPart (j + 1) p) - θ ^ (j + 1) * eval w p‖ ≤ ‖θ‖ := by
  have hβ0 : 0 < β := by linarith
  have hsplit := eval_split w (j + 1) p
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
  have key : eval (scaleBC θ w) (sPart (j + 1) p) - θ ^ (j + 1) * eval w p =
      -(θ ^ (j + 1) * eval w (sRest (j + 1) p)) := by
    rw [eval_scaleBC_sPart, hsplit]
    ring
  rw [key, norm_neg, norm_mul, norm_pow]
  calc ‖θ‖ ^ (j + 1) * ‖eval w (sRest (j + 1) p)‖ ≤ ‖θ‖ ^ (j + 1) * β ^ j :=
        mul_le_mul_of_nonneg_left hrest (pow_nonneg (norm_nonneg _) _)
    _ = ‖θ‖ * (‖θ‖ * β) ^ j := by ring
    _ = ‖θ‖ := by rw [hθ, one_pow, mul_one]

/-- **Second order.** If `p` has shift degree at most `j + 1` and its terms of shift degree
below `j` are at most `β^{j-1}`, then `θ^{j+1} p(B, C)` is `top + θ · sub` at `(θB, θC)`, up
to `‖θ‖²`. -/
theorem scaled_expand {j : ℕ} (hj : 1 ≤ j) (p : QPoly) (hβ : 1 < β) (hθ : ‖θ‖ * β = 1)
    (hw : ∀ k, k ≠ 6 → k ≠ 7 → ‖w k‖ ≤ 1) (h6 : ‖w 6‖ ≤ β) (h7 : ‖w 7‖ ≤ β)
    (hdeg : ∀ t ∈ p, sdeg t.1 ≤ j + 1)
    (hterm : ∀ t ∈ p, sdeg t.1 < j → ‖algebraMap ℚ C7 t.2‖ * β ^ sdeg t.1 ≤ β ^ (j - 1)) :
    ‖eval (scaleBC θ w) (sPart (j + 1) p) + θ * eval (scaleBC θ w) (sPart j p) -
        θ ^ (j + 1) * eval w p‖ ≤ ‖θ‖ ^ 2 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hterm
  have hβ0 : 0 < β := by linarith
  have hs := eval_split3 w (i + 1) p hdeg
  have e1 := eval_scaleBC_sPart θ w (i + 1 + 1) p
  have e2 := eval_scaleBC_sPart θ w (i + 1) p
  have hlow : ‖eval w (sLow (i + 1) p)‖ ≤ β ^ i := by
    refine norm_eval_le_of_terms (pow_nonneg hβ0.le i) _ fun t ht => ?_
    have hm : t ∈ p ∧ decide (sdeg t.1 < i + 1) = true := by
      unfold sLow at ht
      exact List.mem_filter.mp ht
    calc ‖algebraMap ℚ C7 t.2‖ * ‖evalMon w t.1‖
        ≤ ‖algebraMap ℚ C7 t.2‖ * β ^ sdeg t.1 :=
          mul_le_mul_of_nonneg_left (norm_evalMon_le_pow hβ.le hw h6 h7 t.1) (norm_nonneg _)
      _ ≤ β ^ i := hterm t hm.1 (of_decide_eq_true hm.2)
  have key : eval (scaleBC θ w) (sPart (i + 1 + 1) p) +
      θ * eval (scaleBC θ w) (sPart (i + 1) p) - θ ^ (i + 1 + 1) * eval w p =
      -(θ ^ (i + 1 + 1) * eval w (sLow (i + 1) p)) := by
    rw [e1, e2, hs]
    ring
  rw [key, norm_neg, norm_mul, norm_pow]
  calc ‖θ‖ ^ (i + 1 + 1) * ‖eval w (sLow (i + 1) p)‖ ≤ ‖θ‖ ^ (i + 1 + 1) * β ^ i :=
        mul_le_mul_of_nonneg_left hlow (pow_nonneg (norm_nonneg _) _)
    _ = ‖θ‖ ^ 2 * (‖θ‖ * β) ^ i := by ring
    _ = ‖θ‖ ^ 2 := by rw [hθ, one_pow, mul_one]

end Scaled

/-! ## The facts from the checks -/

theorem part_facts (h : partChk Psi5s = true) {j : ℕ} (hj : j ∈ [1, 2, 3, 4, 5]) :
    sub (sPart (j + 1) (get Psi5s j)) (get tops j) = [] ∧
      sub (sPart j (get Psi5s j)) (get subs j) = [] := by
  have h1 : (decide (sub (sPart (j + 1) (get Psi5s j)) (get tops j) = []) &&
      decide (sub (sPart j (get Psi5s j)) (get subs j) = [])) = true :=
    List.all_eq_true.mp h j hj
  rw [Bool.and_eq_true] at h1
  exact ⟨of_decide_eq_true h1.1, of_decide_eq_true h1.2⟩

theorem int1_facts (h : int1Chk Psi5s = true) :
    ∀ t ∈ get Psi5s 1, ¬ 7 ∣ t.2.den ∧ sdeg t.1 ≤ 2 := by
  intro t ht
  have h1 : (decide (¬ 7 ∣ t.2.den) && decide (sdeg t.1 ≤ 2)) = true :=
    List.all_eq_true.mp h t ht
  rw [Bool.and_eq_true] at h1
  exact ⟨of_decide_eq_true h1.1, of_decide_eq_true h1.2⟩

theorem den5_facts (h : den5Chk Psi5s = true) : ∀ t ∈ get Psi5s 5, ¬ 7 ∣ (7 * t.2).den := by
  intro t ht
  have h1 : decide (¬ 7 ∣ (7 * t.2).den) = true := List.all_eq_true.mp h t ht
  exact of_decide_eq_true h1

theorem den5c_facts (h : denChk5 Psi5s = true) :
    ∀ t ∈ get Psi5s 5, sdeg t.1 ≤ 6 ∧ (sdeg t.1 = 0 ∨ ¬ 7 ∣ t.2.den) := by
  intro t ht
  have h1 : (decide (t.1.getD 6 0 + t.1.getD 7 0 ≤ 6) && decide (¬ 49 ∣ t.2.den) &&
      (decide (t.1.getD 6 0 + t.1.getD 7 0 = 0) || decide (¬ 7 ∣ t.2.den))) = true :=
    List.all_eq_true.mp h t ht
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h1
  refine ⟨of_decide_eq_true h1.1.1, ?_⟩
  rcases h1.2 with h2 | h2
  · exact Or.inl (of_decide_eq_true h2)
  · exact Or.inr (of_decide_eq_true h2)

/-- A coefficient `c` with `7c` integral has norm at most `7`. -/
theorem norm_coeff_le_seven {c : ℚ} (hc : ¬ 7 ∣ (7 * c).den) : ‖algebraMap ℚ C7 c‖ ≤ 7 := by
  have h := UTop.norm_coeff_le hc
  have e7 : algebraMap ℚ C7 7 = 7 := by
    rw [algebraMap_F]
    norm_num
  have e : algebraMap ℚ C7 (7 * c) = 7 * algebraMap ℚ C7 c := by
    rw [map_mul, e7]
  rw [e, norm_mul, C7.norm_seven] at h
  have h7 : (0 : ℝ) < 7 := by norm_num
  calc ‖algebraMap ℚ C7 c‖ = 7 * (7⁻¹ * ‖algebraMap ℚ C7 c‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ h7.ne', one_mul]
    _ ≤ 7 * 1 := mul_le_mul_of_nonneg_left h h7.le
    _ = 7 := mul_one 7

/-- The terms of the universal `Ψⱼ`, `j ≤ 5`: the shift degree is at most `j + 1`; the
coefficient is `7`-integral, except in the shift-free part of `Ψ₅`, where `7c` is. -/
theorem term_facts {j : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) :
    ∀ t ∈ get Psi5s j, sdeg t.1 ≤ j + 1 ∧
      (¬ 7 ∣ t.2.den ∨ (j = 5 ∧ sdeg t.1 = 0 ∧ ¬ 7 ∣ (7 * t.2).den)) := by
  obtain ⟨-, hint, hden, -⟩ := univ5_split
  obtain ⟨-, h1, h5⟩ := top5_split
  intro t ht
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨x, y⟩ := int1_facts h1 t ht
    exact ⟨y, Or.inl x⟩
  · obtain ⟨x, y⟩ := int5_facts hint (j := 2) (by simp) t ht
    exact ⟨y, Or.inl x⟩
  · obtain ⟨x, y⟩ := int5_facts hint (j := 3) (by simp) t ht
    exact ⟨y, Or.inl x⟩
  · obtain ⟨x, y⟩ := int5_facts hint (j := 4) (by simp) t ht
    exact ⟨y, Or.inl x⟩
  · obtain ⟨x, y⟩ := den5c_facts hden t ht
    rcases y with y | y
    · exact ⟨x, Or.inr ⟨rfl, y, den5_facts h5 t ht⟩⟩
    · exact ⟨x, Or.inl y⟩

/-- A term of the universal `Ψⱼ` of shift degree at most `n` is at most `β^n` (`n ≥ 1` and
`β ≥ 7` if `j = 5`). -/
theorem coeff_pow_le {j : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) {β : ℝ} (hβ : 1 ≤ β)
    (h7 : j = 5 → 7 ≤ β) {t : Mon × ℚ} (ht : t ∈ get Psi5s j) {n : ℕ} (hn : sdeg t.1 ≤ n)
    (hn1 : j = 5 → 1 ≤ n) :
    ‖algebraMap ℚ C7 t.2‖ * β ^ sdeg t.1 ≤ β ^ n := by
  have hβ0 : 0 ≤ β := by linarith
  rcases (term_facts hj t ht).2 with hc | ⟨h5, h0, hc⟩
  · calc ‖algebraMap ℚ C7 t.2‖ * β ^ sdeg t.1 ≤ 1 * β ^ n :=
          mul_le_mul (UTop.norm_coeff_le hc) (pow_le_pow_right₀ hβ hn) (pow_nonneg hβ0 _)
            zero_le_one
      _ = β ^ n := one_mul _
  · rw [h0, pow_zero, mul_one]
    calc ‖algebraMap ℚ C7 t.2‖ ≤ 7 := norm_coeff_le_seven hc
      _ ≤ β := h7 h5
      _ = β ^ 1 := (pow_one β).symm
      _ ≤ β ^ n := pow_le_pow_right₀ hβ (hn1 h5)

/-! ## The equations on the shift chart -/

section Chart

variable {a b d B C X Y θ : C7} {β : ℝ}

/-- **The expansion of `θ^{j+1} Ψⱼ` on the shift chart**, `j = 1, …, 5`: the leading form and
the first normal term, up to `‖θ‖²`. -/
theorem psi_expand5 (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hd : ‖d‖ ≤ 1) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1)
    (hD : hessDet a b d X Y ≠ 0) (hβ : 1 < β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β)
    {j : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) (h7 : j = 5 → 7 ≤ β) :
    ‖eval (uval5 a b d (θ * B) (θ * C) X Y) (get tops j) +
        θ * eval (uval5 a b d (θ * B) (θ * C) X Y) (get subs j) -
        θ ^ (j + 1) * Psi a b d B C X Y j‖ ≤ ‖θ‖ ^ 2 := by
  obtain ⟨hdeg, -, -, -⟩ := univ5_split
  obtain ⟨hpart, -, -⟩ := top5_split
  have hj' : j ∈ [1, 2, 3, 4, 5] := by rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp
  have hj1 : 1 ≤ j := by omega
  have hj5 : j ≤ 5 := by omega
  obtain ⟨e1, e2⟩ := part_facts hpart hj'
  have hP : eval (uval5 a b d B C X Y) (get Psi5s j) = Psi a b d B C X Y j :=
    eval_Psi5 _ (uval5_UVal a b d B C X Y) hD hdeg hj1 hj5
  have h6 : ‖uval5 a b d B C X Y 6‖ ≤ β := by
    rw [uv6]
    exact hB
  have h7' : ‖uval5 a b d B C X Y 7‖ ≤ β := by
    rw [uv7]
    exact hC
  have key := scaled_expand (w := uval5 a b d B C X Y) hj1 (get Psi5s j) hβ hθ
    (norm_uval5_le ha hb hd hX hY) h6 h7'
    (fun t ht => (term_facts hj t ht).1)
    (fun t ht hlt => coeff_pow_le hj hβ.le h7 ht (by omega) (fun h5 => by omega))
  rw [scaleBC_uval5, eval_of_sub (uval5 a b d (θ * B) (θ * C) X Y) e1,
    eval_of_sub (uval5 a b d (θ * B) (θ * C) X Y) e2, hP] at key
  exact key

/-- The same to first order: `‖topⱼ(θB, θC) - θ^{j+1} Ψⱼ‖ ≤ ‖θ‖`. -/
theorem tops_sub_le (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hd : ‖d‖ ≤ 1) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1)
    (hD : hessDet a b d X Y ≠ 0) (hβ : 1 < β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β)
    {j : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) (h7 : j = 5 → 7 ≤ β) :
    ‖eval (uval5 a b d (θ * B) (θ * C) X Y) (get tops j) -
        θ ^ (j + 1) * Psi a b d B C X Y j‖ ≤ ‖θ‖ := by
  obtain ⟨hdeg, -, -, -⟩ := univ5_split
  obtain ⟨hpart, -, -⟩ := top5_split
  have hj' : j ∈ [1, 2, 3, 4, 5] := by rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp
  have hj1 : 1 ≤ j := by omega
  have hj5 : j ≤ 5 := by omega
  obtain ⟨e1, -⟩ := part_facts hpart hj'
  have hP : eval (uval5 a b d B C X Y) (get Psi5s j) = Psi a b d B C X Y j :=
    eval_Psi5 _ (uval5_UVal a b d B C X Y) hD hdeg hj1 hj5
  have h6 : ‖uval5 a b d B C X Y 6‖ ≤ β := by
    rw [uv6]
    exact hB
  have h7' : ‖uval5 a b d B C X Y 7‖ ≤ β := by
    rw [uv7]
    exact hC
  have key := top_form_sub_le (w := uval5 a b d B C X Y) j (get Psi5s j) hβ hθ
    (norm_uval5_le ha hb hd hX hY) h6 h7'
    (fun t ht hne => coeff_pow_le hj hβ.le h7 ht
      (by have := (term_facts hj t ht).1; omega) (fun h5 => by omega))
  rw [scaleBC_uval5, eval_of_sub (uval5 a b d (θ * B) (θ * C) X Y) e1, hP] at key
  exact key

/-- **The residue equations of `Ψⱼ = 0`**, `j = 2, …, 5`: the leading form at `(θB, θC)` is at
most `‖θ‖`. -/
theorem top_le_of_psi_zero (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hd : ‖d‖ ≤ 1) (hX : ‖X‖ ≤ 1)
    (hY : ‖Y‖ ≤ 1) (hD : hessDet a b d X Y ≠ 0) (hβ : 1 < β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β)
    (hC : ‖C‖ ≤ β) {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) (h7 : j = 5 → 7 ≤ β)
    (hPsi : Psi a b d B C X Y j = 0) :
    ‖eval (uval5 a b d (θ * B) (θ * C) X Y) (get tops j)‖ ≤ ‖θ‖ := by
  have h := tops_sub_le ha hb hd hX hY hD hβ hθ hB hC (j := j) (Or.inr hj) h7
  rwa [hPsi, mul_zero, sub_zero] at h

/-- **The first residue equation**: if `λ₁ = r`, the leading form of order one at `(θB, θC)`
is `θ² r D³`, up to `‖θ‖`. -/
theorem top_one_le (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hd : ‖d‖ ≤ 1) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1)
    (hD : hessDet a b d X Y ≠ 0) (hβ : 1 < β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β)
    {r : C7} (hlam : lam a b d B C X Y 1 = r) :
    ‖eval (uval5 a b d (θ * B) (θ * C) X Y) (get tops 1) -
        θ ^ 2 * (hessDet a b d X Y ^ 3 * r)‖ ≤ ‖θ‖ := by
  have h := tops_sub_le ha hb hd hX hY hD hβ hθ hB hC (j := 1) (Or.inl rfl)
    (fun h5 => absurd h5 (by decide))
  rw [Psi, hlam] at h
  exact h

end Chart

end NahmDR.Lead5
