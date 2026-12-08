import NahmDR.M24
import NahmDR.M24IntData

/-!
# The first coefficient for integral shifts

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 15.9, at a
point `(z, w, t, ε, S, U, V, q)` of the unit polydisc of `ℂ₇`.

* `rem_lt7`: a `7`-integral polynomial all of whose terms contain a small product or have a
  coefficient divisible by `7` is small.
* `case3`: if `z` and `1 + z` are units, `q` is a unit, and `t, ε, S` and `1/7` are smaller
  than `w²`, then `‖M4‖ = ‖w‖²`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.FlatExtra

namespace NahmDR.M24

/-- **A `7`-integral polynomial all of whose terms contain a small product or have a coefficient
divisible by `7` is small.** -/
theorem rem_lt7 {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) {Λ : ℝ} (hΛ : 7⁻¹ < Λ)
    {specs : List (ℕ × ℕ × ℕ × ℕ)} {p : QPoly} (hint : Deriv7.intOK p = true)
    (hall : allS7 specs p = true)
    (hs : ∀ s ∈ specs, s.1 ≠ s.2.2.1 ∧ ‖w s.1‖ ^ s.2.1 * ‖w s.2.2.1‖ ^ s.2.2.2 < Λ) :
    ‖eval w p‖ < Λ := by
  have hΛ0 : 0 < Λ := lt_trans (by norm_num) hΛ
  refine norm_eval_lt_of_terms hΛ0 p fun t ht => ?_
  have h1 : decide (¬ 7 ∣ t.2.den) = true := List.all_eq_true.mp hint t ht
  have hd : ¬ 7 ∣ t.2.den := of_decide_eq_true h1
  have h2 : (okS specs t.1 || Deriv7.small7 t) = true := List.all_eq_true.mp hall t ht
  rw [Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · have hc := UTop.norm_coeff_le hd
    have hm := mon_lt hw hs h2
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hc) hm
  · have h3 : (decide (¬ 7 ∣ t.2.den) && decide ((7 : ℤ) ∣ t.2.num)) = true := h2
    rw [Bool.and_eq_true] at h3
    have hc := Univ.norm_coeff_le_seventh hd (of_decide_eq_true h3.2)
    have hm : ‖evalMon w t.1‖ ≤ 1 := Univ.norm_evalMonAux_le_one hw _ 0
    have hle : ‖algebraMap ℚ C7 t.2‖ * ‖evalMon w t.1‖ ≤ 7⁻¹ :=
      (mul_le_of_le_one_right (norm_nonneg _) hm).trans hc
    exact lt_of_le_of_lt hle hΛ

/-- **Integral shifts.** If `z`, `1 + z` and `q` are units and `1/7, t, ε, S` are smaller than
`w²`, then `‖M4‖ = ‖w‖²`. -/
theorem case3 {z wv t ε S U V q : C7} (hz : ‖z‖ = 1) (hz1 : ‖1 + z‖ = 1) (hw0 : wv ≠ 0)
    (hw1 : ‖wv‖ < 1) (h7 : 7⁻¹ < ‖wv‖ ^ 2) (ht : ‖t‖ < ‖wv‖ ^ 2) (hε : ‖ε‖ < ‖wv‖ ^ 2)
    (hS : ‖S‖ < ‖wv‖ ^ 2) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hq : ‖q‖ = 1) :
    ‖eval (pt z wv t ε S U V q) M4‖ = ‖wv‖ ^ 2 := by
  have hwpos : 0 < ‖wv‖ := norm_pos_iff.mpr hw0
  have hw2 : ‖wv‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw1.le
  have hw3 : ‖wv‖ ^ 3 < ‖wv‖ ^ 2 := pow_lt_pow_right_of_lt_one₀ hwpos hw1 (by norm_num)
  have hle : ∀ i, ‖pt z wv t ε S U V q i‖ ≤ 1 :=
    pt_le hz.le hw1.le (ht.le.trans hw2) (hε.le.trans hw2) (hS.le.trans hw2) hU hV hq.le
  have h := chk3_ok
  simp only [chk3, Bool.and_eq_true] at h
  obtain ⟨hint, hall⟩ := h
  -- the remainder
  have hR : ‖eval (pt z wv t ε S U V q) Rem3‖ < ‖wv‖ ^ 2 := by
    refine rem_lt7 hle h7 hint hall ?_
    intro s hs
    simp only [specs3, List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      show ‖pt z wv t ε S U V q 1‖ ^ 3 * ‖pt z wv t ε S U V q 0‖ ^ 0 < ‖wv‖ ^ 2
      rw [pow_zero, mul_one, pt_1]
      exact hw3
    · refine ⟨by decide, ?_⟩
      show ‖pt z wv t ε S U V q 2‖ ^ 1 * ‖pt z wv t ε S U V q 0‖ ^ 0 < ‖wv‖ ^ 2
      rw [pow_zero, mul_one, pow_one, pt_2]
      exact ht
    · refine ⟨by decide, ?_⟩
      show ‖pt z wv t ε S U V q 3‖ ^ 1 * ‖pt z wv t ε S U V q 0‖ ^ 0 < ‖wv‖ ^ 2
      rw [pow_zero, mul_one, pow_one, pt_3]
      exact hε
    · refine ⟨by decide, ?_⟩
      show ‖pt z wv t ε S U V q 4‖ ^ 1 * ‖pt z wv t ε S U V q 0‖ ^ 0 < ‖wv‖ ^ 2
      rw [pow_zero, mul_one, pow_one, pt_4]
      exact hS
  -- the leading term
  have eL : eval (pt z wv t ε S U V q) Lead3 = 36 * (z ^ 3 * (1 + z) ^ 2 * wv ^ 2 * q ^ 2) := by
    simp only [Lead3, eval_smul, eval_prodL_cons, eval_prodL_nil, eval_add, eval_c8, zP, wP, qP,
      eval_var, algebraMap_F, pt_0, pt_1, pt_7]
    push_cast
    ring
  have n36 : ‖(36 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 36) (by decide)
  have nL : ‖eval (pt z wv t ε S U V q) Lead3‖ = ‖wv‖ ^ 2 := by
    rw [eL, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, n36,
      hz, hz1, hq]
    ring
  have eM : eval (pt z wv t ε S U V q) M4 =
      eval (pt z wv t ε S U V q) Lead3 + eval (pt z wv t ε S U V q) Rem3 := by
    rw [Rem3, eval_sub]
    ring
  have hlt : ‖eval (pt z wv t ε S U V q) Rem3‖ < ‖eval (pt z wv t ε S U V q) Lead3‖ := by
    rw [nL]
    exact hR
  rw [eM, nadd_of_lt hlt, nL]

end NahmDR.M24
