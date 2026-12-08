import NahmDR.BP24Est
import NahmDR.FP24Defs

/-!
# The five flat pairs: the first-order part of the base

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.13.
Every term of the base of a flat pair contains `t^{2j} τ` (`baseOKF`). So the base is
`t^{2j} τ K̄` up to `‖t‖^{2j} ‖τ‖ ν`, where `K̄` is the coefficient of `t^{2j} τ` at `u = 0`
(`kbarF`) and `ν` bounds `t, u, τ` (`norm_base_subF`): any other term has one more factor
`t`, `u` or `τ`. This is `norm_base_sub` of `BP24Est.lean` for the flat pairs.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.BP

namespace NahmDR.FP

/-- **The base is `t^{2j} τ K̄` to first order.** -/
theorem norm_base_subF {w : ℕ → C7} {j : ℕ} {ν : ℝ} (p : QPoly) (hok : baseOKF j p = true)
    (hint : intOK p = true) (hw1 : ∀ k, ‖w k‖ ≤ 1) (ht : ‖w 0‖ ≤ ν)
    (hu : ‖w 1‖ ≤ ν) (hτ : ‖w 2‖ ≤ ν) (hν : ν ≤ 1) :
    ‖eval w p - w 0 ^ (2 * j) * w 2 * eval w (kbarF j p)‖ ≤ ‖w 0‖ ^ (2 * j) * ‖w 2‖ * ν := by
  set f : Mon × ℚ → Bool := fun t => t.1.getD 0 0 == 2 * j && t.1.getD 1 0 == 0 &&
    t.1.getD 2 0 == 1 with hf
  have hI := intQ_of_intOK hint
  have hall : ∀ t ∈ p, 2 * j ≤ t.1.getD 0 0 ∧ 1 ≤ t.1.getD 2 0 := by
    intro t ht'
    have h1 := List.all_eq_true.mp hok t ht'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1, h1.2⟩
  -- the selected part is `t^{2j} τ K̄`
  have hsel : eval w (p.filter f) = w 0 ^ (2 * j) * w 2 * eval w (kbarF j p) := by
    rw [kbarF, eval_eq_sum, eval_eq_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun t ht' => ?_
    obtain ⟨m, c⟩ := t
    have hm := (List.mem_filter.mp ht').2
    simp only [hf, Bool.and_eq_true, beq_iff_eq] at hm
    simp only [Function.comp_apply]
    have e0 := evalMon_extract w m 0
    have e2 := evalMon_extract w (m.set 0 0) 2
    have g2 : (m.set 0 0).getD 2 0 = m.getD 2 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_set]
    rw [g2] at e2
    rw [e0, e2, hm.1.1, hm.2, pow_one]
    ring
  -- the rest is smaller
  have hrest : ‖eval w (p.filter fun t => !f t)‖ ≤ ‖w 0‖ ^ (2 * j) * ‖w 2‖ * ν := by
    have hν0 : 0 ≤ ν := (norm_nonneg _).trans ht
    refine norm_eval_le (mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
      (norm_nonneg _)) hν0) _ fun t ht' => ?_
    have hmem := List.mem_filter.mp ht'
    obtain ⟨a0, a2⟩ := hall t hmem.1
    refine ⟨hI t hmem.1, ?_⟩
    have hnot : ¬ (t.1.getD 0 0 = 2 * j ∧ t.1.getD 1 0 = 0 ∧ t.1.getD 2 0 = 1) := by
      intro hc
      have := hmem.2
      simp only [hf, hc.1, hc.2.1, hc.2.2, beq_self_eq_true, Bool.and_self, Bool.not_true,
        Bool.false_eq_true] at this
    have hsize : ‖evalMon w t.1‖ ≤ ‖w 0‖ ^ t.1.getD 0 0 * ‖w 1‖ ^ t.1.getD 1 0 *
        ‖w 2‖ ^ t.1.getD 2 0 := by
      have h1 := norm_evalMonAux_le_size (σ := fun k => ‖w k‖) (fun k => le_rfl) 0 t.1
      have h2 := size_le_prodL (σ := fun k => ‖w k‖) (fun k => norm_nonneg _) hw1 [0, 1, 2]
        (by decide) t.1
      have e1 : (([0, 1, 2] : List ℕ).map fun k => ‖w k‖ ^ t.1.getD k 0).prod =
          ‖w 0‖ ^ t.1.getD 0 0 * ‖w 1‖ ^ t.1.getD 1 0 * ‖w 2‖ ^ t.1.getD 2 0 := by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        ring
      rw [e1] at h2
      exact h1.trans h2
    refine hsize.trans ?_
    have hn0 := norm_nonneg (w 0)
    have hn1 := norm_nonneg (w 1)
    have hn2 := norm_nonneg (w 2)
    have h2le : ‖w 2‖ ^ t.1.getD 2 0 ≤ ‖w 2‖ := pow_le_self_of hn2 (hτ.trans hν) a2
    have h1le : ‖w 1‖ ^ t.1.getD 1 0 ≤ 1 := pow_le_one₀ hn1 (hw1 1)
    by_cases c0 : t.1.getD 0 0 = 2 * j
    · by_cases c1 : t.1.getD 1 0 = 0
      · have c2 : 1 < t.1.getD 2 0 := by
          by_contra hc
          exact hnot ⟨c0, c1, by omega⟩
        have h2 := pow_le_mul_of hn2 hτ hν c2
        rw [pow_one] at h2
        rw [c0, c1, pow_zero, mul_one]
        calc ‖w 0‖ ^ (2 * j) * ‖w 2‖ ^ t.1.getD 2 0 ≤ ‖w 0‖ ^ (2 * j) * (‖w 2‖ * ν) :=
              mul_le_mul_of_nonneg_left h2 (pow_nonneg hn0 _)
          _ = _ := by ring
      · have c1' : 1 ≤ t.1.getD 1 0 := by omega
        have h1 : ‖w 1‖ ^ t.1.getD 1 0 ≤ ν := (pow_le_self_of hn1 (hu.trans hν) c1').trans hu
        rw [c0]
        calc ‖w 0‖ ^ (2 * j) * ‖w 1‖ ^ t.1.getD 1 0 * ‖w 2‖ ^ t.1.getD 2 0 ≤
            ‖w 0‖ ^ (2 * j) * ν * ‖w 2‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg hn0 _)) h2le
                (pow_nonneg hn2 _) (mul_nonneg (pow_nonneg hn0 _) hν0)
          _ = _ := by ring
    · have c0' : 2 * j < t.1.getD 0 0 := by omega
      have h0 := pow_le_mul_of hn0 ht hν c0'
      calc ‖w 0‖ ^ t.1.getD 0 0 * ‖w 1‖ ^ t.1.getD 1 0 * ‖w 2‖ ^ t.1.getD 2 0 ≤
          ‖w 0‖ ^ (2 * j) * ν * 1 * ‖w 2‖ :=
            mul_le_mul (mul_le_mul h0 h1le (pow_nonneg hn1 _)
              (mul_nonneg (pow_nonneg hn0 _) hν0)) h2le (pow_nonneg hn2 _)
              (mul_nonneg (mul_nonneg (pow_nonneg hn0 _) hν0) zero_le_one)
        _ = _ := by ring
  rw [eval_filter_add w f p, hsel]
  simpa using hrest

end NahmDR.FP
