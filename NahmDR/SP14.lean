import NahmDR.Disc14
import NahmDR.Val14

/-!
# The single-point test: generic analytic layer (Section 14, Eisenstein centres)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
At an Eisenstein centre every solution `P` of the Nahm equations in the residue disc has a
coordinate `s₁` with `‖s₁‖³ = 1/7` (`Disc14.disc_core`). Write `σ = ‖s₁‖`, so `7⁻ᵏ = σ³ᵏ`.

The single-point test kills such a `P` from first-digit data: `Ψ₂(P) = 0` and the curve series
`G(s₁) = 0` give, after reduction against a computed approximation `Ĝ` of `G` (no Weierstrass
division is needed), a computed polynomial `ĉ₀ + ĉ₁s + ĉ₂s²` whose value at `s₁` is `O(σ⁹)`.
The computed `ĉₖ` have integral valuations, so the norms `‖ĉₖ‖σᵏ` are pairwise distinct; when the
largest exceeds `σ⁹` the value is not `O(σ⁹)`, a contradiction.

This file contains only the analytic steps, all generic:
* powers of `σ` (`sig_pos`, `sig_lt_one`, `sev_pow`, `sig_anti`, `sig_strict`);
* `quad_big`: a quadratic in `s` with a dominant term has the norm of that term;
* `ev_close`: a series with integral coefficients is approximated at `s` by a polynomial whose
  coefficients agree to weighted precision;
* `reduce_small`: the reduction against `Ĝ`;
* `psi_close`: the point precision of the divided form `Ψ₂ = 36/5 R² + D R A + D² J`;
* `norm_eq_of_close`: the norm of an exact quantity from a computed approximation.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.FlatExtra

namespace NahmDR.SP14

/-! ## Powers of `σ = ‖s‖` with `σ³ = 1/7` -/

section Sigma

variable {s : C7} (hs : ‖s‖ ^ 3 = 7⁻¹)

include hs

theorem sig_pos : 0 < ‖s‖ := by
  rcases (norm_nonneg s).eq_or_lt with h | h
  · rw [← h] at hs
    norm_num at hs
  · exact h

theorem sig_lt_one : ‖s‖ < 1 := by
  by_contra h
  push_neg at h
  have h1 : (1 : ℝ) ≤ ‖s‖ ^ 3 := one_le_pow₀ h
  rw [hs] at h1
  norm_num at h1

theorem sev_pow (k : ℕ) : (7⁻¹ : ℝ) ^ k = ‖s‖ ^ (3 * k) := by
  rw [pow_mul, hs]

theorem sig_anti {n m : ℕ} (h : n ≤ m) : ‖s‖ ^ m ≤ ‖s‖ ^ n :=
  pow_le_pow_of_le_one (norm_nonneg _) (sig_lt_one hs).le h

theorem sig_strict {n m : ℕ} (h : n < m) : ‖s‖ ^ m < ‖s‖ ^ n :=
  pow_lt_pow_right_of_lt_one₀ (sig_pos hs) (sig_lt_one hs) h

/-- A term `c sᵏ` with `‖c‖ = 7⁻ʲ` has norm `σ^{3j + k}`. -/
theorem norm_term {c : C7} {j k : ℕ} (hc : ‖c‖ = 7⁻¹ ^ j) : ‖c * s ^ k‖ = ‖s‖ ^ (3 * j + k) := by
  rw [norm_mul, norm_pow, hc, sev_pow hs, pow_add]

/-- A term `c sᵏ` with `‖c‖ ≤ 7⁻ʲ` has norm at most `σ^{3j + k}`. -/
theorem norm_term_le {c : C7} {j k : ℕ} (hc : ‖c‖ ≤ 7⁻¹ ^ j) :
    ‖c * s ^ k‖ ≤ ‖s‖ ^ (3 * j + k) := by
  rw [norm_mul, norm_pow, pow_add, ← sev_pow hs]
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg _) _)

end Sigma

/-! ## A dominant term -/

/-- `x + y` with `‖y‖ < ‖x‖` has norm `‖x‖`. -/
theorem norm_dom {x y : C7} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := nadd_of_lt h

/-- **A quadratic with a dominant term.** If one of `c₀`, `c₁s`, `c₂s²` has norm larger than the
other two and than `K`, then `‖c₀ + c₁s + c₂s²‖ > K`. -/
theorem quad_big {s c0 c1 c2 : C7} {K : ℝ}
    (h : (‖c1 * s‖ < ‖c0‖ ∧ ‖c2 * s ^ 2‖ < ‖c0‖ ∧ K < ‖c0‖) ∨
      (‖c0‖ < ‖c1 * s‖ ∧ ‖c2 * s ^ 2‖ < ‖c1 * s‖ ∧ K < ‖c1 * s‖) ∨
      (‖c0‖ < ‖c2 * s ^ 2‖ ∧ ‖c1 * s‖ < ‖c2 * s ^ 2‖ ∧ K < ‖c2 * s ^ 2‖)) :
    K < ‖c0 + c1 * s + c2 * s ^ 2‖ := by
  rcases h with ⟨h1, h2, hK⟩ | ⟨h1, h2, hK⟩ | ⟨h1, h2, hK⟩
  · have e : c0 + c1 * s + c2 * s ^ 2 = c0 + (c1 * s + c2 * s ^ 2) := by ring
    rw [e, norm_dom (nlt_add h1 h2)]
    exact hK
  · have e : c0 + c1 * s + c2 * s ^ 2 = c1 * s + (c0 + c2 * s ^ 2) := by ring
    rw [e, norm_dom (nlt_add h1 h2)]
    exact hK
  · have e : c0 + c1 * s + c2 * s ^ 2 = c2 * s ^ 2 + (c0 + c1 * s) := by ring
    rw [e, norm_dom (nlt_add h1 h2)]
    exact hK

/-! ## Approximating the value of a series by a polynomial -/

/-- **Truncation.** If `‖aₙ‖ ≤ 1` and the polynomial `∑_{n<N} bₙ sⁿ` agrees with `a` to weighted
precision (`‖aₙ − bₙ‖ ‖s‖ⁿ ≤ ‖s‖^K` for `n < N`, `K ≤ N`), then
`‖∑ aₙ sⁿ − ∑_{n<N} bₙ sⁿ‖ ≤ ‖s‖^K`. -/
theorem ev_close {s : C7} (hs1 : ‖s‖ < 1) (a b : ℕ → C7) (ha : ∀ n, ‖a n‖ ≤ 1) {N K : ℕ}
    (hNK : K ≤ N) (hlow : ∀ n < N, ‖a n - b n‖ * ‖s‖ ^ n ≤ ‖s‖ ^ K) :
    ‖StrassmannC.ev a s - ∑ n ∈ Finset.range N, b n * s ^ n‖ ≤ ‖s‖ ^ K := by
  have sa : Summable fun n => a n * s ^ n := (Disc14.null_of_le_one a ha hs1).summable
  have hz : ∀ n ∉ Finset.range N,
      (fun n => (if n < N then b n else 0) * s ^ n) n = 0 := by
    intro n hn
    rw [Finset.mem_range] at hn
    simp only [if_neg hn, zero_mul]
  have hb : HasSum (fun n => (if n < N then b n else 0) * s ^ n)
      (∑ n ∈ Finset.range N, (if n < N then b n else 0) * s ^ n) :=
    hasSum_sum_of_ne_finset_zero hz
  have hsum : ∑ n ∈ Finset.range N, (if n < N then b n else 0) * s ^ n =
      ∑ n ∈ Finset.range N, b n * s ^ n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [if_pos (Finset.mem_range.mp hn)]
  rw [hsum] at hb
  have e : StrassmannC.ev a s - ∑ n ∈ Finset.range N, b n * s ^ n =
      ∑' n, (a n * s ^ n - (if n < N then b n else 0) * s ^ n) := by
    rw [sa.tsum_sub hb.summable, hb.tsum_eq]
    rfl
  rw [e]
  refine StrassmannC.norm_tsum_le (pow_nonneg (norm_nonneg _) _) fun n => ?_
  by_cases hn : n < N
  · rw [if_pos hn, ← sub_mul, norm_mul, norm_pow]
    exact hlow n hn
  · rw [if_neg hn, zero_mul, sub_zero, norm_mul, norm_pow]
    push_neg at hn
    calc ‖a n‖ * ‖s‖ ^ n ≤ 1 * ‖s‖ ^ n :=
          mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (norm_nonneg _) _)
      _ = ‖s‖ ^ n := one_mul _
      _ ≤ ‖s‖ ^ K := pow_le_pow_of_le_one (norm_nonneg _) hs1.le (hNK.trans hn)

/-! ## The reduction against `Ĝ` -/

/-- **The reduction.** At a common zero (`F(P) = 0`, `G(P) = 0`), with `F(P) = f + ε_F`,
`G(P) = g + ε_G`, and a computed identity `f − q g − c = e`: if `ε_F`, `q ε_G` and `e` are at
most `K`, so is `c`. -/
theorem reduce_small {Fv Gv f g q c e εF εG : C7} {K : ℝ} (hF : Fv = 0) (hG : Gv = 0)
    (eF : Fv = f + εF) (eG : Gv = g + εG) (hE : f - q * g - c = e) (nF : ‖εF‖ ≤ K)
    (nq : ‖q * εG‖ ≤ K) (ne : ‖e‖ ≤ K) : ‖c‖ ≤ K := by
  have hc : c = -εF + q * εG - e := by
    have h1 : f = -εF := by linear_combination eF.symm.trans hF
    have h2 : g = -εG := by linear_combination eG.symm.trans hG
    rw [h1, h2] at hE
    linear_combination -hE
  rw [hc, sub_eq_add_neg]
  exact nle_add (nle_add (by rwa [norm_neg]) nq) (by rwa [norm_neg])

/-! ## Point precision of the divided form -/

/-- **The divided form needs first digits only.** With `Ψ = 36/5 R² + D R A + D² J` and
approximations at a point with `‖R − R̂‖ ≤ σ⁶`, `‖R̂‖ ≤ σ³`, `‖D − D̂‖ ≤ σ⁵`, `‖D̂‖ ≤ σ²`,
`‖A − Â‖ ≤ σ⁴`, `‖Â‖ ≤ σ`, `‖J − Ĵ‖ ≤ σ⁵`, `‖Ĵ‖ ≤ σ²` (for any `0 ≤ σ ≤ 1`): `‖Ψ − Ψ̂‖ ≤ σ⁹`. -/
theorem psi_close {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {R D A J R' D' A' J' : C7}
    (eR : ‖R - R'‖ ≤ σ ^ 6) (nR : ‖R'‖ ≤ σ ^ 3) (eD : ‖D - D'‖ ≤ σ ^ 5) (nD : ‖D'‖ ≤ σ ^ 2)
    (eA : ‖A - A'‖ ≤ σ ^ 4) (nA : ‖A'‖ ≤ σ) (eJ : ‖J - J'‖ ≤ σ ^ 5) (nJ : ‖J'‖ ≤ σ ^ 2) :
    ‖(36 / 5 * R ^ 2 + D * R * A + D ^ 2 * J) -
      (36 / 5 * R' ^ 2 + D' * R' * A' + D' ^ 2 * J')‖ ≤ σ ^ 9 := by
  -- the exact values obey the same bounds
  have big : ∀ {x x' : C7} {k l : ℕ}, l ≤ k → ‖x - x'‖ ≤ σ ^ k → ‖x'‖ ≤ σ ^ l → ‖x‖ ≤ σ ^ l := by
    intro x x' k l hlk h1 h2
    have e : x = x' + (x - x') := by ring
    rw [e]
    exact nle_add h2 (h1.trans (pow_le_pow_of_le_one hσ0 hσ1 hlk))
  have nR0 : ‖R‖ ≤ σ ^ 3 := big (by norm_num) eR nR
  have nD0 : ‖D‖ ≤ σ ^ 2 := big (by norm_num) eD nD
  have nA0 : ‖A‖ ≤ σ ^ 1 := big (by norm_num) eA (by rwa [pow_one])
  have nA' : ‖A'‖ ≤ σ ^ 1 := by rwa [pow_one]
  have u36 : ‖(36 / 5 : C7)‖ ≤ 1 := Val14.n36.le
  have e : (36 / 5 * R ^ 2 + D * R * A + D ^ 2 * J) -
      (36 / 5 * R' ^ 2 + D' * R' * A' + D' ^ 2 * J') =
      36 / 5 * ((R - R') * (R + R')) + ((D - D') * R * A + D' * (R - R') * A + D' * R' * (A - A')) +
        ((D - D') * (D + D') * J + D' ^ 2 * (J - J')) := by ring
  have m3 : ∀ {x y z : C7} {i j k : ℕ}, ‖x‖ ≤ σ ^ i → ‖y‖ ≤ σ ^ j → ‖z‖ ≤ σ ^ k →
      ‖x * y * z‖ ≤ σ ^ (i + j + k) := by
    intro x y z i j k hx hy hz
    rw [norm_mul, norm_mul, pow_add, pow_add]
    exact mul_le_mul (mul_le_mul hx hy (norm_nonneg _) (pow_nonneg hσ0 _)) hz (norm_nonneg _)
      (mul_nonneg (pow_nonneg hσ0 _) (pow_nonneg hσ0 _))
  have nJ0 : ‖J‖ ≤ σ ^ 2 := big (by norm_num) eJ nJ
  have hRR : ‖R + R'‖ ≤ σ ^ 3 := nle_add nR0 nR
  have hDD : ‖D + D'‖ ≤ σ ^ 2 := nle_add nD0 nD
  rw [e]
  refine nle_add (nle_add ?_ (nle_add (nle_add ?_ ?_) ?_)) (nle_add ?_ ?_)
  · rw [norm_mul, norm_mul]
    calc ‖(36 / 5 : C7)‖ * (‖R - R'‖ * ‖R + R'‖) ≤ 1 * (σ ^ 6 * σ ^ 3) :=
          mul_le_mul u36 (mul_le_mul eR hRR (norm_nonneg _) (pow_nonneg hσ0 _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = σ ^ 9 := by ring
  · have h := m3 eD nR0 nA0
    rwa [show 5 + 3 + 1 = 9 by norm_num] at h
  · have h := m3 nD eR nA0
    rwa [show 2 + 6 + 1 = 9 by norm_num] at h
  · have h := m3 nD nR eA
    rwa [show 2 + 3 + 4 = 9 by norm_num] at h
  · have h := m3 eD hDD nJ0
    rwa [show 5 + 2 + 2 = 9 by norm_num] at h
  · rw [norm_mul, norm_pow]
    calc ‖D'‖ ^ 2 * ‖J - J'‖ ≤ (σ ^ 2) ^ 2 * σ ^ 5 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) nD 2) eJ (norm_nonneg _)
            (pow_nonneg (pow_nonneg hσ0 _) _)
      _ = σ ^ 9 := by ring

/-! ## Norms from computed approximations -/

/-- If `‖ĉ‖ = 7⁻ʲ` and `‖c − ĉ‖ ≤ 7⁻ʲ⁻¹` then `‖c‖ = 7⁻ʲ`. -/
theorem norm_eq_of_close {c c' : C7} {j : ℕ} (hc : ‖c - c'‖ ≤ 7⁻¹ ^ (j + 1))
    (hc' : ‖c'‖ = 7⁻¹ ^ j) : ‖c‖ = 7⁻¹ ^ j := by
  have hlt : ‖c - c'‖ < ‖c'‖ := by
    rw [hc']
    calc ‖c - c'‖ ≤ 7⁻¹ ^ (j + 1) := hc
      _ < 7⁻¹ ^ j := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self j)
  have e : c = c' + (c - c') := by ring
  rw [e, nadd_of_lt hlt, hc']

/-- If `‖ĉ‖ ≤ 7⁻ᵏ` and `‖c − ĉ‖ ≤ 7⁻ᵏ` then `‖c‖ ≤ 7⁻ᵏ`. -/
theorem norm_le_of_close {c c' : C7} {k : ℕ} (hc : ‖c - c'‖ ≤ 7⁻¹ ^ k) (hc' : ‖c'‖ ≤ 7⁻¹ ^ k) :
    ‖c‖ ≤ 7⁻¹ ^ k := by
  have e : c = c' + (c - c') := by ring
  rw [e]
  exact nle_add hc' hc

end NahmDR.SP14
