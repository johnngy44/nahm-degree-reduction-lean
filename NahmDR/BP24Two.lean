import NahmDR.BP24Dec
import NahmDR.BP24Four

/-!
# The boundary pairs: two places

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.18, the
uniqueness of the lift (Lemma 24.7). Two places `(X, Q)` and `(X', Q')` with the same
`t, u, τ, εa, εb, εR` are compared: if `‖X' − X‖ ≤ r̂` and `‖Q' − Q‖ ≤ s r̂`, then the errors of
the first-order approximation at the two places differ by at most `μ (s r̂)` (`two_point`).

The proof applies the four-point bounds of `BP24Four.lean` to the decomposition of
`BP24Dec.lean`: the two places and their two base points.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24

namespace NahmDR.BP

/-! ## Small tools -/

theorem norm_self_sub (a : C7) {c : ℝ} (hc : 0 ≤ c) : ‖a - a‖ ≤ c := by
  rw [sub_self, norm_zero]
  exact hc

theorem dd_self (a b : C7) {c : ℝ} (hc : 0 ≤ c) : ‖a - b - a + b‖ ≤ c := by
  have e : a - b - a + b = 0 := by ring
  rw [e, norm_zero]
  exact hc

theorem inv_sub_inv_eq {a b : C7} (ha : a ≠ 0) (hb : b ≠ 0) :
    a⁻¹ - b⁻¹ = (b - a) * (b⁻¹ * a⁻¹) := by
  have h1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have h2 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  linear_combination b⁻¹ * h1 - a⁻¹ * h2

theorem norm_inv_sub {a b : C7} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖a⁻¹ - b⁻¹‖ = ‖a - b‖ := by
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at ha; norm_num at ha
  have hb0 : b ≠ 0 := fun h => by rw [h, norm_zero] at hb; norm_num at hb
  rw [inv_sub_inv_eq ha0 hb0, norm_mul, norm_mul, norm_inv, norm_inv, ha, hb, norm_sub_rev b a]
  norm_num

theorem sigA_nonneg {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : 0 ≤ sigA c k := by
  unfold sigA
  split_ifs <;> linarith

/-! ## The base: the terms beyond `t^{2j} u τ K̄` -/

/-- The terms `t^{2j} u τ X^m` of the base. -/
def selK (j : ℕ) (t : Mon × ℚ) : Bool :=
  t.1.getD 0 0 == 2 * j && t.1.getD 1 0 == 1 && t.1.getD 2 0 == 1

/-- The other terms of the base. -/
def restK (j : ℕ) (p : QPoly) : QPoly := p.filter fun t => !selK j t

theorem eval_selK (w : ℕ → C7) (j : ℕ) (p : QPoly) :
    eval w (p.filter (selK j)) = w 0 ^ (2 * j) * w 1 * w 2 * eval w (kbar j p) := by
  have e : kbar j p =
      (p.filter (selK j)).map fun t => (((t.1.set 0 0).set 1 0).set 2 0, t.2) := rfl
  rw [e, eval_eq_sum, eval_eq_sum, List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t ht' => ?_
  obtain ⟨m, c⟩ := t
  have hm := (List.mem_filter.mp ht').2
  simp only [selK, Bool.and_eq_true, beq_iff_eq] at hm
  simp only [Function.comp_apply]
  have e0 := evalMon_extract w m 0
  have e1 := evalMon_extract w (m.set 0 0) 1
  have e2 := evalMon_extract w ((m.set 0 0).set 1 0) 2
  have g1 : (m.set 0 0).getD 1 0 = m.getD 1 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_set]
  have g2 : ((m.set 0 0).set 1 0).getD 2 0 = m.getD 2 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_set]
  rw [g1] at e1
  rw [g2] at e2
  rw [e0, e1, e2, hm.1.1, hm.1.2, hm.2, pow_one, pow_one]
  ring

theorem base_split (w : ℕ → C7) (j : ℕ) (p : QPoly) :
    eval w p = w 0 ^ (2 * j) * w 1 * w 2 * eval w (kbar j p) + eval w (restK j p) := by
  have h := eval_filter_add w (selK j) p
  rw [eval_selK] at h
  exact h

theorem norm_rest_le {w : ℕ → C7} {j : ℕ} {ν : ℝ} (p : QPoly) (hok : baseOK j p = true)
    (hint : intOK p = true) (hw1 : ∀ k, ‖w k‖ ≤ 1) (ht : ‖w 0‖ ≤ ν) (hu : ‖w 1‖ ≤ ν)
    (hτ : ‖w 2‖ ≤ ν) (hν : ν ≤ 1) :
    ‖eval w (restK j p)‖ ≤ ‖w 0‖ ^ (2 * j) * ‖w 1‖ * ‖w 2‖ * ν := by
  have h := norm_base_sub p hok hint hw1 ht hu hτ hν
  have e : eval w p - w 0 ^ (2 * j) * w 1 * w 2 * eval w (kbar j p) = eval w (restK j p) := by
    rw [base_split w j p]
    ring
  rwa [e] at h

theorem rest_size {x0 x1 x2 ν : ℝ} (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (l0 : x0 ≤ ν)
    (l1 : x1 ≤ ν) (l2 : x2 ≤ ν) (hν : ν ≤ 1) {j a0 a1 a2 : ℕ} (b0 : 2 * j ≤ a0) (b1 : 1 ≤ a1)
    (b2 : 1 ≤ a2) (hnot : ¬ (a0 = 2 * j ∧ a1 = 1 ∧ a2 = 1)) :
    x0 ^ a0 * x1 ^ a1 * x2 ^ a2 ≤ x0 ^ (2 * j) * x1 * x2 * ν := by
  have hν0 : 0 ≤ ν := h0.trans l0
  by_cases c0 : a0 = 2 * j
  · by_cases c1 : a1 = 1
    · have c2 : 1 < a2 := by
        by_contra hc
        exact hnot ⟨c0, c1, by omega⟩
      rw [c0, c1, pow_one]
      have k2 := pow_le_mul_of h2 l2 hν c2
      rw [pow_one] at k2
      calc x0 ^ (2 * j) * x1 * x2 ^ a2 ≤ x0 ^ (2 * j) * x1 * (x2 * ν) :=
            mul_le_mul_of_nonneg_left k2 (mul_nonneg (pow_nonneg h0 _) h1)
        _ = x0 ^ (2 * j) * x1 * x2 * ν := by ring
    · have c1' : 1 < a1 := by omega
      have k1 := pow_le_mul_of h1 l1 hν c1'
      rw [pow_one] at k1
      have k2 : x2 ^ a2 ≤ x2 := pow_le_self_of h2 (l2.trans hν) b2
      rw [c0]
      calc x0 ^ (2 * j) * x1 ^ a1 * x2 ^ a2 ≤ x0 ^ (2 * j) * (x1 * ν) * x2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left k1 (pow_nonneg h0 _)) k2 (pow_nonneg h2 _)
              (mul_nonneg (pow_nonneg h0 _) (mul_nonneg h1 hν0))
        _ = x0 ^ (2 * j) * x1 * x2 * ν := by ring
  · have c0' : 2 * j < a0 := by omega
    have k0 := pow_le_mul_of h0 l0 hν c0'
    have k1 : x1 ^ a1 ≤ x1 := pow_le_self_of h1 (l1.trans hν) b1
    have k2 : x2 ^ a2 ≤ x2 := pow_le_self_of h2 (l2.trans hν) b2
    calc x0 ^ a0 * x1 ^ a1 * x2 ^ a2 ≤ x0 ^ (2 * j) * ν * x1 * x2 :=
          mul_le_mul (mul_le_mul k0 k1 (pow_nonneg h1 _) (mul_nonneg (pow_nonneg h0 _) hν0)) k2
            (pow_nonneg h2 _) (mul_nonneg (mul_nonneg (pow_nonneg h0 _) hν0) h1)
      _ = x0 ^ (2 * j) * x1 * x2 * ν := by ring

/-- The sizes of the variables of the base: `‖t‖, ‖u‖, ‖τ‖`, then `1`. -/
def sigB (w : ℕ → C7) (k : ℕ) : ℝ := if k ≤ 2 then ‖w k‖ else 1

/-- **The rest of the base at two points** that share `t, u, τ`. -/
theorem norm_rest_sub {w w' : ℕ → C7} {j : ℕ} {ν dd : ℝ} (p : QPoly) (hok : baseOK j p = true)
    (hint : intOK p = true) (hw1 : ∀ k, ‖w k‖ ≤ 1) (hw1' : ∀ k, ‖w' k‖ ≤ 1)
    (hag : ∀ k, k ≤ 2 → w' k = w k) (hd : ∀ k, ‖w k - w' k‖ ≤ dd) (ht : ‖w 0‖ ≤ ν)
    (hu : ‖w 1‖ ≤ ν) (hτ : ‖w 2‖ ≤ ν) (hν : ν ≤ 1) :
    ‖eval w (restK j p) - eval w' (restK j p)‖ ≤ ‖w 0‖ ^ (2 * j) * ‖w 1‖ * ‖w 2‖ * ν * dd := by
  have hdd : 0 ≤ dd := (norm_nonneg _).trans (hd 0)
  have hn0 := norm_nonneg (w 0)
  have hn1 := norm_nonneg (w 1)
  have hn2 := norm_nonneg (w 2)
  have hν0 : 0 ≤ ν := hn0.trans ht
  have hσ0 : ∀ k, 0 ≤ sigB w k := fun k => by
    unfold sigB
    split_ifs
    · exact norm_nonneg _
    · exact zero_le_one
  have hσ1 : ∀ k, sigB w k ≤ 1 := fun k => by
    unfold sigB
    split_ifs
    · exact hw1 k
    · exact le_rfl
  have hwσ : ∀ k, ‖w k‖ ≤ sigB w k := fun k => by
    unfold sigB
    split_ifs
    · exact le_rfl
    · exact hw1 k
  have hwσ' : ∀ k, ‖w' k‖ ≤ sigB w k := fun k => by
    unfold sigB
    split_ifs with h
    · rw [hag k h]
    · exact hw1' k
  have hdσ : ∀ k, ‖w k - w' k‖ ≤ sigB w k * dd := fun k => by
    unfold sigB
    split_ifs with h
    · rw [hag k h, sub_self, norm_zero]
      exact mul_nonneg (norm_nonneg _) hdd
    · rw [one_mul]
      exact hd k
  have hI := intQ_of_intOK hint
  refine norm_eval_sub_le (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hn0 _)
    hn1) hn2) hν0) hdd) _ fun t ht' => ?_
  have hmem := List.mem_filter.mp (show t ∈ p.filter (fun t => !selK j t) from ht')
  refine ⟨hI t hmem.1, ?_⟩
  have h1 := List.all_eq_true.mp hok t hmem.1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  have hnot : ¬ (t.1.getD 0 0 = 2 * j ∧ t.1.getD 1 0 = 1 ∧ t.1.getD 2 0 = 1) := by
    intro hc
    have h2 := hmem.2
    simp only [selK, hc.1, hc.2.1, hc.2.2, beq_self_eq_true, Bool.and_self, Bool.not_true,
      Bool.false_eq_true] at h2
  have hsz : sizeMon (sigB w) t.1 ≤
      ‖w 0‖ ^ t.1.getD 0 0 * ‖w 1‖ ^ t.1.getD 1 0 * ‖w 2‖ ^ t.1.getD 2 0 := by
    have h2 := size_le_prodL hσ0 hσ1 [0, 1, 2] (by decide) t.1
    have s0 : sigB w 0 = ‖w 0‖ := if_pos (by norm_num)
    have s1 : sigB w 1 = ‖w 1‖ := if_pos (by norm_num)
    have s2 : sigB w 2 = ‖w 2‖ := if_pos (le_refl 2)
    have e1 : (([0, 1, 2] : List ℕ).map fun k => sigB w k ^ t.1.getD k 0).prod =
        ‖w 0‖ ^ t.1.getD 0 0 * ‖w 1‖ ^ t.1.getD 1 0 * ‖w 2‖ ^ t.1.getD 2 0 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, s0, s1, s2]
      ring
    rw [e1] at h2
    exact h2
  calc ‖evalMon w t.1 - evalMon w' t.1‖ ≤ sizeMon (sigB w) t.1 * dd :=
        norm_evalMonAux_sub_size hσ0 hdd hwσ hwσ' hdσ 0 t.1
    _ ≤ ‖w 0‖ ^ (2 * j) * ‖w 1‖ * ‖w 2‖ * ν * dd :=
        mul_le_mul_of_nonneg_right
          (hsz.trans (rest_size hn0 hn1 hn2 ht hu hτ hν h1.1.1 h1.1.2 h1.2 hnot)) hdd

/-! ## Two places: the coordinates -/

section Two

variable {z : ℕ} {t u τ X X' Q Q' ea eb eR : C7} {μ s rh : ℝ}

theorem xy_sub_one (hX : X ≠ 0) (t Q : C7) : X * yP t X Q - 1 = t * Q := by
  unfold yP
  have h := mul_inv_cancel₀ hX
  linear_combination (1 + t * Q) * h

theorem invQ_sub (P : Place z t u τ X Q ea eb eR μ s) (P' : Place z t u τ X' Q' ea eb eR μ s)
    (hd : ‖X' - X‖ ≤ rh) (hq : ‖Q' - Q‖ ≤ s * rh) : ‖X'⁻¹ * Q' - X⁻¹ * Q‖ ≤ s * rh := by
  have hrh : 0 ≤ rh := (norm_nonneg _).trans hd
  have e : X'⁻¹ * Q' - X⁻¹ * Q = (X'⁻¹ - X⁻¹) * Q' + X⁻¹ * (Q' - Q) := by ring
  rw [e]
  refine nle_add' ?_ (nle_mul1 (le_of_eq P.hXi) hq)
  rw [norm_mul, norm_inv_sub P'.hX P.hX]
  calc ‖X' - X‖ * ‖Q'‖ ≤ rh * s := mul_le_mul hd P'.hQ (norm_nonneg _) hrh
    _ = s * rh := mul_comm _ _

theorem dl_two (P : Place z t u τ X Q ea eb eR μ s) (P' : Place z t u τ X' Q' ea eb eR μ s)
    (hd : ‖X' - X‖ ≤ rh) (hq : ‖Q' - Q‖ ≤ s * rh) :
    ‖dl z t u X' Q' ea eb - dl z t u X Q ea eb‖ ≤ rh := by
  have hrh : 0 ≤ rh := (norm_nonneg _).trans hd
  have hq' : ‖Q' - Q‖ ≤ rh := hq.trans (mul_le_of_le_one_left hrh P.hs1)
  have e : dl z t u X' Q' ea eb - dl z t u X Q ea eb =
      (X'⁻¹ - X⁻¹) * (ell z u ^ 2 + ea) + (X' - X) + (Q' - Q) +
        t * ((ell z u ^ 2 + ea) * (X'⁻¹ * Q' - X⁻¹ * Q)) := by
    unfold dl
    ring
  rw [e]
  refine nle_add' (nle_add' (nle_add' ?_ hd) hq') (nle_mul1 P.ht1 (nle_mul1 (P.ha1 ea P.hea)
    ((invQ_sub P P' hd hq).trans (mul_le_of_le_one_left hrh P.hs1))))
  rw [norm_mul, norm_inv_sub P'.hX P.hX]
  calc ‖X' - X‖ * ‖ell z u ^ 2 + ea‖ ≤ rh * 1 :=
        mul_le_mul hd (P.ha1 ea P.hea) (norm_nonneg _) hrh
    _ = rh := mul_one rh

theorem dl_mixed (P : Place z t u τ X Q ea eb eR μ s) (P' : Place z t u τ X' Q' ea eb eR μ s)
    (hd : ‖X' - X‖ ≤ rh) (hq : ‖Q' - Q‖ ≤ s * rh) :
    ‖(dl z t u X' Q' ea eb - dl z t u X' 0 0 0) - (dl z t u X Q ea eb - dl z t u X 0 0 0)‖ ≤
      s * rh := by
  have hrh : 0 ≤ rh := (norm_nonneg _).trans hd
  have e : (dl z t u X' Q' ea eb - dl z t u X' 0 0 0) -
      (dl z t u X Q ea eb - dl z t u X 0 0 0) =
      (X'⁻¹ - X⁻¹) * ea + (Q' - Q) + t * ((ell z u ^ 2 + ea) * (X'⁻¹ * Q' - X⁻¹ * Q)) := by
    unfold dl
    ring
  rw [e]
  refine nle_add' (nle_add' ?_ hq) (nle_mul1 P.ht1 (nle_mul1 (P.ha1 ea P.hea)
    (invQ_sub P P' hd hq)))
  rw [norm_mul, norm_inv_sub P'.hX P.hX]
  calc ‖X' - X‖ * ‖ea‖ ≤ rh * s := mul_le_mul hd P.hea (norm_nonneg _) hrh
    _ = s * rh := mul_comm _ _

/-- The first-order points of two places. -/
theorem wL_x (P : Place z t u τ X Q ea eb eR μ s) (P' : Place z t u τ X' Q' ea eb eR μ s)
    (hd : ‖X' - X‖ ≤ rh) (hq : ‖Q' - Q‖ ≤ s * rh) :
    ∀ k, ‖wL z t u τ X' Q' ea eb eR k - wL z t u τ X Q ea eb eR k‖ ≤ sigL μ s k * rh := by
  have hrh : 0 ≤ rh := (norm_nonneg _).trans hd
  have hμ : 0 ≤ μ * rh := mul_nonneg P.hμ0 hrh
  have hsr : 0 ≤ s * rh := mul_nonneg P.hs0 hrh
  have h1 : (0 : ℝ) ≤ 1 * rh := by rw [one_mul]; exact hrh
  intro k
  by_cases hk : k < 14
  · interval_cases k
    · show ‖X' - X‖ ≤ 1 * rh
      rw [one_mul]
      exact hd
    · show ‖X'⁻¹ - X⁻¹‖ ≤ 1 * rh
      rw [one_mul, norm_inv_sub P'.hX P.hX]
      exact hd
    · show ‖u - u‖ ≤ μ * rh
      exact norm_self_sub u hμ
    · show ‖τ - τ‖ ≤ μ * rh
      exact norm_self_sub τ hμ
    · show ‖t - t‖ ≤ μ * rh
      exact norm_self_sub t hμ
    · show ‖Q' - Q‖ ≤ s * rh
      exact hq
    · show ‖ea - ea‖ ≤ s * rh
      exact norm_self_sub ea hsr
    · show ‖eb - eb‖ ≤ s * rh
      exact norm_self_sub eb hsr
    · show ‖eR - eR‖ ≤ s * rh
      exact norm_self_sub eR hsr
    · show ‖(ell z u ^ 2 + ea) - (ell z u ^ 2 + ea)‖ ≤ 1 * rh
      exact norm_self_sub _ h1
    · show ‖(ell z u + eb) - (ell z u + eb)‖ ≤ 1 * rh
      exact norm_self_sub _ h1
    · show ‖(1 : C7) - 1‖ ≤ 1 * rh
      exact norm_self_sub _ h1
    · show ‖Q' - Q‖ ≤ 1 * rh
      rw [one_mul]
      exact hq.trans (mul_le_of_le_one_left hrh P.hs1)
    · show ‖tauB z u τ - tauB z u τ‖ ≤ 1 * rh
      exact norm_self_sub _ h1
  · rw [wL_big (by omega), wL_big (by omega)]
    exact norm_self_sub 0 (mul_nonneg (sigL_nonneg P.hs0 P.hsμ k) hrh)

/-- The mixed differences of the first-order points. -/
theorem wL_mx (hq : ‖Q' - Q‖ ≤ s * rh) (hsr : 0 ≤ s * rh) :
    ∀ k, 9 ≤ k → ‖wL z t u τ X' Q' ea eb eR k - wL z t u τ X' 0 0 0 0 k -
      wL z t u τ X Q ea eb eR k + wL z t u τ X 0 0 0 0 k‖ ≤ s * rh := by
  intro k hk9
  by_cases hk : k < 14
  · interval_cases k
    · show ‖(ell z u ^ 2 + ea) - (ell z u ^ 2 + 0) - (ell z u ^ 2 + ea) + (ell z u ^ 2 + 0)‖ ≤
        s * rh
      exact dd_self _ _ hsr
    · show ‖(ell z u + eb) - (ell z u + 0) - (ell z u + eb) + (ell z u + 0)‖ ≤ s * rh
      exact dd_self _ _ hsr
    · show ‖(1 : C7) - 1 - 1 + 1‖ ≤ s * rh
      exact dd_self _ _ hsr
    · show ‖Q' - 0 - Q + 0‖ ≤ s * rh
      have e : Q' - 0 - Q + 0 = Q' - Q := by ring
      rw [e]
      exact hq
    · show ‖tauB z u τ - tauB z u τ - tauB z u τ + tauB z u τ‖ ≤ s * rh
      exact dd_self _ _ hsr
  · rw [wL_big (by omega), wL_big (by omega), wL_big (by omega), wL_big (by omega)]
    exact dd_self _ _ hsr

/-- The points of `KA` of two places. -/
theorem vA_x (P : Place z t u τ X Q ea eb eR μ s) (P' : Place z t u τ X' Q' ea eb eR μ s)
    (hd : ‖X' - X‖ ≤ rh) (hq : ‖Q' - Q‖ ≤ s * rh) :
    ∀ k, ‖vA z t u τ X' Q' ea eb k - vA z t u τ X Q ea eb k‖ ≤ sigA ‖t‖ k * rh := by
  have hrh : 0 ≤ rh := (norm_nonneg _).trans hd
  have hq' : ‖Q' - Q‖ ≤ rh := hq.trans (mul_le_of_le_one_left hrh P.hs1)
  have htr : 0 ≤ ‖t‖ * rh := mul_nonneg (norm_nonneg _) hrh
  have h1r : (0 : ℝ) ≤ 1 * rh := by rw [one_mul]; exact hrh
  intro k
  by_cases hk : k < 10
  · interval_cases k
    · show ‖aP z t u ea - aP z t u ea‖ ≤ ‖t‖ * rh
      exact norm_self_sub _ htr
    · show ‖(bP z t u eb - 1) - (bP z t u eb - 1)‖ ≤ ‖t‖ * rh
      exact norm_self_sub _ htr
    · show ‖t - t‖ ≤ ‖t‖ * rh
      exact norm_self_sub _ htr
    · show ‖(X' * yP t X' Q' - 1) - (X * yP t X Q - 1)‖ ≤ ‖t‖ * rh
      rw [xy_sub_one P'.hX0, xy_sub_one P.hX0, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left hq' (norm_nonneg _)
    · show ‖hP z t u X' Q' ea eb - hP z t u X Q ea eb‖ ≤ ‖t‖ * rh
      rw [hP_eq P'.hX0, hP_eq P.hX0, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (dl_two P P' hd hq) (norm_nonneg _)
    · show ‖yP t X' Q' - yP t X Q‖ ≤ 1 * rh
      have e : yP t X' Q' - yP t X Q = (X'⁻¹ - X⁻¹) + t * (X'⁻¹ * Q' - X⁻¹ * Q) := by
        unfold yP
        ring
      rw [e, one_mul]
      refine nle_add' ?_ (nle_mul1 P.ht1 ((invQ_sub P P' hd hq).trans
        (mul_le_of_le_one_left hrh P.hs1)))
      rw [norm_inv_sub P'.hX P.hX]
      exact hd
    · show ‖X' - X‖ ≤ 1 * rh
      rw [one_mul]
      exact hd
    · show ‖tauB z u τ - tauB z u τ‖ ≤ 1 * rh
      exact norm_self_sub _ h1r
    · show ‖τ - τ‖ ≤ 1 * rh
      exact norm_self_sub _ h1r
    · show ‖X'⁻¹ - X⁻¹‖ ≤ 1 * rh
      rw [one_mul, norm_inv_sub P'.hX P.hX]
      exact hd
  · rw [vA_big (by omega), vA_big (by omega)]
    exact norm_self_sub 1 (mul_nonneg (sigA_nonneg (norm_nonneg _) k) hrh)

/-- The mixed differences of the points of `KA`. -/
theorem vA_mx (P : Place z t u τ X Q ea eb eR μ s) (P' : Place z t u τ X' Q' ea eb eR μ s)
    (hd : ‖X' - X‖ ≤ rh) (hq : ‖Q' - Q‖ ≤ s * rh) :
    ∀ k, ‖vA z t u τ X' Q' ea eb k - vA z t u τ X' 0 0 0 k - vA z t u τ X Q ea eb k +
      vA z t u τ X 0 0 0 k‖ ≤ sigA ‖t‖ k * (s * rh) := by
  have hrh : 0 ≤ rh := (norm_nonneg _).trans hd
  have hsr : 0 ≤ s * rh := mul_nonneg P.hs0 hrh
  have hts : 0 ≤ ‖t‖ * (s * rh) := mul_nonneg (norm_nonneg _) hsr
  have h1s : (0 : ℝ) ≤ 1 * (s * rh) := by rw [one_mul]; exact hsr
  intro k
  by_cases hk : k < 10
  · interval_cases k
    · show ‖aP z t u ea - aP z t u 0 - aP z t u ea + aP z t u 0‖ ≤ ‖t‖ * (s * rh)
      exact dd_self _ _ hts
    · show ‖(bP z t u eb - 1) - (bP z t u 0 - 1) - (bP z t u eb - 1) + (bP z t u 0 - 1)‖ ≤
        ‖t‖ * (s * rh)
      exact dd_self _ _ hts
    · show ‖t - t - t + t‖ ≤ ‖t‖ * (s * rh)
      exact dd_self _ _ hts
    · show ‖(X' * yP t X' Q' - 1) - (X' * yP t X' 0 - 1) - (X * yP t X Q - 1) +
        (X * yP t X 0 - 1)‖ ≤ ‖t‖ * (s * rh)
      rw [xy_sub_one P'.hX0 t Q', xy_sub_one P'.hX0 t 0, xy_sub_one P.hX0 t Q,
        xy_sub_one P.hX0 t 0]
      have e : t * Q' - t * 0 - t * Q + t * 0 = t * (Q' - Q) := by ring
      rw [e, norm_mul]
      exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)
    · show ‖hP z t u X' Q' ea eb - hP z t u X' 0 0 0 - hP z t u X Q ea eb +
        hP z t u X 0 0 0‖ ≤ ‖t‖ * (s * rh)
      rw [hP_eq (Q := Q') (ea := ea) (eb := eb) P'.hX0, hP_eq (Q := 0) (ea := 0) (eb := 0) P'.hX0,
        hP_eq (Q := Q) (ea := ea) (eb := eb) P.hX0, hP_eq (Q := 0) (ea := 0) (eb := 0) P.hX0]
      have e : t * dl z t u X' Q' ea eb - t * dl z t u X' 0 0 0 - t * dl z t u X Q ea eb +
          t * dl z t u X 0 0 0 =
          t * ((dl z t u X' Q' ea eb - dl z t u X' 0 0 0) -
            (dl z t u X Q ea eb - dl z t u X 0 0 0)) := by
        ring
      rw [e, norm_mul]
      exact mul_le_mul_of_nonneg_left (dl_mixed P P' hd hq) (norm_nonneg _)
    · show ‖yP t X' Q' - yP t X' 0 - yP t X Q + yP t X 0‖ ≤ 1 * (s * rh)
      have e : yP t X' Q' - yP t X' 0 - yP t X Q + yP t X 0 =
          t * (X'⁻¹ * Q' - X⁻¹ * Q) := by
        unfold yP
        ring
      rw [e, one_mul]
      exact nle_mul1 P.ht1 (invQ_sub P P' hd hq)
    · show ‖X' - X' - X + X‖ ≤ 1 * (s * rh)
      have e : X' - X' - X + X = 0 := by ring
      rw [e, norm_zero]
      exact h1s
    · show ‖tauB z u τ - tauB z u τ - tauB z u τ + tauB z u τ‖ ≤ 1 * (s * rh)
      exact dd_self _ _ h1s
    · show ‖τ - τ - τ + τ‖ ≤ 1 * (s * rh)
      exact dd_self _ _ h1s
    · show ‖X'⁻¹ - X'⁻¹ - X⁻¹ + X⁻¹‖ ≤ 1 * (s * rh)
      have e : X'⁻¹ - X'⁻¹ - X⁻¹ + X⁻¹ = 0 := by ring
      rw [e, norm_zero]
      exact h1s
  · rw [vA_big (by omega), vA_big (by omega), vA_big (by omega), vA_big (by omega)]
    exact dd_self _ _ (mul_nonneg (sigA_nonneg (norm_nonneg _) k) hsr)

/-! ## Two places: the base -/

theorem xhP_base (P : Place z t u τ X Q ea eb eR μ s) :
    X * hP z t u X 0 0 0 = t * (X - ell z u) ^ 2 := by
  have hXi : X * X⁻¹ = 1 := mul_inv_cancel₀ P.hX0
  rw [hP_eq P.hX0, dl_base P.hX0]
  linear_combination (t * (X - ell z u) ^ 2) * hXi

theorem wB_x (P : Place z t u τ X Q ea eb eR μ s) (P' : Place z t u τ X' Q' ea eb eR μ s)
    (hd : ‖X' - X‖ ≤ rh) : ∀ k, ‖wB z t u τ X' k - wB z t u τ X k‖ ≤ rh := by
  have hrh : 0 ≤ rh := (norm_nonneg _).trans hd
  intro k
  by_cases hk : k < 5
  · interval_cases k
    · show ‖t - t‖ ≤ rh
      exact norm_self_sub _ hrh
    · show ‖u - u‖ ≤ rh
      exact norm_self_sub _ hrh
    · show ‖τ - τ‖ ≤ rh
      exact norm_self_sub _ hrh
    · show ‖X' - X‖ ≤ rh
      exact hd
    · show ‖X' * hP z t u X' 0 0 0 - X * hP z t u X 0 0 0‖ ≤ rh
      rw [xhP_base P', xhP_base P]
      have e : t * (X' - ell z u) ^ 2 - t * (X - ell z u) ^ 2 =
          t * (((X' - ell z u) + (X - ell z u)) * (X' - X)) := by
        ring
      rw [e]
      exact nle_mul1 P.ht1 (nle_mul1 (nle_add' (le_of_eq P'.hXl) (le_of_eq P.hXl)) hd)
  · rw [wB_big (by omega), wB_big (by omega)]
    exact norm_self_sub _ hrh

/-- The error of the first-order approximation at the base point. -/
def Gb (z i : ℕ) (t u τ X : C7) : C7 :=
  Eqn z i t u τ X 0 0 0 0 - u * τ * (X ^ (4 * (i + 1)))⁻¹ *
    eval (wB z t u τ X) (kbar (i + 1) (baseE z i))

theorem Gb_eq (P : Place z t u τ X Q ea eb eR μ s) {i : ℕ} (hi : i ≤ 3) (hz : z = 0 ∨ z = 1) :
    Gb z i t u τ X = (X ^ (4 * (i + 1)))⁻¹ *
      eval (wB z t u τ X) (restK (i + 1) (baseE z i)) / t ^ (2 * (i + 1)) := by
  obtain ⟨-, -, -, -, -, -, hwm⟩ := data_of (z := z) hi hz
  have hb := P.base_eval hi hwm
  have hs := base_split (wB z t u τ X) (i + 1) (baseE z i)
  have e0 : wB z t u τ X 0 = t := rfl
  have e1 : wB z t u τ X 1 = u := rfl
  have e2 : wB z t u τ X 2 = τ := rfl
  rw [e0, e1, e2] at hs
  have hT : t ^ (2 * (i + 1)) ≠ 0 := pow_ne_zero _ P.ht0
  have hX4 : X ^ (4 * (i + 1)) ≠ 0 := pow_ne_zero _ P.hX0
  have h1 : (X ^ (4 * (i + 1)))⁻¹ * X ^ (4 * (i + 1)) = 1 := inv_mul_cancel₀ hX4
  have hρ := hs.symm.trans hb
  unfold Gb
  rw [eq_div_iff hT]
  generalize X ^ (4 * (i + 1)) = X4 at h1 hρ ⊢
  linear_combination (-(Eqn z i t u τ X 0 0 0 0 * t ^ (2 * (i + 1)))) * h1 - X4⁻¹ * hρ

/-- **The base error at two places.** -/
theorem Gb_two (P : Place z t u τ X Q ea eb eR μ s) (P' : Place z t u τ X' Q' ea eb eR μ s)
    {i : ℕ} (hi : i ≤ 3) (hz : z = 0 ∨ z = 1) (hd : ‖X' - X‖ ≤ rh) :
    ‖Gb z i t u τ X' - Gb z i t u τ X‖ ≤ μ * (s * rh) := by
  obtain ⟨-, -, hbok, hbint, -, -, -⟩ := data_of (z := z) hi hz
  have hrh : 0 ≤ rh := (norm_nonneg _).trans hd
  rw [Gb_eq P' hi hz, Gb_eq P hi hz]
  have hρ' : ‖eval (wB z t u τ X') (restK (i + 1) (baseE z i))‖ ≤
      ‖t‖ ^ (2 * (i + 1)) * ‖u‖ * ‖τ‖ * μ :=
    norm_rest_le (w := wB z t u τ X') (baseE z i) hbok hbint P'.wB_le P'.ht P'.hu P'.hτ
      P'.hμ1.le
  have hρd : ‖eval (wB z t u τ X') (restK (i + 1) (baseE z i)) -
      eval (wB z t u τ X) (restK (i + 1) (baseE z i))‖ ≤
      ‖t‖ ^ (2 * (i + 1)) * ‖u‖ * ‖τ‖ * μ * rh :=
    norm_rest_sub (w := wB z t u τ X') (w' := wB z t u τ X) (baseE z i) hbok hbint P'.wB_le
      P.wB_le (fun k hk => by interval_cases k <;> rfl) (wB_x P P' hd) P'.ht P'.hu P'.hτ
      P'.hμ1.le
  generalize eval (wB z t u τ X') (restK (i + 1) (baseE z i)) = r' at hρ' hρd ⊢
  generalize eval (wB z t u τ X) (restK (i + 1) (baseE z i)) = r0 at hρd ⊢
  have hX4' : ‖X' ^ (4 * (i + 1))‖ = 1 := by rw [norm_pow, P'.hX, one_pow]
  have hX4 : ‖X ^ (4 * (i + 1))‖ = 1 := by rw [norm_pow, P.hX, one_pow]
  have hinv : ‖(X' ^ (4 * (i + 1)))⁻¹ - (X ^ (4 * (i + 1)))⁻¹‖ ≤ rh := by
    rw [norm_inv_sub hX4' hX4]
    have h := norm_pow_sub_pow_size (a := X') (b := X) (σ := 1) (r := rh) zero_le_one hrh
      (le_of_eq P'.hX) (le_of_eq P.hX) (by rw [one_mul]; exact hd) (4 * (i + 1))
    rwa [one_pow, one_mul] at h
  have htp : 0 < ‖t‖ ^ (2 * (i + 1)) := pow_pos (norm_pos_iff.mpr P.ht0) _
  have huτ : ‖u‖ * ‖τ‖ ≤ s := by
    rw [← norm_mul]
    exact P.huτ
  have hcom : ‖t‖ ^ (2 * (i + 1)) * ‖u‖ * ‖τ‖ * μ * rh ≤ μ * (s * rh) * ‖t‖ ^ (2 * (i + 1)) := by
    have h := mul_le_mul_of_nonneg_left huτ
      (mul_nonneg (mul_nonneg htp.le P.hμ0) hrh)
    calc ‖t‖ ^ (2 * (i + 1)) * ‖u‖ * ‖τ‖ * μ * rh =
          ‖t‖ ^ (2 * (i + 1)) * μ * rh * (‖u‖ * ‖τ‖) := by ring
      _ ≤ ‖t‖ ^ (2 * (i + 1)) * μ * rh * s := h
      _ = μ * (s * rh) * ‖t‖ ^ (2 * (i + 1)) := by ring
  have e : (X' ^ (4 * (i + 1)))⁻¹ * r' / t ^ (2 * (i + 1)) -
      (X ^ (4 * (i + 1)))⁻¹ * r0 / t ^ (2 * (i + 1)) =
      (((X' ^ (4 * (i + 1)))⁻¹ - (X ^ (4 * (i + 1)))⁻¹) * r' +
        (X ^ (4 * (i + 1)))⁻¹ * (r' - r0)) / t ^ (2 * (i + 1)) := by
    ring
  rw [e, norm_div, norm_pow, div_le_iff₀ htp]
  refine nle_add' ?_ ?_
  · rw [norm_mul]
    calc ‖(X' ^ (4 * (i + 1)))⁻¹ - (X ^ (4 * (i + 1)))⁻¹‖ * ‖r'‖ ≤
          rh * (‖t‖ ^ (2 * (i + 1)) * ‖u‖ * ‖τ‖ * μ) :=
        mul_le_mul hinv hρ' (norm_nonneg _) hrh
      _ = ‖t‖ ^ (2 * (i + 1)) * ‖u‖ * ‖τ‖ * μ * rh := by ring
      _ ≤ μ * (s * rh) * ‖t‖ ^ (2 * (i + 1)) := hcom
  · rw [norm_mul, norm_inv, hX4, inv_one, one_mul]
    exact hρd.trans hcom

/-! ## Two places: the error of the first-order approximation -/

/-- **The first-order approximation at two places.** If `‖X' − X‖ ≤ r̂` and `‖Q' − Q‖ ≤ s r̂`,
the errors of the first-order approximation of `Eᵢ` at the two places differ by at most
`μ (s r̂)`. -/
theorem two_point (P : Place z t u τ X Q ea eb eR μ s) (P' : Place z t u τ X' Q' ea eb eR μ s)
    {i : ℕ} (hi : i ≤ 3) (hz : z = 0 ∨ z = 1) (hd : ‖X' - X‖ ≤ rh)
    (hq : ‖Q' - Q‖ ≤ s * rh) :
    ‖(Eqn z i t u τ X' Q' ea eb eR - (u * τ * (X' ^ (4 * (i + 1)))⁻¹ *
          eval (wB z t u τ X') (kbar (i + 1) (baseE z i)) +
        eval (wL z t u τ X' Q' ea eb eR) (linE z i (KA (i + 1))).1)) -
      (Eqn z i t u τ X Q ea eb eR - (u * τ * (X ^ (4 * (i + 1)))⁻¹ *
          eval (wB z t u τ X) (kbar (i + 1) (baseE z i)) +
        eval (wL z t u τ X Q ea eb eR) (linE z i (KA (i + 1))).1))‖ ≤ μ * (s * rh) := by
  have hrh : 0 ≤ rh := (norm_nonneg _).trans hd
  have hsr : 0 ≤ s * rh := mul_nonneg P.hs0 hrh
  have hq0 : ‖(0 : C7) - 0‖ ≤ s * rh := norm_self_sub 0 hsr
  obtain ⟨Rm, R1, R0, hRm, hR1, hR0, hdec⟩ := decomp (fun b : Bool => cond b X' X)
    (fun b : Bool => cond b Q' Q) (fun b => by cases b; exact P; exact P') hi hz
  have h1 := hdec true
  have h0 := hdec false
  simp only [cond_true, cond_false] at h1 h0
  rw [h1, h0]
  -- the four-point bounds
  have hL : ∀ R : QPoly, RawOK dropL R →
      ‖eval (wL z t u τ X' Q' ea eb eR) R - eval (wL z t u τ X' 0 0 0 0) R -
        eval (wL z t u τ X Q ea eb eR) R + eval (wL z t u τ X 0 0 0 0) R‖ ≤ μ * (s * rh) :=
    fun R hR => norm_remL4 P.hs0 P.hsμ P.hμ1.le hrh P'.wL_le P'.base.wL_le P.wL_le P.base.wL_le
      (fun k hk => P'.wL_agree hk) (fun k hk => P.wL_agree hk)
      (fun k h5 h8 => P'.wL_base_e h5 h8) (fun k h5 h8 => P.wL_base_e h5 h8)
      (fun k hk => P'.wL_sub hk) (fun k hk => P.wL_sub hk) (wL_x P P' hd hq)
      (wL_x P.base P'.base hd hq0) (wL_mx hq hsr) R hR
  have hA4 := norm_remA4 (norm_nonneg t) P.ht1 hrh P.hs0 hsr (le_of_eq (mul_comm rh s))
    P'.vA_le P'.base.vA_le P.vA_le P.base.vA_le (vA_x P.base P'.base hd hq0) P'.vA_sub P.vA_sub
    (vA_mx P P' hd hq) (2 * (i + 1)) Rm hRm
  have htp : 0 < ‖t‖ ^ (2 * (i + 1)) := pow_pos (norm_pos_iff.mpr P.ht0) _
  have hA : ‖(eval (vA z t u τ X' Q' ea eb) Rm - eval (vA z t u τ X' 0 0 0) Rm -
      eval (vA z t u τ X Q ea eb) Rm + eval (vA z t u τ X 0 0 0) Rm) / t ^ (2 * (i + 1))‖ ≤
      μ * (s * rh) := by
    rw [norm_div, norm_pow, div_le_iff₀ htp]
    calc ‖eval (vA z t u τ X' Q' ea eb) Rm - eval (vA z t u τ X' 0 0 0) Rm -
          eval (vA z t u τ X Q ea eb) Rm + eval (vA z t u τ X 0 0 0) Rm‖ ≤
          ‖t‖ ^ (2 * (i + 1) + 1) * (s * rh) := hA4
      _ = ‖t‖ * (s * rh) * ‖t‖ ^ (2 * (i + 1)) := by ring
      _ ≤ μ * (s * rh) * ‖t‖ ^ (2 * (i + 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right P.ht hsr) htp.le
  have key : (Eqn z i t u τ X' 0 0 0 0 - u * τ * (X' ^ (4 * (i + 1)))⁻¹ *
          eval (wB z t u τ X') (kbar (i + 1) (baseE z i)) +
        (eval (wL z t u τ X' Q' ea eb eR) R1 - eval (wL z t u τ X' 0 0 0 0) R1) -
        (eval (wL z t u τ X' Q' ea eb eR) R0 - eval (wL z t u τ X' 0 0 0 0) R0) +
        (eval (vA z t u τ X' Q' ea eb) Rm - eval (vA z t u τ X' 0 0 0) Rm) /
          t ^ (2 * (i + 1))) -
      (Eqn z i t u τ X 0 0 0 0 - u * τ * (X ^ (4 * (i + 1)))⁻¹ *
          eval (wB z t u τ X) (kbar (i + 1) (baseE z i)) +
        (eval (wL z t u τ X Q ea eb eR) R1 - eval (wL z t u τ X 0 0 0 0) R1) -
        (eval (wL z t u τ X Q ea eb eR) R0 - eval (wL z t u τ X 0 0 0 0) R0) +
        (eval (vA z t u τ X Q ea eb) Rm - eval (vA z t u τ X 0 0 0) Rm) / t ^ (2 * (i + 1))) =
      (Gb z i t u τ X' - Gb z i t u τ X) +
        (eval (wL z t u τ X' Q' ea eb eR) R1 - eval (wL z t u τ X' 0 0 0 0) R1 -
          eval (wL z t u τ X Q ea eb eR) R1 + eval (wL z t u τ X 0 0 0 0) R1) -
        (eval (wL z t u τ X' Q' ea eb eR) R0 - eval (wL z t u τ X' 0 0 0 0) R0 -
          eval (wL z t u τ X Q ea eb eR) R0 + eval (wL z t u τ X 0 0 0 0) R0) +
        (eval (vA z t u τ X' Q' ea eb) Rm - eval (vA z t u τ X' 0 0 0) Rm -
          eval (vA z t u τ X Q ea eb) Rm + eval (vA z t u τ X 0 0 0) Rm) /
          t ^ (2 * (i + 1)) := by
    unfold Gb
    ring
  rw [key]
  exact nle_add' (nle_sub' (nle_add' (Gb_two P P' hi hz hd) (hL R1 hR1)) (hL R0 hR0)) hA

end Two

end NahmDR.BP
