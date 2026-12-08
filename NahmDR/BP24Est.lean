import NahmDR.BP24Lin
import NahmDR.BP24Data2

/-!
# The boundary pairs: the estimates

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.18,
step (M4). The bounds that turn the exact representations of `BP24Val`, `BP24Base` and
`BP24Lin` into the local approximation.

* `norm_remA`: the remainder of `KA j` (weight `≥ 2j + 1` in variables of size `c`) moves by at
  most `c^{2j+1} r` between two points that differ by `c r` in those variables.
* `norm_remL`: the remainder of the first-order computation (terms with `u, τ, t`, or of degree
  `≥ 2` in `Q, εa, εb, εR`) moves by at most `μ s` between a place and its base point, where the
  first-order variables vanish.
* `norm_base_sub`: the base is `t^{2j} u τ K̄` up to `‖t‖^{2j} ‖uτ‖ ν`.
* `eval_lin_diff`: the kept first-order part changes by exactly its part of degree one.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24

namespace NahmDR.BP

/-! ## Generic estimates -/

theorem sizeMon_eq (σ : ℕ → ℝ) (m : Mon) : sizeMon σ m = evalMon σ m := by
  have h : ∀ (i : ℕ) (m : Mon), sizeAux σ i m = evalMonAux σ i m := by
    intro i m
    induction m generalizing i with
    | nil => rfl
    | cons e es ih => rw [sizeAux, evalMonAux, ih]
  exact h 0 m

theorem sizeAux_le_one {σ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ σ k) (h1 : ∀ k, σ k ≤ 1) :
    ∀ (i : ℕ) (m : Mon), sizeAux σ i m ≤ 1
  | _, [] => le_rfl
  | i, e :: es => by
    rw [sizeAux]
    exact mul_le_one₀ (pow_le_one₀ (h0 i) (h1 i)) (sizeAux_nonneg h0 (i + 1) es)
      (sizeAux_le_one h0 h1 (i + 1) es)

/-- The size is at most the part of the variables in `L`. -/
theorem size_le_prodL {σ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ σ k) (h1 : ∀ k, σ k ≤ 1) (L : List ℕ)
    (hL : L.Nodup) (m : Mon) : sizeMon σ m ≤ (L.map fun k => σ k ^ m.getD k 0).prod := by
  have hp : 0 ≤ (L.map fun k => σ k ^ m.getD k 0).prod := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact pow_nonneg (h0 k) _
  have hc : evalMon σ (clearL L m) ≤ 1 := by
    rw [← sizeMon_eq]
    exact sizeAux_le_one h0 h1 0 _
  rw [sizeMon_eq, evalMon_prodL σ L m hL]
  exact mul_le_of_le_one_right hp hc

theorem norm_eval_le {w : ℕ → C7} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ p : QPoly, (∀ t ∈ p, IntQ t.2 ∧ ‖evalMon w t.1‖ ≤ ρ) → ‖eval w p‖ ≤ ρ
  | [], _ => by simpa using hρ
  | (m, c) :: p, h => by
    rw [eval_cons]
    refine Excl7.ultra_add_le ?_ (norm_eval_le hρ p fun t ht => h t (List.mem_cons_of_mem _ ht))
    obtain ⟨hc, hm⟩ := h (m, c) (by simp)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (UTop.norm_coeff_le hc)).trans hm

theorem norm_eval_sub_le {w w' : ℕ → C7} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ p : QPoly, (∀ t ∈ p, IntQ t.2 ∧ ‖evalMon w t.1 - evalMon w' t.1‖ ≤ ρ) →
      ‖eval w p - eval w' p‖ ≤ ρ
  | [], _ => by simpa using hρ
  | (m, c) :: p, h => by
    rw [eval_cons, eval_cons]
    have k : algebraMap ℚ C7 c * evalMon w m + eval w p -
        (algebraMap ℚ C7 c * evalMon w' m + eval w' p) =
        algebraMap ℚ C7 c * (evalMon w m - evalMon w' m) + (eval w p - eval w' p) := by ring
    rw [k]
    refine Excl7.ultra_add_le ?_
      (norm_eval_sub_le hρ p fun t ht => h t (List.mem_cons_of_mem _ ht))
    obtain ⟨hc, hm⟩ := h (m, c) (by simp)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (UTop.norm_coeff_le hc)).trans hm

theorem evalMon_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R] (v : ℕ → R) (m : Mon) (k : ℕ)
    (hk : m.getD k 0 ≠ 0) (hv : v k = 0) : evalMon v m = 0 := by
  rw [evalMon_extract v m k, hv, zero_pow hk, zero_mul]

theorem eval_eq_zero_of {R : Type*} [CommRing R] [Algebra ℚ R] (v : ℕ → R) :
    ∀ p : QPoly, (∀ t ∈ p, evalMon v t.1 = 0) → eval v p = 0
  | [], _ => rfl
  | (m, c) :: p, h => by
    rw [eval_cons, h (m, c) (by simp), mul_zero, zero_add,
      eval_eq_zero_of v p fun t ht => h t (List.mem_cons_of_mem _ ht)]

theorem eval_filter_add {R : Type*} [CommRing R] [Algebra ℚ R] (v : ℕ → R)
    (f : Mon × ℚ → Bool) : ∀ p : QPoly,
      eval v p = eval v (p.filter f) + eval v (p.filter fun t => !f t)
  | [] => by simp
  | t :: p => by
    have ih := eval_filter_add v f p
    by_cases h : f t = true
    · rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (by simp [h]), eval_cons, eval_cons,
        ih]
      ring
    · rw [List.filter_cons_of_neg h, List.filter_cons_of_pos (by simpa using h), eval_cons,
        eval_cons, ih]
      ring

/-! ## The remainder of `KA` -/

/-- The sizes of the variables of `KA`: `c` for `A₁, …, A₄, D`, `1` otherwise. -/
def sigA (c : ℝ) (k : ℕ) : ℝ := if k ≤ 4 then c else 1

theorem size_sigA {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (m : Mon) :
    sizeMon (sigA c) m ≤ c ^ wdegA m := by
  have h0 : ∀ k, 0 ≤ sigA c k := fun k => by unfold sigA; split_ifs <;> linarith
  have h1 : ∀ k, sigA c k ≤ 1 := fun k => by unfold sigA; split_ifs <;> linarith
  have h := size_le_prodL h0 h1 [0, 1, 2, 3, 4] (by decide) m
  have e : (([0, 1, 2, 3, 4] : List ℕ).map fun k => sigA c k ^ m.getD k 0).prod =
      c ^ wdegA m := by
    have e1 : (([0, 1, 2, 3, 4] : List ℕ).map fun k => sigA c k ^ m.getD k 0) =
        [c ^ m.getD 0 0, c ^ m.getD 1 0, c ^ m.getD 2 0, c ^ m.getD 3 0, c ^ m.getD 4 0] := rfl
    rw [e1, wdegA]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    ring
  rw [e] at h
  exact h

/-- **The remainder of `KA j` between two points.** -/
theorem norm_remA {v v' : ℕ → C7} {c r : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hr : 0 ≤ r)
    (hw : ∀ k, ‖v k‖ ≤ sigA c k) (hw' : ∀ k, ‖v' k‖ ≤ sigA c k)
    (hd : ∀ k, ‖v k - v' k‖ ≤ sigA c k * r) (M : ℕ) (Rm : QPoly) (hR : RawOK (dropA M) Rm) :
    ‖eval v Rm - eval v' Rm‖ ≤ c ^ (M + 1) * r := by
  have h0 : ∀ k, 0 ≤ sigA c k := fun k => by unfold sigA; split_ifs <;> linarith
  refine norm_eval_sub_raw h0 hr (mul_nonneg (pow_nonneg hc0 _) hr) hw hw' hd Rm fun t ht => ?_
  obtain ⟨hD, hI⟩ := hR t ht
  refine ⟨hI, Or.inr ?_⟩
  have hw1 : M + 1 ≤ wdegA t.1 := by simpa [dropA] using hD
  exact mul_le_mul_of_nonneg_right ((size_sigA hc0 hc1 t.1).trans
    (pow_le_pow_of_le_one hc0 hc1 hw1)) hr

/-! ## The remainder of the first-order computation -/

/-- The sizes of the variables of the first-order computation: `μ` for `u, τ, t`, `s` for
`Q, εa, εb, εR`, `1` otherwise. -/
def sigL (μ s : ℝ) (k : ℕ) : ℝ :=
  if 2 ≤ k ∧ k ≤ 4 then μ else if 5 ≤ k ∧ k ≤ 8 then s else 1

theorem sigL_nonneg {μ s : ℝ} (hs0 : 0 ≤ s) (hsμ : s ≤ μ) (k : ℕ) : 0 ≤ sigL μ s k := by
  unfold sigL; split_ifs <;> linarith

theorem sigL_le_one {μ s : ℝ} (hsμ : s ≤ μ) (hμ1 : μ ≤ 1) (k : ℕ) : sigL μ s k ≤ 1 := by
  unfold sigL; split_ifs <;> linarith

theorem size_sigL {μ s : ℝ} (hs0 : 0 ≤ s) (hsμ : s ≤ μ) (hμ1 : μ ≤ 1) (m : Mon) :
    sizeMon (sigL μ s) m ≤ μ ^ (m.getD 2 0 + m.getD 3 0 + m.getD 4 0) * s ^ edeg m := by
  have h := size_le_prodL (sigL_nonneg hs0 hsμ) (sigL_le_one hsμ hμ1) [2, 3, 4, 5, 6, 7, 8]
    (by decide) m
  have e1 : (([2, 3, 4, 5, 6, 7, 8] : List ℕ).map fun k => sigL μ s k ^ m.getD k 0) =
      [μ ^ m.getD 2 0, μ ^ m.getD 3 0, μ ^ m.getD 4 0, s ^ m.getD 5 0, s ^ m.getD 6 0,
        s ^ m.getD 7 0, s ^ m.getD 8 0] := rfl
  rw [e1] at h
  refine h.trans (le_of_eq ?_)
  rw [edeg]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  ring

theorem pow_le_self_of {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {n : ℕ} (hn : 1 ≤ n) : a ^ n ≤ a := by
  calc a ^ n ≤ a ^ 1 := pow_le_pow_of_le_one ha0 ha1 hn
    _ = a := pow_one a

/-- **The remainder of the first-order computation between a place and its base point.** -/
theorem norm_remL {w w' : ℕ → C7} {μ s : ℝ} (hs0 : 0 ≤ s) (hsμ : s ≤ μ) (hμ1 : μ ≤ 1)
    (hw : ∀ k, ‖w k‖ ≤ sigL μ s k) (hw' : ∀ k, ‖w' k‖ ≤ sigL μ s k)
    (hag : ∀ k, k ≤ 4 → w k = w' k) (he : ∀ k, 5 ≤ k → k ≤ 8 → w' k = 0)
    (hd : ∀ k, 9 ≤ k → ‖w k - w' k‖ ≤ s) (Rm : QPoly) (hR : RawOK dropL Rm) :
    ‖eval w Rm - eval w' Rm‖ ≤ μ * s := by
  have hμ0 : 0 ≤ μ := hs0.trans hsμ
  refine norm_eval_sub_le (mul_nonneg hμ0 hs0) Rm fun t ht => ⟨(hR t ht).2, ?_⟩
  obtain ⟨m, c⟩ := t
  have hD := (hR _ ht).1
  simp only [dropL, edeg, Bool.or_eq_true, decide_eq_true_eq] at hD
  have hsz := size_sigL hs0 hsμ hμ1 m
  show ‖evalMon w m - evalMon w' m‖ ≤ μ * s
  by_cases he0 : edeg m = 0
  · -- no first-order variable: the two points agree up to `s` in the variables that occur
    have hed : m.getD 5 0 = 0 ∧ m.getD 6 0 = 0 ∧ m.getD 7 0 = 0 ∧ m.getD 8 0 = 0 := by
      simp only [edeg] at he0
      omega
    have ha : 1 ≤ m.getD 2 0 + m.getD 3 0 + m.getD 4 0 := by omega
    set wt : ℕ → C7 := fun k => if 5 ≤ k ∧ k ≤ 8 then 0 else w k with hwt
    have ewt : evalMon w m = evalMon wt m := evalMon_congr fun k hk => by
      have : ¬ (5 ≤ k ∧ k ≤ 8) := by
        intro hk'
        rcases hk' with ⟨k1, k2⟩
        interval_cases k <;> omega
      simp only [hwt, if_neg this]
    have hwt1 : ∀ k, ‖wt k‖ ≤ sigL μ s k := fun k => by
      simp only [hwt]
      split_ifs
      · rw [norm_zero]; exact sigL_nonneg hs0 hsμ k
      · exact hw k
    have hdt : ∀ k, ‖wt k - w' k‖ ≤ sigL μ s k * s := fun k => by
      simp only [hwt]
      split_ifs with h58
      · rw [he k h58.1 h58.2, sub_zero, norm_zero]
        exact mul_nonneg (sigL_nonneg hs0 hsμ k) hs0
      · by_cases hk4 : k ≤ 4
        · rw [hag k hk4, sub_self, norm_zero]
          exact mul_nonneg (sigL_nonneg hs0 hsμ k) hs0
        · have hk9 : 9 ≤ k := by omega
          have e1 : sigL μ s k = 1 := by
            unfold sigL
            split_ifs <;> first | rfl | omega
          rw [e1, one_mul]
          exact hd k hk9
    rw [ewt]
    have h := norm_evalMonAux_sub_size (sigL_nonneg hs0 hsμ) hs0 hwt1 hw' hdt 0 m
    have hsz' : sizeMon (sigL μ s) m ≤ μ := by
      rw [he0, pow_zero, mul_one] at hsz
      exact hsz.trans (pow_le_self_of hμ0 hμ1 ha)
    exact h.trans (mul_le_mul_of_nonneg_right hsz' hs0)
  · -- a first-order variable: the base point gives `0`
    have hk : ∃ k, 5 ≤ k ∧ k ≤ 8 ∧ m.getD k 0 ≠ 0 := by
      simp only [edeg] at he0
      by_cases h5 : m.getD 5 0 = 0
      · by_cases h6 : m.getD 6 0 = 0
        · by_cases h7 : m.getD 7 0 = 0
          · exact ⟨8, by norm_num, le_rfl, by omega⟩
          · exact ⟨7, by norm_num, by norm_num, h7⟩
        · exact ⟨6, by norm_num, by norm_num, h6⟩
      · exact ⟨5, le_rfl, by norm_num, h5⟩
    obtain ⟨k, k1, k2, hk⟩ := hk
    rw [evalMon_eq_zero w' m k hk (he k k1 k2), sub_zero]
    have h := norm_evalMonAux_le_size hw 0 m
    refine h.trans (hsz.trans ?_)
    have he1 : 1 ≤ edeg m := Nat.one_le_iff_ne_zero.mpr he0
    rcases hD with ((h2 | h3) | h4) | h2e
    · have ha : 1 ≤ m.getD 2 0 + m.getD 3 0 + m.getD 4 0 := by omega
      exact mul_le_mul (pow_le_self_of hμ0 hμ1 ha) (pow_le_self_of hs0 (hsμ.trans hμ1) he1)
        (pow_nonneg hs0 _) hμ0
    · have ha : 1 ≤ m.getD 2 0 + m.getD 3 0 + m.getD 4 0 := by omega
      exact mul_le_mul (pow_le_self_of hμ0 hμ1 ha) (pow_le_self_of hs0 (hsμ.trans hμ1) he1)
        (pow_nonneg hs0 _) hμ0
    · have ha : 1 ≤ m.getD 2 0 + m.getD 3 0 + m.getD 4 0 := by omega
      exact mul_le_mul (pow_le_self_of hμ0 hμ1 ha) (pow_le_self_of hs0 (hsμ.trans hμ1) he1)
        (pow_nonneg hs0 _) hμ0
    · have h2e' : 2 ≤ edeg m := by simpa [edeg] using h2e
      calc μ ^ (m.getD 2 0 + m.getD 3 0 + m.getD 4 0) * s ^ edeg m ≤ 1 * s ^ 2 :=
            mul_le_mul (pow_le_one₀ hμ0 hμ1) (pow_le_pow_of_le_one hs0 (hsμ.trans hμ1) h2e')
              (pow_nonneg hs0 _) zero_le_one
        _ ≤ μ * s := by nlinarith

/-! ## The base -/

theorem pow_le_mul_of {a ν : ℝ} (ha0 : 0 ≤ a) (haν : a ≤ ν) (hν1 : ν ≤ 1) {n k : ℕ}
    (hk : k < n) : a ^ n ≤ a ^ k * ν := by
  have ha1 : a ≤ 1 := haν.trans hν1
  calc a ^ n ≤ a ^ (k + 1) := pow_le_pow_of_le_one ha0 ha1 hk
    _ = a ^ k * a := pow_succ a k
    _ ≤ a ^ k * ν := mul_le_mul_of_nonneg_left haν (pow_nonneg ha0 k)

/-- **The base is `t^{2j} u τ K̄` to first order.** -/
theorem norm_base_sub {w : ℕ → C7} {j : ℕ} {ν : ℝ} (p : QPoly) (hok : baseOK j p = true)
    (hint : intOK p = true) (hw1 : ∀ k, ‖w k‖ ≤ 1) (ht : ‖w 0‖ ≤ ν)
    (hu : ‖w 1‖ ≤ ν) (hτ : ‖w 2‖ ≤ ν) (hν : ν ≤ 1) :
    ‖eval w p - w 0 ^ (2 * j) * w 1 * w 2 * eval w (kbar j p)‖ ≤
      ‖w 0‖ ^ (2 * j) * ‖w 1‖ * ‖w 2‖ * ν := by
  set f : Mon × ℚ → Bool := fun t => t.1.getD 0 0 == 2 * j && t.1.getD 1 0 == 1 &&
    t.1.getD 2 0 == 1 with hf
  have hI := intQ_of_intOK hint
  have hall : ∀ t ∈ p, 2 * j ≤ t.1.getD 0 0 ∧ 1 ≤ t.1.getD 1 0 ∧ 1 ≤ t.1.getD 2 0 := by
    intro t ht'
    have h1 := List.all_eq_true.mp hok t ht'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  -- the selected part is `t^{2j} u τ K̄`
  have hsel : eval w (p.filter f) = w 0 ^ (2 * j) * w 1 * w 2 * eval w (kbar j p) := by
    rw [kbar, eval_eq_sum, eval_eq_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun t ht' => ?_
    obtain ⟨m, c⟩ := t
    have hm := (List.mem_filter.mp ht').2
    simp only [hf, Bool.and_eq_true, beq_iff_eq] at hm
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
  -- the rest is smaller
  have hrest : ‖eval w (p.filter fun t => !f t)‖ ≤ ‖w 0‖ ^ (2 * j) * ‖w 1‖ * ‖w 2‖ * ν := by
    have hν0 : 0 ≤ ν := (norm_nonneg _).trans ht
    refine norm_eval_le (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
      (norm_nonneg _)) (norm_nonneg _)) hν0) _ fun t ht' => ?_
    have hmem := List.mem_filter.mp ht'
    obtain ⟨a0, a1, a2⟩ := hall t hmem.1
    refine ⟨hI t hmem.1, ?_⟩
    have hnot : ¬ (t.1.getD 0 0 = 2 * j ∧ t.1.getD 1 0 = 1 ∧ t.1.getD 2 0 = 1) := by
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
    have hν1 := hν
    by_cases c0 : t.1.getD 0 0 = 2 * j
    · by_cases c1 : t.1.getD 1 0 = 1
      · have c2 : 1 < t.1.getD 2 0 := by
          by_contra hc
          exact hnot ⟨c0, c1, by omega⟩
        rw [c0, c1, pow_one]
        have := pow_le_mul_of hn2 hτ hν c2
        rw [pow_one] at this
        calc ‖w 0‖ ^ (2 * j) * ‖w 1‖ * ‖w 2‖ ^ t.1.getD 2 0 ≤
            ‖w 0‖ ^ (2 * j) * ‖w 1‖ * (‖w 2‖ * ν) :=
              mul_le_mul_of_nonneg_left this (mul_nonneg (pow_nonneg hn0 _) hn1)
          _ = _ := by ring
      · have c1' : 1 < t.1.getD 1 0 := by omega
        have h1 := pow_le_mul_of hn1 hu hν c1'
        rw [pow_one] at h1
        have h2 : ‖w 2‖ ^ t.1.getD 2 0 ≤ ‖w 2‖ :=
          pow_le_self_of hn2 (hτ.trans hν) a2
        rw [c0]
        calc ‖w 0‖ ^ (2 * j) * ‖w 1‖ ^ t.1.getD 1 0 * ‖w 2‖ ^ t.1.getD 2 0 ≤
            ‖w 0‖ ^ (2 * j) * (‖w 1‖ * ν) * ‖w 2‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg hn0 _)) h2
                (pow_nonneg hn2 _) (mul_nonneg (pow_nonneg hn0 _)
                  (mul_nonneg hn1 ((norm_nonneg _).trans ht)))
          _ = _ := by ring
    · have c0' : 2 * j < t.1.getD 0 0 := by omega
      have h0 := pow_le_mul_of hn0 ht hν c0'
      have h1 : ‖w 1‖ ^ t.1.getD 1 0 ≤ ‖w 1‖ := pow_le_self_of hn1 (hu.trans hν) a1
      have h2 : ‖w 2‖ ^ t.1.getD 2 0 ≤ ‖w 2‖ := pow_le_self_of hn2 (hτ.trans hν) a2
      have hν0 : 0 ≤ ν := hn0.trans ht
      calc ‖w 0‖ ^ t.1.getD 0 0 * ‖w 1‖ ^ t.1.getD 1 0 * ‖w 2‖ ^ t.1.getD 2 0 ≤
          ‖w 0‖ ^ (2 * j) * ν * ‖w 1‖ * ‖w 2‖ :=
            mul_le_mul (mul_le_mul h0 h1 (pow_nonneg hn1 _)
              (mul_nonneg (pow_nonneg hn0 _) hν0)) h2 (pow_nonneg hn2 _)
              (mul_nonneg (mul_nonneg (pow_nonneg hn0 _) hν0) hn1)
        _ = _ := by ring
  rw [eval_filter_add w f p, hsel]
  simpa using hrest

/-! ## The first-order part -/

/-- **The kept first-order part changes by exactly its part of degree one.** -/
theorem eval_lin_diff {w w' : ℕ → C7} (r : QPoly) (hsh : linShape r = true)
    (h0 : w 0 = w' 0) (h1 : w 1 = w' 1) (he : ∀ k, 5 ≤ k → k ≤ 8 → w' k = 0) :
    eval w (keepL r) - eval w' (keepL r) =
      eval w ((keepL r).filter fun t => edeg t.1 == 1) := by
  set f : Mon × ℚ → Bool := fun t => edeg t.1 == 1 with hf
  have hfacts : ∀ t ∈ keepL r, (t.1.getD 2 0 = 0 ∧ t.1.getD 3 0 = 0 ∧ t.1.getD 4 0 = 0 ∧
      edeg t.1 ≤ 1) ∧ (t.1.length ≤ 14 ∧ t.1.getD 9 0 = 0 ∧ t.1.getD 10 0 = 0 ∧
        t.1.getD 11 0 = 0 ∧ t.1.getD 12 0 = 0 ∧ t.1.getD 13 0 = 0) := by
    intro t ht
    have hk := (List.mem_filter.mp ht).2
    have hs := List.all_eq_true.mp hsh t ht
    have hd : dropL t.1 = false := by simpa using hk
    unfold dropL at hd
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    exact ⟨hs.1.1.1.1.1, hs.1.1.1.1.2, hs.1.1.1.2, hs.1.1.2, hs.1.2, hs.2⟩
  have hz : eval w' ((keepL r).filter f) = 0 := by
    refine eval_eq_zero_of w' _ fun t ht => ?_
    have hm := List.mem_filter.mp ht
    have he1 : edeg t.1 = 1 := by simpa [hf] using hm.2
    simp only [edeg] at he1
    by_cases h5 : t.1.getD 5 0 = 0
    · by_cases h6 : t.1.getD 6 0 = 0
      · by_cases h7 : t.1.getD 7 0 = 0
        · exact evalMon_eq_zero w' t.1 8 (by omega) (he 8 (by norm_num) le_rfl)
        · exact evalMon_eq_zero w' t.1 7 h7 (he 7 (by norm_num) (by norm_num))
      · exact evalMon_eq_zero w' t.1 6 h6 (he 6 (by norm_num) (by norm_num))
    · exact evalMon_eq_zero w' t.1 5 h5 (he 5 le_rfl (by norm_num))
  have hc : eval w ((keepL r).filter fun t => !f t) =
      eval w' ((keepL r).filter fun t => !f t) := by
    refine eval_congr _ fun t ht k hk => ?_
    have hm := List.mem_filter.mp ht
    obtain ⟨⟨a2, a3, a4, ae⟩, l14, a9, a10, a11, a12, a13⟩ := hfacts t hm.1
    have hne : ¬ edeg t.1 = 1 := by simpa [hf] using hm.2
    have he0 : edeg t.1 = 0 := by omega
    simp only [edeg] at he0
    have hk14 : k < 14 := by
      by_contra hkk
      exact hk (List.getD_eq_default _ _ (by omega))
    interval_cases k
    · exact h0
    · exact h1
    all_goals omega
  rw [eval_filter_add w f (keepL r), eval_filter_add w' f (keepL r), hz, hc]
  ring

end NahmDR.BP
