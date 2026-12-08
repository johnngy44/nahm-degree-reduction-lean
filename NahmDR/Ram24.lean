import NahmDR.Val7
import NahmDR.Ncap

/-!
# The ramification alternative

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.4,
Lemma 24.2: "Let `F/ℚ₇` have ramification index `e`, and let `W` be a principal unit. If
`v(W^{7^k} − 1) = k` for an integer `k ≥ 1`, then either `v(W − 1) = 1/7` or `42 ∣ e`."

* `ram_alt` (Lemma 24.2 in `ℂ₇`): if `v(u^{7^k} − 1) = k`, `k ≥ 1`, then `v(u − 1) = 1/7` or
  `v(u − 1) = 1/(6 · 7^i)` for some `i ≥ 1`.
* `exists_tie`: in a vanishing finite sum with a nonzero term, two different nonzero terms have
  the same norm. `val_denom`: a nonzero root `x` of a nonzero rational polynomial of degree at
  most `d` has `m · v(x) ∈ ℤ` for some `1 ≤ m ≤ d` (two terms of the polynomial tie). This is
  the only fact about ramification that is used: the paper's "`42 ∤ e`" is replaced by the
  degree of the number field (`val_denom_emb`).
* `ram_seventh`: with such an `m ≤ 41`, `v(u − 1) = 1/7`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.FlatExtra NahmDR.ProdExtra NahmDR.Gauss7
  NahmDR.Val7 NahmDR.Ncap

namespace NahmDR.Ram24

/-! ## Lemma 24.2 -/

theorem pow_seven_succ' (u : C7) (K : ℕ) : u ^ 7 ^ (K + 1) = (u ^ 7) ^ 7 ^ K := by
  rw [pow_succ' (7 : ℕ) K, pow_mul]

/-- **Lemma 24.2** (the ramification alternative). For a principal unit `u ≠ 1` with
`v(u^{7^k} − 1) = k`, `k ≥ 1`: either `v(u − 1) = 1/7`, or `7^i v(u − 1) = 1/6` for some
`i ≥ 1`. -/
theorem ram_alt {u : C7} (h0 : u - 1 ≠ 0) (h1 : ‖u - 1‖ < 1) {k : ℕ} (hk : 1 ≤ k)
    (hv : val (u ^ 7 ^ k - 1) = (k : ℝ)) :
    val (u - 1) = 1 / 7 ∨ ∃ i : ℕ, 1 ≤ i ∧ (7 : ℝ) ^ i * val (u - 1) = 1 / 6 := by
  have hθ : 0 < val (u - 1) := (val_pos h0).mpr h1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  -- `7^(c+1) θ = c + 1` with `7^c θ < 1/6` gives `θ = 1/7`
  have key : ∀ c : ℕ, (7 : ℝ) ^ (c + 1) * val (u - 1) = ((c + 1 : ℕ) : ℝ) →
      (7 : ℝ) ^ c * val (u - 1) < 1 / 6 → val (u - 1) = 1 / 7 := by
    intro c e1 e2
    rw [pow_succ] at e1
    push_cast at e1
    have hc : (c : ℝ) < 1 := by linarith
    have hc' : c < 1 := by exact_mod_cast hc
    have hc0 : c = 0 := by omega
    subst hc0
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at e1
    linarith
  by_cases htie : ∃ i : ℕ, (7 : ℝ) ^ i * val (u - 1) = 1 / 6
  · obtain ⟨i, hi⟩ := htie
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · -- a tie at the first step is too deep
      exfalso
      subst hi0
      rw [pow_zero, one_mul] at hi
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
      have ht := pow7_tie' h0 h1 hi
      rw [pow_seven_succ'] at hv
      by_cases hP : u ^ 7 - 1 = 0
      · have e : u ^ 7 = 1 := sub_eq_zero.mp hP
        rw [e, one_pow, sub_self] at hv
        have hz : val (0 : C7) = 0 := by
          unfold val
          rw [norm_zero, Real.logb_zero, neg_zero]
        rw [hz] at hv
        linarith
      · have hge : 7 / 6 ≤ val (u ^ 7 - 1) := ht.val_ge hP
        have hl : 1 / 6 < val (u ^ 7 - 1) := by linarith
        have hs : ‖u ^ 7 - 1‖ < 1 := (val_pos hP).mp (by linarith)
        obtain ⟨-, -, sv⟩ := pow7_iter_high hP hs hl n
        rw [sv] at hv
        push_cast at hv
        linarith
    · exact Or.inr ⟨i, hipos, hi⟩
  · left
    have hnt : ∀ i : ℕ, (7 : ℝ) ^ i * val (u - 1) ≠ 1 / 6 := fun i h => htie ⟨i, h⟩
    obtain ⟨j, hlow, hhigh⟩ := exists_cross hθ hnt
    by_cases hjk : j ≤ k
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hjk
      obtain ⟨-, sv⟩ := pow7_iter h0 h1 j hlow hhigh n
      rw [sv] at hv
      push_cast at hv
      have hj : (7 : ℝ) ^ j * val (u - 1) = (j : ℝ) := by linarith
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · exfalso
        rw [hj0, pow_zero, one_mul, Nat.cast_zero] at hj
        exact hθ.ne' hj
      · obtain ⟨c, rfl⟩ : ∃ c : ℕ, j = c + 1 := ⟨j - 1, by omega⟩
        exact key c hj (hlow c (Nat.lt_succ_self c))
    · have hkj : k < j := not_le.mp hjk
      obtain ⟨-, sv⟩ := pow7_below h0 h1 j hlow (le_of_lt hkj)
      rw [sv] at hv
      obtain ⟨c, rfl⟩ : ∃ c : ℕ, k = c + 1 := ⟨k - 1, by omega⟩
      exact key c hv (hlow c (by omega))

/-- With `m · v(u − 1) ∈ ℤ` for some `1 ≤ m ≤ 41` ("`42 ∤ e`"): `v(u − 1) = 1/7`. -/
theorem ram_seventh {u : C7} (h0 : u - 1 ≠ 0) (h1 : ‖u - 1‖ < 1) {k : ℕ} (hk : 1 ≤ k)
    (hv : val (u ^ 7 ^ k - 1) = (k : ℝ)) {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 41) {N : ℤ}
    (hN : (m : ℝ) * val (u - 1) = (N : ℝ)) : val (u - 1) = 1 / 7 := by
  rcases ram_alt h0 h1 hk hv with h | ⟨i, hi1, hi⟩
  · exact h
  · exfalso
    have hθ : 0 < val (u - 1) := (val_pos h0).mpr h1
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      rw [← hN]
      exact mul_pos hm0 hθ
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have h' : (0 : ℤ) < N := by exact_mod_cast hNpos
      have h'' : (1 : ℤ) ≤ N := by omega
      exact_mod_cast h''
    obtain ⟨c, rfl⟩ : ∃ c : ℕ, i = c + 1 := ⟨i - 1, by omega⟩
    have h7 : (1 : ℝ) ≤ (7 : ℝ) ^ c := one_le_pow₀ (by norm_num)
    rw [pow_succ] at hi
    -- `m = 6 · 7^i · N ≥ 42`
    have e : (m : ℝ) = 6 * ((7 : ℝ) ^ c * 7) * (N : ℝ) := by
      linear_combination (6 * ((7 : ℝ) ^ c * 7)) * hN - (6 * (m : ℝ)) * hi
    have hprod : (1 : ℝ) * 1 ≤ (7 : ℝ) ^ c * (N : ℝ) :=
      mul_le_mul h7 hN1 (by norm_num) (by linarith)
    have hge : (42 : ℝ) ≤ (m : ℝ) := by
      rw [e]
      linarith
    have hle : (m : ℝ) ≤ 41 := by exact_mod_cast hm
    linarith

/-! ## Two terms of a vanishing sum tie -/

theorem norm_sum_lt {ι : Type*} [DecidableEq ι] (f : ι → C7) {r : ℝ} (hr : 0 < r) :
    ∀ s : Finset ι, (∀ i ∈ s, ‖f i‖ < r) → ‖∑ i ∈ s, f i‖ < r := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty, norm_zero]
    exact hr
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    have h1 : ‖f a‖ < r := h a (Finset.mem_insert_self a s)
    have h2 : ‖∑ i ∈ s, f i‖ < r := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 h2)

/-- A finite sum with one term strictly larger than all the others is not zero. -/
theorem sum_ne_zero_of_dominant {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → C7)
    {i0 : ι} (hi0 : i0 ∈ s) (hf0 : f i0 ≠ 0) (hdom : ∀ i ∈ s, i ≠ i0 → ‖f i‖ < ‖f i0‖) :
    ∑ i ∈ s, f i ≠ 0 := by
  have hpos : 0 < ‖f i0‖ := norm_pos_iff.mpr hf0
  have hrest : ‖∑ i ∈ s.erase i0, f i‖ < ‖f i0‖ :=
    norm_sum_lt f hpos (s.erase i0) fun i hi =>
      hdom i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  have e : ∑ i ∈ s, f i = f i0 + ∑ i ∈ s.erase i0, f i := (Finset.add_sum_erase s f hi0).symm
  intro h
  have hn : ‖f i0 + ∑ i ∈ s.erase i0, f i‖ = ‖f i0‖ := nadd_of_lt hrest
  rw [← e, h, norm_zero] at hn
  exact hpos.ne hn

/-- **The tie principle.** In a vanishing finite sum with a nonzero term, two different nonzero
terms have the same norm. -/
theorem exists_tie {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → C7)
    (hsum : ∑ i ∈ s, f i = 0) {i1 : ι} (hi1 : i1 ∈ s) (hf1 : f i1 ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ f i ≠ 0 ∧ f j ≠ 0 ∧ ‖f i‖ = ‖f j‖ := by
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image s (fun i => ‖f i‖) ⟨i1, hi1⟩
  have hpos : 0 < ‖f i0‖ := lt_of_lt_of_le (norm_pos_iff.mpr hf1) (hmax i1 hi1)
  have hf0 : f i0 ≠ 0 := norm_pos_iff.mp hpos
  by_contra hno
  refine sum_ne_zero_of_dominant s f hi0 hf0 (fun i hi hne => ?_) hsum
  refine lt_of_le_of_ne (hmax i hi) fun h => hno ⟨i, hi, i0, hi0, hne, ?_, hf0, h⟩
  intro hz
  rw [hz, norm_zero] at h
  exact hpos.ne h

/-! ## Denominators of valuations -/

theorem tie_two {c : ℕ → ℚ} {x : C7} (hx : x ≠ 0) {d i j : ℕ} (hij : i < j) (hj : j ≤ d)
    (hci : (c i : C7) * x ^ i ≠ 0) (hcj : (c j : C7) * x ^ j ≠ 0)
    (h : ‖(c i : C7) * x ^ i‖ = ‖(c j : C7) * x ^ j‖) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ d ∧ ∃ N : ℤ, (m : ℝ) * val x = (N : ℝ) := by
  have hci0 : c i ≠ 0 := fun h0 => hci (by rw [h0, Rat.cast_zero, zero_mul])
  have hcj0 : c j ≠ 0 := fun h0 => hcj (by rw [h0, Rat.cast_zero, zero_mul])
  obtain ⟨ni, hni⟩ := val_rat hci0
  obtain ⟨nj, hnj⟩ := val_rat hcj0
  have hv := val_eq_of_norm_eq h
  rw [val_mul (rat_ne_zero hci0) (pow_ne_zero i hx), val_mul (rat_ne_zero hcj0) (pow_ne_zero j hx),
    val_pow, val_pow, hni, hnj] at hv
  refine ⟨j - i, by omega, by omega, ni - nj, ?_⟩
  rw [Nat.cast_sub (le_of_lt hij), Int.cast_sub]
  linarith

/-- **Denominators of valuations.** A nonzero root `x` of `∑_{i ≤ d} cᵢ Tⁱ` with rational
coefficients, not all zero: `m · v(x) ∈ ℤ` for some `1 ≤ m ≤ d`. -/
theorem val_denom {d : ℕ} (c : ℕ → ℚ) {x : C7} (hx : x ≠ 0)
    (hroot : ∑ i ∈ Finset.range (d + 1), (c i : C7) * x ^ i = 0) {i1 : ℕ} (hi1 : i1 ≤ d)
    (hc1 : c i1 ≠ 0) : ∃ m : ℕ, 1 ≤ m ∧ m ≤ d ∧ ∃ N : ℤ, (m : ℝ) * val x = (N : ℝ) := by
  have hf1 : (c i1 : C7) * x ^ i1 ≠ 0 := mul_ne_zero (rat_ne_zero hc1) (pow_ne_zero i1 hx)
  obtain ⟨i, hi, j, hj, hij, hfi, hfj, h⟩ :=
    exists_tie (Finset.range (d + 1)) (fun i => (c i : C7) * x ^ i) hroot
      (Finset.mem_range.mpr (by omega)) hf1
  have hi' : i ≤ d := by
    have := Finset.mem_range.mp hi
    omega
  have hj' : j ≤ d := by
    have := Finset.mem_range.mp hj
    omega
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact tie_two hx hlt hj' hfi hfj h
  · exact tie_two hx hgt hi' hfj hfi h.symm

section Field

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- **Denominators of valuations in a number field**: for `w ∈ K` and an embedding `σ` into
`ℚ̄₇` with `σ(w) ≠ 0`, `m · v(σ w) ∈ ℤ` for some `1 ≤ m ≤ [K : ℚ]`. -/
theorem val_denom_emb (σ : K →ₐ[ℚ] PadicAlgCl 7) {w : K} (hw : w ≠ 0) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ Module.finrank ℚ K ∧ ∃ N : ℤ, (m : ℝ) * val (emb σ w) = (N : ℝ) := by
  have hint : IsIntegral ℚ w := Algebra.IsIntegral.isIntegral w
  have hmon := minpoly.monic hint
  have hdeg : (minpoly ℚ w).natDegree ≤ Module.finrank ℚ K := minpoly.natDegree_le w
  have hx : emb σ w ≠ 0 := (map_ne_zero (emb σ)).mpr hw
  have h0 : (minpoly ℚ w).eval₂ (algebraMap ℚ K) w = 0 := by
    rw [← Polynomial.aeval_def]
    exact minpoly.aeval ℚ w
  have h1 := congrArg (emb σ) h0
  rw [Polynomial.hom_eval₂, map_zero (emb σ), Polynomial.eval₂_eq_sum_range] at h1
  have h2 : ∑ i ∈ Finset.range ((minpoly ℚ w).natDegree + 1),
      (((minpoly ℚ w).coeff i : ℚ) : C7) * emb σ w ^ i = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
    rw [eq_ratCast ((emb σ).comp (algebraMap ℚ K)) ((minpoly ℚ w).coeff i)]
  have hlead : (minpoly ℚ w).coeff (minpoly ℚ w).natDegree ≠ 0 := by
    rw [hmon.coeff_natDegree]
    exact one_ne_zero
  obtain ⟨m, hm1, hm, N, hN⟩ := val_denom (fun i => (minpoly ℚ w).coeff i) hx h2 le_rfl hlead
  exact ⟨m, hm1, hm.trans hdeg, N, hN⟩

end Field

end NahmDR.Ram24
