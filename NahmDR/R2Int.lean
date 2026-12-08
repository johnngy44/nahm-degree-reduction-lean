import NahmDR.R2Ser

/-!
# Row R2: four roots of a nearly monic series

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23
(Lemma 23.2 and the proofs of Lemma 23.3 and Theorem 23.4), in a pointwise form.

Let `u₀, …, u₃` be distinct points of the open unit disc of `ℂ₇` and
`P = ∏ (X - uᵢ) = X⁴ + c₃X³ + c₂X² + c₁X + c₀` (`qc0 … qc3`).

* **Interpolation** (`interp`). If every `uᵢ` is a zero of `X⁴ + L(X) + H(X)`, with `L` a cubic
  and `H` a power series whose coefficients are at most `ε`, then `‖cⱼ - Lⱼ‖ ≤ ε`. Proof: the
  reductions `rv n` of `Xⁿ` modulo `P` are bounded by `1` and decay like `ρⁿ`, so
  `Q = ∑ Hₙ (Xⁿ mod P)` is a cubic with coefficients at most `ε` and `Q(uᵢ) = H(uᵢ)`; then
  `P - X⁴ - L - Q` is a cubic with four zeros. This replaces the uniform Weierstrass
  preparation of Lemma 23.2: no division by root differences, no limit of factorizations.
* **The factorization** (`factor4`). A series `R` over `ℤ₇` with `‖rₙ‖ ≤ ε < 1` for `n < 4` and
  `r₄` a unit is `V (X⁴ + L + H)` with `V` a unit, `‖Lⱼ‖ ≤ ε`, `‖Hₙ‖ ≤ ε²`, and
  `L = (r₀ + r₁X + r₂X² + r₃X³) κ` modulo `X⁴`, `κ` the inverse of `r₄ + r₅X + …`.
* **Power sums** (`psum_rec`, `norm_psum`): Newton's identities for four roots.
* **The root of largest norm** (`root_cube`): the Newton-polygon step of Theorem 23.4. If
  `‖c₁‖ = ε`, `‖c₂‖, ‖c₃‖ ≤ ε` and `‖c₀‖³ < ε⁴`, the largest root has `‖u‖³ = ε` and
  `‖P'(u)‖ = ε`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 Filter Topology

namespace NahmDR.R2

/-! ## Ultrametric helpers -/

theorem nle_add2 {x y : C7} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (C7.isNonarchimedean x y).trans (max_le hx hy)

theorem nle_sub2 {x y : C7} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact nle_add2 hx (by rwa [norm_neg])

theorem nlt_add2 {x y : C7} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x + y‖ < r :=
  (C7.isNonarchimedean x y).trans_lt (max_lt hx hy)

/-- A dominant term decides the norm. -/
theorem norm_add_dom {x y : C7} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

theorem nle_sub_mul {x y : C7} {t B : ℝ} (ht : 0 ≤ t) (hx : ‖x‖ * t ≤ B) (hy : ‖y‖ * t ≤ B) :
    ‖x - y‖ * t ≤ B := by
  have h : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
    have h' := C7.isNonarchimedean x (-y)
    rwa [← sub_eq_add_neg, norm_neg] at h'
  calc ‖x - y‖ * t ≤ max ‖x‖ ‖y‖ * t := mul_le_mul_of_nonneg_right h ht
    _ = max (‖x‖ * t) (‖y‖ * t) := max_mul_of_nonneg _ _ ht
    _ ≤ B := max_le hx hy

/-- Finite sums in `ℂ₇`. -/
theorem norm_sum_le_C7 {ι : Type*} (s : Finset ι) (f : ι → C7) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact nle_add2 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem norm_num_le (n : ℕ) : ‖(n : C7)‖ ≤ 1 := NahmDR.TPoint.norm_nat_le_one n

/-! ## The quartic with four given roots -/

section Quartic

variable (u : Fin 4 → C7)

def qc0 : C7 := u 0 * u 1 * u 2 * u 3

def qc1 : C7 := -(u 0 * u 1 * u 2 + u 0 * u 1 * u 3 + u 0 * u 2 * u 3 + u 1 * u 2 * u 3)

def qc2 : C7 := u 0 * u 1 + u 0 * u 2 + u 0 * u 3 + u 1 * u 2 + u 1 * u 3 + u 2 * u 3

def qc3 : C7 := -(u 0 + u 1 + u 2 + u 3)

/-- The coefficient vector `(c₀, c₁, c₂, c₃)`. -/
def qv : Fin 4 → C7 := ![qc0 u, qc1 u, qc2 u, qc3 u]

theorem quartic_eq (z : C7) :
    z ^ 4 + qc3 u * z ^ 3 + qc2 u * z ^ 2 + qc1 u * z + qc0 u = ∏ j : Fin 4, (z - u j) := by
  rw [Fin.prod_univ_four]
  simp only [qc0, qc1, qc2, qc3]
  ring

theorem quartic_root (i : Fin 4) :
    u i ^ 4 + qc3 u * u i ^ 3 + qc2 u * u i ^ 2 + qc1 u * u i + qc0 u = 0 := by
  rw [quartic_eq]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

theorem norm_qc {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ∀ i, ‖u i‖ ≤ ρ) :
    ‖qc0 u‖ ≤ ρ ^ 4 ∧ ‖qc1 u‖ ≤ ρ ^ 3 ∧ ‖qc2 u‖ ≤ ρ ^ 2 ∧ ‖qc3 u‖ ≤ ρ := by
  have p2 : ∀ i j, ‖u i * u j‖ ≤ ρ ^ 2 := fun i j => by
    rw [norm_mul, sq]
    exact mul_le_mul (hu i) (hu j) (norm_nonneg _) hρ
  have p3 : ∀ i j k, ‖u i * u j * u k‖ ≤ ρ ^ 3 := fun i j k => by
    rw [norm_mul, pow_succ]
    exact mul_le_mul (p2 i j) (hu k) (norm_nonneg _) (by positivity)
  have p4 : ∀ i j k l, ‖u i * u j * u k * u l‖ ≤ ρ ^ 4 := fun i j k l => by
    rw [norm_mul, pow_succ]
    exact mul_le_mul (p3 i j k) (hu l) (norm_nonneg _) (by positivity)
  refine ⟨p4 0 1 2 3, ?_, ?_, ?_⟩
  · rw [qc1, norm_neg]
    exact nle_add2 (nle_add2 (nle_add2 (p3 0 1 2) (p3 0 1 3)) (p3 0 2 3)) (p3 1 2 3)
  · rw [qc2]
    exact nle_add2 (nle_add2 (nle_add2 (nle_add2 (nle_add2 (p2 0 1) (p2 0 2)) (p2 0 3))
      (p2 1 2)) (p2 1 3)) (p2 2 3)
  · rw [qc3, norm_neg]
    exact nle_add2 (nle_add2 (nle_add2 (hu 0) (hu 1)) (hu 2)) (hu 3)

end Quartic

/-! ## Reduction modulo the quartic -/

section Rem

variable (c : Fin 4 → C7)

/-- The coefficients of `Xⁿ` modulo `X⁴ + c₃X³ + c₂X² + c₁X + c₀`. -/
def rv : ℕ → Fin 4 → C7
  | 0 => ![1, 0, 0, 0]
  | n + 1 => ![-(rv n 3 * c 0), rv n 0 - rv n 3 * c 1, rv n 1 - rv n 3 * c 2,
      rv n 2 - rv n 3 * c 3]

theorem rv_succ0 (n : ℕ) : rv c (n + 1) 0 = -(rv c n 3 * c 0) := rfl
theorem rv_succ1 (n : ℕ) : rv c (n + 1) 1 = rv c n 0 - rv c n 3 * c 1 := rfl
theorem rv_succ2 (n : ℕ) : rv c (n + 1) 2 = rv c n 1 - rv c n 3 * c 2 := rfl
theorem rv_succ3 (n : ℕ) : rv c (n + 1) 3 = rv c n 2 - rv c n 3 * c 3 := rfl

/-- The value of a cubic with coefficient vector `r`. -/
def ev4 (r : Fin 4 → C7) (z : C7) : C7 := r 0 + r 1 * z + r 2 * z ^ 2 + r 3 * z ^ 3

theorem ev4_rv {z : C7} (hz : z ^ 4 + c 3 * z ^ 3 + c 2 * z ^ 2 + c 1 * z + c 0 = 0) (n : ℕ) :
    ev4 (rv c n) z = z ^ n := by
  induction n with
  | zero =>
    show (1 : C7) + 0 * z + 0 * z ^ 2 + 0 * z ^ 3 = z ^ 0
    ring
  | succ n ih =>
    rw [ev4] at ih ⊢
    rw [rv_succ0, rv_succ1, rv_succ2, rv_succ3]
    linear_combination z * ih - rv c n 3 * hz

theorem norm_rv_le_one (h0 : ‖c 0‖ ≤ 1) (h1 : ‖c 1‖ ≤ 1) (h2 : ‖c 2‖ ≤ 1) (h3 : ‖c 3‖ ≤ 1)
    (n : ℕ) : ‖rv c n 0‖ ≤ 1 ∧ ‖rv c n 1‖ ≤ 1 ∧ ‖rv c n 2‖ ≤ 1 ∧ ‖rv c n 3‖ ≤ 1 := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ‖(1 : C7)‖ ≤ 1
      simp
    · show ‖(0 : C7)‖ ≤ 1
      simp
    · show ‖(0 : C7)‖ ≤ 1
      simp
    · show ‖(0 : C7)‖ ≤ 1
      simp
  | succ n ih =>
    obtain ⟨i0, i1, i2, i3⟩ := ih
    have k : ∀ {x : C7}, ‖x‖ ≤ 1 → ‖rv c n 3 * x‖ ≤ 1 := fun hx => by
      rw [norm_mul]
      exact mul_le_one₀ i3 (norm_nonneg _) hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rv_succ0, norm_neg]
      exact k h0
    · rw [rv_succ1]
      exact nle_sub2 i0 (k h1)
    · rw [rv_succ2]
      exact nle_sub2 i1 (k h2)
    · rw [rv_succ3]
      exact nle_sub2 i2 (k h3)

/-- The reductions decay like `ρⁿ` when `‖cⱼ‖ ≤ ρ^{4-j}`. -/
theorem norm_rv_decay {ρ : ℝ} (hρ : 0 < ρ) (h0 : ‖c 0‖ ≤ ρ ^ 4) (h1 : ‖c 1‖ ≤ ρ ^ 3)
    (h2 : ‖c 2‖ ≤ ρ ^ 2) (h3 : ‖c 3‖ ≤ ρ) (n : ℕ) :
    ‖rv c n 0‖ ≤ ρ ^ n ∧ ‖rv c n 1‖ * ρ ≤ ρ ^ n ∧ ‖rv c n 2‖ * ρ ^ 2 ≤ ρ ^ n ∧
      ‖rv c n 3‖ * ρ ^ 3 ≤ ρ ^ n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ‖(1 : C7)‖ ≤ ρ ^ 0
      simp
    · show ‖(0 : C7)‖ * ρ ≤ ρ ^ 0
      simp
    · show ‖(0 : C7)‖ * ρ ^ 2 ≤ ρ ^ 0
      simp
    · show ‖(0 : C7)‖ * ρ ^ 3 ≤ ρ ^ 0
      simp
  | succ n ih =>
    obtain ⟨i0, i1, i2, i3⟩ := ih
    have hρ0 : 0 ≤ ρ := hρ.le
    -- `‖r₃ cⱼ‖ ρ^j ≤ ρⁿ ⬝ ρ`-type bounds
    have k : ∀ (j : Fin 4) (e : ℕ), ‖c j‖ ≤ ρ ^ (4 - e) → e ≤ 3 →
        ‖rv c n 3 * c j‖ * ρ ^ e ≤ ρ ^ (n + 1) := by
      intro j e hj he
      rw [norm_mul]
      calc ‖rv c n 3‖ * ‖c j‖ * ρ ^ e ≤ ‖rv c n 3‖ * ρ ^ (4 - e) * ρ ^ e := by
            gcongr
        _ = ‖rv c n 3‖ * ρ ^ 3 * ρ := by
            rw [mul_assoc, ← pow_add, show 4 - e + e = 3 + 1 by omega, pow_succ, ← mul_assoc]
        _ ≤ ρ ^ n * ρ := mul_le_mul_of_nonneg_right i3 hρ0
        _ = ρ ^ (n + 1) := (pow_succ ρ n).symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rv_succ0, norm_neg]
      have := k 0 0 (by simpa using h0) (by norm_num)
      simpa using this
    · rw [rv_succ1]
      have a1 : ‖rv c n 0‖ * ρ ≤ ρ ^ (n + 1) := by
        calc ‖rv c n 0‖ * ρ ≤ ρ ^ n * ρ := mul_le_mul_of_nonneg_right i0 hρ0
          _ = ρ ^ (n + 1) := (pow_succ ρ n).symm
      have b1 : ‖rv c n 3 * c 1‖ * ρ ≤ ρ ^ (n + 1) := by
        have := k 1 1 (by simpa using h1) (by norm_num)
        simpa using this
      exact nle_sub_mul hρ0 a1 b1
    · rw [rv_succ2]
      have a2 : ‖rv c n 1‖ * ρ ^ 2 ≤ ρ ^ (n + 1) := by
        calc ‖rv c n 1‖ * ρ ^ 2 = ‖rv c n 1‖ * ρ * ρ := by ring
          _ ≤ ρ ^ n * ρ := mul_le_mul_of_nonneg_right i1 hρ0
          _ = ρ ^ (n + 1) := (pow_succ ρ n).symm
      have b2 : ‖rv c n 3 * c 2‖ * ρ ^ 2 ≤ ρ ^ (n + 1) := k 2 2 (by simpa using h2) (by norm_num)
      exact nle_sub_mul (by positivity) a2 b2
    · rw [rv_succ3]
      have a3 : ‖rv c n 2‖ * ρ ^ 3 ≤ ρ ^ (n + 1) := by
        calc ‖rv c n 2‖ * ρ ^ 3 = ‖rv c n 2‖ * ρ ^ 2 * ρ := by ring
          _ ≤ ρ ^ n * ρ := mul_le_mul_of_nonneg_right i2 hρ0
          _ = ρ ^ (n + 1) := (pow_succ ρ n).symm
      have b3 : ‖rv c n 3 * c 3‖ * ρ ^ 3 ≤ ρ ^ (n + 1) := k 3 3 (by simpa using h3) (by norm_num)
      exact nle_sub_mul (by positivity) a3 b3

end Rem

/-! ## A cubic with four zeros -/

theorem cubic_zero {u : Fin 4 → C7} (hinj : Function.Injective u) {Δ : Fin 4 → C7}
    (h : ∀ i, ev4 Δ (u i) = 0) : Δ 0 = 0 ∧ Δ 1 = 0 ∧ Δ 2 = 0 ∧ Δ 3 = 0 := by
  set p : Polynomial C7 := Polynomial.C (Δ 3) * Polynomial.X ^ 3 +
    Polynomial.C (Δ 2) * Polynomial.X ^ 2 + Polynomial.C (Δ 1) * Polynomial.X +
      Polynomial.C (Δ 0) with hp
  have hdeg : p.natDegree < Fintype.card (Fin 4) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.natDegree_cubic_le (by norm_num)
  have hev : ∀ i, p.eval (u i) = 0 := by
    intro i
    rw [hp]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have := h i
    rw [ev4] at this
    linear_combination this
  have hp0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hinj hev hdeg
  have hc : ∀ k, p.coeff k = 0 := fun k => by rw [hp0, Polynomial.coeff_zero]
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  have c3 := hc 3
  rw [hp] at c0 c1 c2 c3
  simp [Polynomial.coeff_X, Polynomial.coeff_C] at c0 c1 c2 c3
  exact ⟨c0, c1, c2, c3⟩

/-! ## Interpolation -/

/-- One coefficient of the interpolating cubic: summable, and at most `ε`. -/
theorem interp_aux {H r : ℕ → C7} {ε ρ : ℝ} (hε : 0 ≤ ε) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hH : ∀ n, ‖H n‖ ≤ ε) (hr1 : ∀ n, ‖r n‖ ≤ 1) (hrd : ∀ n, ‖r n‖ * ρ ^ 3 ≤ ρ ^ n) :
    Summable (fun n => H n * r n) ∧ ‖∑' n, H n * r n‖ ≤ ε := by
  constructor
  · have hρ3 : 0 < ρ ^ 3 := by positivity
    have hnull : StrassmannC.Null fun n => H n * r n := by
      show Tendsto (fun n => ‖H n * r n‖) atTop (𝓝 0)
      have ht : Tendsto (fun n : ℕ => ε / ρ ^ 3 * ρ ^ n) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul (ε / ρ ^ 3)
        rwa [mul_zero] at this
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) ht
      rw [norm_mul]
      have hrn : ‖r n‖ ≤ ρ ^ n / ρ ^ 3 := by
        rw [le_div_iff₀ hρ3]
        exact hrd n
      calc ‖H n‖ * ‖r n‖ ≤ ε * (ρ ^ n / ρ ^ 3) := mul_le_mul (hH n) hrn (norm_nonneg _) hε
        _ = ε / ρ ^ 3 * ρ ^ n := by ring
    exact hnull.summable
  · refine StrassmannC.norm_tsum_le hε fun n => ?_
    rw [norm_mul]
    calc ‖H n‖ * ‖r n‖ ≤ ε * 1 := mul_le_mul (hH n) (hr1 n) (norm_nonneg _) hε
      _ = ε := mul_one ε

/-- **Interpolation.** If the four distinct points `uᵢ`, `‖uᵢ‖ ≤ ρ < 1`, are zeros of
`X⁴ + L(X) + H(X)` with `‖Hₙ‖ ≤ ε`, the coefficients of `∏ (X - uᵢ)` are within `ε` of `L`. -/
theorem interp {u : Fin 4 → C7} (hinj : Function.Injective u) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hu : ∀ i, ‖u i‖ ≤ ρ) {L : Fin 4 → C7} {H : ℕ → C7} {ε : ℝ} (hε : 0 ≤ ε)
    (hH : ∀ n, ‖H n‖ ≤ ε) (hroot : ∀ i, u i ^ 4 + ev4 L (u i) + StrassmannC.ev H (u i) = 0) :
    ‖qc0 u - L 0‖ ≤ ε ∧ ‖qc1 u - L 1‖ ≤ ε ∧ ‖qc2 u - L 2‖ ≤ ε ∧ ‖qc3 u - L 3‖ ≤ ε := by
  obtain ⟨n0, n1, n2, n3⟩ := norm_qc u hρ0.le hu
  have hρ1' : ρ ≤ 1 := hρ1.le
  have hc0 : ‖qv u 0‖ ≤ ρ ^ 4 := n0
  have hc1 : ‖qv u 1‖ ≤ ρ ^ 3 := n1
  have hc2 : ‖qv u 2‖ ≤ ρ ^ 2 := n2
  have hc3 : ‖qv u 3‖ ≤ ρ := n3
  have hρk : ∀ k : ℕ, ρ ^ k ≤ 1 := fun k => pow_le_one₀ hρ0.le hρ1'
  have root : ∀ i, u i ^ 4 + qv u 3 * u i ^ 3 + qv u 2 * u i ^ 2 + qv u 1 * u i + qv u 0 = 0 :=
    fun i => quartic_root u i
  have one := norm_rv_le_one (qv u) (hc0.trans (hρk 4)) (hc1.trans (hρk 3))
    (hc2.trans (hρk 2)) (hc3.trans hρ1')
  have dec := norm_rv_decay (qv u) hρ0 hc0 hc1 hc2 hc3
  have A0 := interp_aux hε hρ0 hρ1 hH (fun n => (one n).1) (fun n => by
    calc ‖rv (qv u) n 0‖ * ρ ^ 3 ≤ ‖rv (qv u) n 0‖ * 1 :=
          mul_le_mul_of_nonneg_left (hρk 3) (norm_nonneg _)
      _ ≤ ρ ^ n := by rw [mul_one]; exact (dec n).1)
  have A1 := interp_aux hε hρ0 hρ1 hH (fun n => (one n).2.1) (fun n => by
    calc ‖rv (qv u) n 1‖ * ρ ^ 3 = ‖rv (qv u) n 1‖ * ρ * ρ ^ 2 := by ring
      _ ≤ ρ ^ n * 1 := mul_le_mul (dec n).2.1 (hρk 2) (by positivity) (by positivity)
      _ = ρ ^ n := mul_one _)
  have A2 := interp_aux hε hρ0 hρ1 hH (fun n => (one n).2.2.1) (fun n => by
    calc ‖rv (qv u) n 2‖ * ρ ^ 3 = ‖rv (qv u) n 2‖ * ρ ^ 2 * ρ := by ring
      _ ≤ ρ ^ n * 1 := mul_le_mul (dec n).2.2.1 hρ1' hρ0.le (by positivity)
      _ = ρ ^ n := mul_one _)
  have A3 := interp_aux hε hρ0 hρ1 hH (fun n => (one n).2.2.2) (fun n => (dec n).2.2.2)
  set Q : Fin 4 → C7 := fun j => ∑' n, H n * rv (qv u) n j with hQ
  -- `Q` interpolates `H`
  have key : ∀ i, ev4 Q (u i) = StrassmannC.ev H (u i) := by
    intro i
    have h0 : HasSum (fun n => H n * rv (qv u) n 0) (Q 0) := A0.1.hasSum
    have h1 : HasSum (fun n => H n * rv (qv u) n 1 * u i) (Q 1 * u i) :=
      A1.1.hasSum.mul_right (u i)
    have h2 : HasSum (fun n => H n * rv (qv u) n 2 * u i ^ 2) (Q 2 * u i ^ 2) :=
      A2.1.hasSum.mul_right (u i ^ 2)
    have h3 : HasSum (fun n => H n * rv (qv u) n 3 * u i ^ 3) (Q 3 * u i ^ 3) :=
      A3.1.hasSum.mul_right (u i ^ 3)
    have h01 : HasSum (fun n => H n * rv (qv u) n 0 + H n * rv (qv u) n 1 * u i)
        (Q 0 + Q 1 * u i) := h0.add h1
    have h012 : HasSum (fun n => H n * rv (qv u) n 0 + H n * rv (qv u) n 1 * u i +
        H n * rv (qv u) n 2 * u i ^ 2) (Q 0 + Q 1 * u i + Q 2 * u i ^ 2) := h01.add h2
    have hall : HasSum (fun n => H n * rv (qv u) n 0 + H n * rv (qv u) n 1 * u i +
        H n * rv (qv u) n 2 * u i ^ 2 + H n * rv (qv u) n 3 * u i ^ 3) (ev4 Q (u i)) :=
      h012.add h3
    have e : (fun n => H n * rv (qv u) n 0 + H n * rv (qv u) n 1 * u i +
        H n * rv (qv u) n 2 * u i ^ 2 + H n * rv (qv u) n 3 * u i ^ 3) =
        fun n => H n * u i ^ n := by
      funext n
      have := ev4_rv (qv u) (root i) n
      rw [ev4] at this
      linear_combination H n * this
    rw [e] at hall
    rw [StrassmannC.ev]
    exact hall.tsum_eq.symm
  -- the difference is a cubic with four zeros
  have hΔ : ∀ i, ev4 (fun j => qv u j - L j - Q j) (u i) = 0 := by
    intro i
    have e1 := root i
    have e2 := hroot i
    have e3 := key i
    simp only [ev4] at e2 e3 ⊢
    linear_combination e1 - e2 - e3
  obtain ⟨z0, z1, z2, z3⟩ := cubic_zero hinj hΔ
  have q0 : qc0 u - L 0 = Q 0 := by
    have h : qv u 0 - L 0 - Q 0 = 0 := z0
    have e : qv u 0 = qc0 u := rfl
    rw [e] at h
    linear_combination h
  have q1 : qc1 u - L 1 = Q 1 := by
    have h : qv u 1 - L 1 - Q 1 = 0 := z1
    have e : qv u 1 = qc1 u := rfl
    rw [e] at h
    linear_combination h
  have q2 : qc2 u - L 2 = Q 2 := by
    have h : qv u 2 - L 2 - Q 2 = 0 := z2
    have e : qv u 2 = qc2 u := rfl
    rw [e] at h
    linear_combination h
  have q3 : qc3 u - L 3 = Q 3 := by
    have h : qv u 3 - L 3 - Q 3 = 0 := z3
    have e : qv u 3 = qc3 u := rfl
    rw [e] at h
    linear_combination h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [q0]; exact A0.2
  · rw [q1]; exact A1.2
  · rw [q2]; exact A2.2
  · rw [q3]; exact A3.2

/-! ## Power sums -/

/-- `pₙ = ∑ uᵢⁿ`. -/
def psum (u : Fin 4 → C7) (n : ℕ) : C7 := ∑ i : Fin 4, u i ^ n

theorem psum_rec (u : Fin 4 → C7) (n : ℕ) :
    psum u (n + 4) = -(qc0 u * psum u n + qc1 u * psum u (n + 1) + qc2 u * psum u (n + 2) +
      qc3 u * psum u (n + 3)) := by
  simp only [psum, Fin.sum_univ_four]
  have h0 := quartic_root u 0
  have h1 := quartic_root u 1
  have h2 := quartic_root u 2
  have h3 := quartic_root u 3
  linear_combination u 0 ^ n * h0 + u 1 ^ n * h1 + u 2 ^ n * h2 + u 3 ^ n * h3

theorem psum_zero (u : Fin 4 → C7) : psum u 0 = 4 := by
  simp only [psum, Fin.sum_univ_four, pow_zero]
  norm_num

theorem psum_one (u : Fin 4 → C7) : psum u 1 = -qc3 u := by
  simp only [psum, Fin.sum_univ_four, qc3, pow_one]
  ring

theorem psum_two (u : Fin 4 → C7) : psum u 2 = qc3 u ^ 2 - 2 * qc2 u := by
  simp only [psum, Fin.sum_univ_four, qc3, qc2]
  ring

theorem psum_three (u : Fin 4 → C7) :
    psum u 3 = -qc3 u ^ 3 + 3 * qc3 u * qc2 u - 3 * qc1 u := by
  simp only [psum, Fin.sum_univ_four, qc3, qc2, qc1]
  ring

/-- Numerals prime to `7` are units of `ℂ₇`; all naturals are integral. -/
theorem norm_two_C7 : ‖(2 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 2) (by decide)

theorem norm_three_C7 : ‖(3 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 3) (by decide)

theorem norm_four_C7 : ‖(4 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 4) (by decide)

/-- **Bounds on the power sums** when all `‖cⱼ‖ ≤ ε ≤ 1`. -/
theorem norm_psum {u : Fin 4 → C7} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (h0 : ‖qc0 u‖ ≤ ε)
    (h1 : ‖qc1 u‖ ≤ ε) (h2 : ‖qc2 u‖ ≤ ε) (h3 : ‖qc3 u‖ ≤ ε) :
    (∀ n, ‖psum u (n + 1)‖ ≤ ε) ∧ ‖psum u 4 + 4 * qc0 u‖ ≤ ε ^ 2 ∧
      (∀ n, ‖psum u (n + 5)‖ ≤ ε ^ 2) := by
  have hεε : ε ^ 2 ≤ ε := by nlinarith
  have m : ∀ {x y : C7}, ‖x‖ ≤ ε → ‖y‖ ≤ ε → ‖x * y‖ ≤ ε ^ 2 := fun hx hy => by
    rw [norm_mul, sq]
    exact mul_le_mul hx hy (norm_nonneg _) hε0
  have p1 : ‖psum u 1‖ ≤ ε := by rw [psum_one, norm_neg]; exact h3
  have h3sq : ‖qc3 u ^ 2‖ ≤ ε := by rw [sq]; exact (m h3 h3).trans hεε
  have p2 : ‖psum u 2‖ ≤ ε := by
    rw [psum_two]
    refine nle_sub2 h3sq ?_
    rw [norm_mul, norm_two_C7, one_mul]
    exact h2
  have p3 : ‖psum u 3‖ ≤ ε := by
    rw [psum_three]
    refine nle_sub2 (nle_add2 ?_ ?_) ?_
    · rw [norm_neg, pow_succ]
      exact (m h3sq h3).trans hεε
    · rw [mul_assoc, norm_mul, norm_three_C7, one_mul]
      exact (m h3 h2).trans hεε
    · rw [norm_mul, norm_three_C7, one_mul]
      exact h1
  have p4e : ‖psum u 4 + 4 * qc0 u‖ ≤ ε ^ 2 := by
    have r := psum_rec u 0
    simp only [zero_add, psum_zero] at r
    have e : psum u 4 + 4 * qc0 u =
        -(qc1 u * psum u 1 + qc2 u * psum u 2 + qc3 u * psum u 3) := by
      rw [r]
      ring
    rw [e, norm_neg]
    exact nle_add2 (nle_add2 (m h1 p1) (m h2 p2)) (m h3 p3)
  have p4 : ‖psum u 4‖ ≤ ε := by
    have e : psum u 4 = (psum u 4 + 4 * qc0 u) - 4 * qc0 u := by ring
    rw [e]
    refine nle_sub2 (p4e.trans hεε) ?_
    rw [norm_mul, norm_four_C7, one_mul]
    exact h0
  -- a sliding window of four consecutive power sums
  have W : ∀ n, ‖psum u (n + 1)‖ ≤ ε ∧ ‖psum u (n + 2)‖ ≤ ε ∧ ‖psum u (n + 3)‖ ≤ ε ∧
      ‖psum u (n + 4)‖ ≤ ε := by
    intro n
    induction n with
    | zero => exact ⟨p1, p2, p3, p4⟩
    | succ n ih =>
      obtain ⟨q1, q2, q3, q4⟩ := ih
      refine ⟨q2, q3, q4, ?_⟩
      have r := psum_rec u (n + 1)
      have e : psum u (n + 1 + 4) = -(qc0 u * psum u (n + 1) + qc1 u * psum u (n + 2) +
          qc2 u * psum u (n + 3) + qc3 u * psum u (n + 4)) := r
      rw [e, norm_neg]
      exact (nle_add2 (nle_add2 (nle_add2 (m h0 q1) (m h1 q2)) (m h2 q3)) (m h3 q4)).trans hεε
  refine ⟨fun n => (W n).1, p4e, fun n => ?_⟩
  obtain ⟨q1, q2, q3, q4⟩ := W n
  have r := psum_rec u (n + 1)
  have e : psum u (n + 5) = -(qc0 u * psum u (n + 1) + qc1 u * psum u (n + 2) +
      qc2 u * psum u (n + 3) + qc3 u * psum u (n + 4)) := r
  rw [e, norm_neg]
  exact nle_add2 (nle_add2 (nle_add2 (m h0 q1) (m h1 q2)) (m h2 q3)) (m h3 q4)

/-- **Sums over the four roots.** For an integral series, `∑ᵢ g(uᵢ) = ∑ₙ gₙ pₙ`. -/
theorem sum_ev_eq {u : Fin 4 → C7} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hu : ∀ i, ‖u i‖ ≤ ρ)
    {g : ℕ → C7} (hg : ∀ n, ‖g n‖ ≤ 1) :
    ∑ i : Fin 4, StrassmannC.ev g (u i) = ∑' n, g n * psum u n := by
  have hs : ∀ i : Fin 4, Summable fun n => g n * u i ^ n := by
    intro i
    have hn : StrassmannC.Null fun n => g n * u i ^ n := by
      show Tendsto (fun n => ‖g n * u i ^ n‖) atTop (𝓝 0)
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)
      rw [norm_mul, norm_pow]
      calc ‖g n‖ * ‖u i‖ ^ n ≤ 1 * ρ ^ n :=
            mul_le_mul (hg n) (pow_le_pow_left₀ (norm_nonneg _) (hu i) n) (by positivity)
              zero_le_one
        _ = ρ ^ n := one_mul _
    exact hn.summable
  have h := hasSum_sum (s := Finset.univ) fun i _ => (hs i).hasSum
  simp only [StrassmannC.ev]
  rw [← h.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [psum, Finset.mul_sum]

/-! ## The root of largest norm -/

/-- **The Newton-polygon step.** If `‖c₁‖ = ε`, `‖c₂‖, ‖c₃‖ ≤ ε` and `‖c₀‖³ < ε⁴`, the root
of largest norm has `‖u‖³ = ε` and `‖P'(u)‖ = ε`. -/
theorem root_cube {u : Fin 4 → C7} (hu1 : ∀ i, ‖u i‖ < 1) {ε : ℝ} (hε0 : 0 < ε)
    (h1 : ‖qc1 u‖ = ε) (h2 : ‖qc2 u‖ ≤ ε) (h3 : ‖qc3 u‖ ≤ ε) (h0 : ‖qc0 u‖ ^ 3 < ε ^ 4) :
    ∃ i, ‖u i‖ ^ 3 = ε ∧
      ‖4 * u i ^ 3 + 3 * qc3 u * u i ^ 2 + 2 * qc2 u * u i + qc1 u‖ = ε := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖u j‖) Finset.univ_nonempty
  have hall : ∀ j, ‖u j‖ ≤ ‖u i‖ := fun j => hi j (Finset.mem_univ j)
  have hM0 : 0 ≤ ‖u i‖ := norm_nonneg _
  have hM1 : ‖u i‖ < 1 := hu1 i
  have hεM : ε ≤ ‖u i‖ ^ 3 := by
    rw [← h1]
    exact (norm_qc u hM0 hall).2.1
  have hMpos : 0 < ‖u i‖ := by
    rcases hM0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hεM
      norm_num at hεM
      linarith
  -- `‖c₀‖ < M⁴` as soon as `ε ≤ M³`
  have c0lt : ∀ {M : ℝ}, 0 ≤ M → ε ≤ M ^ 3 → ‖qc0 u‖ < M ^ 4 := by
    intro M hM hle
    by_contra hge
    push_neg at hge
    have a1 : (M ^ 4) ^ 3 ≤ ‖qc0 u‖ ^ 3 := pow_le_pow_left₀ (by positivity) hge 3
    have a2 : ε ^ 4 ≤ (M ^ 3) ^ 4 := pow_le_pow_left₀ hε0.le hle 4
    have a3 : (M ^ 4) ^ 3 = (M ^ 3) ^ 4 := by ring
    linarith
  have hM2le : ‖u i‖ ^ 3 ≤ ‖u i‖ ^ 2 := pow_le_pow_of_le_one hM0 hM1.le (by norm_num)
  have hM1le : ‖u i‖ ^ 3 ≤ ‖u i‖ := by
    calc ‖u i‖ ^ 3 ≤ ‖u i‖ ^ 1 := pow_le_pow_of_le_one hM0 hM1.le (by norm_num)
      _ = ‖u i‖ := pow_one _
  have hMε : ‖u i‖ ^ 3 ≤ ε := by
    by_contra hlt
    push_neg at hlt
    have hr := quartic_root u i
    have hrest : ‖qc3 u * u i ^ 3 + qc2 u * u i ^ 2 + qc1 u * u i + qc0 u‖ < ‖u i‖ ^ 4 := by
      refine nlt_add2 (nlt_add2 (nlt_add2 ?_ ?_) ?_) (c0lt hM0 hεM)
      · rw [norm_mul, norm_pow]
        calc ‖qc3 u‖ * ‖u i‖ ^ 3 ≤ ε * ‖u i‖ ^ 3 :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
          _ < ‖u i‖ * ‖u i‖ ^ 3 :=
              mul_lt_mul_of_pos_right (lt_of_lt_of_le hlt hM1le) (pow_pos hMpos 3)
          _ = ‖u i‖ ^ 4 := by ring
      · rw [norm_mul, norm_pow]
        calc ‖qc2 u‖ * ‖u i‖ ^ 2 ≤ ε * ‖u i‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ < ‖u i‖ ^ 2 * ‖u i‖ ^ 2 :=
              mul_lt_mul_of_pos_right (lt_of_lt_of_le hlt hM2le) (pow_pos hMpos 2)
          _ = ‖u i‖ ^ 4 := by ring
      · rw [norm_mul, h1]
        calc ε * ‖u i‖ < ‖u i‖ ^ 3 * ‖u i‖ := mul_lt_mul_of_pos_right hlt hMpos
          _ = ‖u i‖ ^ 4 := by ring
    have e : u i ^ 4 = -(qc3 u * u i ^ 3 + qc2 u * u i ^ 2 + qc1 u * u i + qc0 u) := by
      linear_combination hr
    have h4 : ‖u i ^ 4‖ = ‖u i‖ ^ 4 := norm_pow _ 4
    rw [e, norm_neg] at h4
    rw [h4] at hrest
    exact lt_irrefl _ hrest
  have hM3 : ‖u i‖ ^ 3 = ε := le_antisymm hMε hεM
  refine ⟨i, hM3, ?_⟩
  -- `u P'(u) = -3c₁u - (c₃u³ + 2c₂u² + 4c₀)`
  have hr := quartic_root u i
  have eP : u i * (4 * u i ^ 3 + 3 * qc3 u * u i ^ 2 + 2 * qc2 u * u i + qc1 u) =
      -(3 * qc1 u * u i) + -(qc3 u * u i ^ 3 + 2 * qc2 u * u i ^ 2 + 4 * qc0 u) := by
    linear_combination 4 * hr
  have hM2 : ‖u i‖ ^ 2 < ‖u i‖ := by
    calc ‖u i‖ ^ 2 = ‖u i‖ * ‖u i‖ := sq _
      _ < 1 * ‖u i‖ := mul_lt_mul_of_pos_right hM1 hMpos
      _ = ‖u i‖ := one_mul _
  have hM3' : ‖u i‖ ^ 3 < ‖u i‖ := lt_of_le_of_lt hM2le hM2
  have nd : ‖-(3 * qc1 u * u i)‖ = ε * ‖u i‖ := by
    rw [norm_neg, norm_mul, norm_mul, norm_three_C7, one_mul, h1]
  have hdom : ‖-(qc3 u * u i ^ 3 + 2 * qc2 u * u i ^ 2 + 4 * qc0 u)‖ <
      ‖-(3 * qc1 u * u i)‖ := by
    rw [nd, norm_neg]
    refine nlt_add2 (nlt_add2 ?_ ?_) ?_
    · rw [norm_mul, norm_pow]
      calc ‖qc3 u‖ * ‖u i‖ ^ 3 ≤ ε * ‖u i‖ ^ 3 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ < ε * ‖u i‖ := mul_lt_mul_of_pos_left hM3' hε0
    · rw [mul_assoc, norm_mul, norm_two_C7, one_mul, norm_mul, norm_pow]
      calc ‖qc2 u‖ * ‖u i‖ ^ 2 ≤ ε * ‖u i‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ < ε * ‖u i‖ := mul_lt_mul_of_pos_left hM2 hε0
    · rw [norm_mul, norm_four_C7, one_mul]
      calc ‖qc0 u‖ < ‖u i‖ ^ 4 := c0lt hM0 hεM
        _ = ‖u i‖ ^ 3 * ‖u i‖ := by ring
        _ = ε * ‖u i‖ := by rw [hM3]
  have hn := congrArg norm eP
  rw [norm_add_dom hdom, nd, norm_mul] at hn
  -- `‖u‖ ‖P'(u)‖ = ε ‖u‖`
  exact mul_left_cancel₀ hMpos.ne' (hn.trans (mul_comm _ _))

/-! ## The factorization of a nearly monic series -/

/-- The cubic `L₀ + L₁X + L₂X² + L₃X³` as a series. -/
def Lpoly (L : Fin 4 → ℤ_[7]) : PowerSeries ℤ_[7] :=
  C (L 0) * X ^ 0 + C (L 1) * X ^ 1 + C (L 2) * X ^ 2 + C (L 3) * X ^ 3

theorem coeff_Lpoly (L : Fin 4 → ℤ_[7]) (n : ℕ) :
    coeff n (Lpoly L) = (if n = 0 then L 0 else 0) + (if n = 1 then L 1 else 0) +
      (if n = 2 then L 2 else 0) + (if n = 3 then L 3 else 0) := by
  simp only [Lpoly, map_add, coeff_C_mul_X_pow]

theorem coeff_Lpoly_lt (L : Fin 4 → ℤ_[7]) :
    coeff 0 (Lpoly L) = L 0 ∧ coeff 1 (Lpoly L) = L 1 ∧ coeff 2 (Lpoly L) = L 2 ∧
      coeff 3 (Lpoly L) = L 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [coeff_Lpoly] <;> simp

theorem coeff_Lpoly_ge (L : Fin 4 → ℤ_[7]) {n : ℕ} (hn : 4 ≤ n) : coeff n (Lpoly L) = 0 := by
  rw [coeff_Lpoly, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp

theorem coeff_mul_le {f g : PowerSeries ℤ_[7]} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ n, ‖coeff n f‖ ≤ a) (hg : ∀ n, ‖coeff n g‖ ≤ b) (n : ℕ) :
    ‖coeff n (f * g)‖ ≤ a * b := by
  rw [coeff_mul, ← norm_ιC, map_sum]
  refine norm_sum_le_C7 _ _ (mul_nonneg ha hb) fun p _ => ?_
  rw [map_mul, norm_mul, norm_ιC, norm_ιC]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) ha

/-- `f = Lpoly (f₀, f₁, f₂, f₃) + X⁴ (f shifted by four)`. -/
theorem split4 (f : PowerSeries ℤ_[7]) :
    f = Lpoly ![coeff 0 f, coeff 1 f, coeff 2 f, coeff 3 f] +
      X ^ 4 * PowerSeries.mk (fun n => coeff (n + 4) f) := by
  ext n
  rw [map_add, coeff_X_pow_mul', coeff_Lpoly]
  rcases Nat.lt_or_ge n 4 with h | h
  · rw [if_neg (show ¬ 4 ≤ n by omega)]
    interval_cases n <;> simp
  · rw [if_pos (show 4 ≤ n from h), coeff_mk, Nat.sub_add_cancel (show 4 ≤ n from h),
      if_neg (show ¬ n = 0 by omega), if_neg (show ¬ n = 1 by omega),
      if_neg (show ¬ n = 2 by omega), if_neg (show ¬ n = 3 by omega)]
    simp

/-- **The factorization.** `R = V (X⁴ + L + H)` with `V` a unit, `‖Lⱼ‖ ≤ ε`, `‖Hₙ‖ ≤ ε²`,
and `L` the truncation of `(r₀ + r₁X + r₂X² + r₃X³) κ`, `κ` inverse to `r₄ + r₅X + …`. -/
theorem factor4 (R : PowerSeries ℤ_[7]) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hlow : ∀ n, n < 4 → ‖coeff n R‖ ≤ ε) (h4 : ‖coeff 4 R‖ = 1) :
    ∃ (V H : PowerSeries ℤ_[7]) (L : Fin 4 → ℤ_[7]) (κ : ℕ → ℤ_[7]),
      R = V * (X ^ 4 + Lpoly L + H) ∧ IsUnit V ∧ (∀ n, ‖coeff n H‖ ≤ ε ^ 2) ∧
      ‖L 0‖ ≤ ε ∧ ‖L 1‖ ≤ ε ∧ ‖L 2‖ ≤ ε ∧ ‖L 3‖ ≤ ε ∧
      L 0 = coeff 0 R * κ 0 ∧ L 1 = coeff 0 R * κ 1 + coeff 1 R * κ 0 ∧
      L 2 = coeff 0 R * κ 2 + coeff 1 R * κ 1 + coeff 2 R * κ 0 ∧
      L 3 = coeff 0 R * κ 3 + coeff 1 R * κ 2 + coeff 2 R * κ 1 + coeff 3 R * κ 0 ∧
      coeff 4 R * κ 0 = 1 ∧ coeff 4 R * κ 1 + coeff 5 R * κ 0 = 0 ∧
      coeff 4 R * κ 2 + coeff 5 R * κ 1 + coeff 6 R * κ 0 = 0 ∧
      coeff 4 R * κ 3 + coeff 5 R * κ 2 + coeff 6 R * κ 1 + coeff 7 R * κ 0 = 0 := by
  -- `R = T₄ + X⁴ U`
  set U : PowerSeries ℤ_[7] := PowerSeries.mk fun n => coeff (n + 4) R with hUdef
  set T4 : PowerSeries ℤ_[7] := Lpoly ![coeff 0 R, coeff 1 R, coeff 2 R, coeff 3 R] with hT4
  have hR : R = T4 + X ^ 4 * U := split4 R
  have cT : coeff 0 T4 = coeff 0 R ∧ coeff 1 T4 = coeff 1 R ∧ coeff 2 T4 = coeff 2 R ∧
      coeff 3 T4 = coeff 3 R := by
    obtain ⟨a, b, c, d⟩ := coeff_Lpoly_lt ![coeff 0 R, coeff 1 R, coeff 2 R, coeff 3 R]
    exact ⟨a, b, c, d⟩
  have bT : ∀ n, ‖coeff n T4‖ ≤ ε := by
    intro n
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n
      · rw [cT.1]; exact hlow 0 (by norm_num)
      · rw [cT.2.1]; exact hlow 1 (by norm_num)
      · rw [cT.2.2.1]; exact hlow 2 (by norm_num)
      · rw [cT.2.2.2]; exact hlow 3 (by norm_num)
    · rw [hT4, coeff_Lpoly_ge _ h, norm_zero]
      exact hε0
  -- `U` is invertible
  have hU0 : IsUnit (coeff 0 U) := by
    rw [hUdef, coeff_mk]
    exact PadicInt.isUnit_iff.mpr h4
  set Ui : PowerSeries ℤ_[7] := invOfUnit U hU0.unit with hUi
  have hUUi : U * Ui = 1 := by
    rw [hUi]
    exact mul_invOfUnit U hU0.unit (by rw [← coeff_zero_eq_constantCoeff_apply, IsUnit.unit_spec])
  -- `G = T₄ Ui = L + X⁴ M`
  set G : PowerSeries ℤ_[7] := T4 * Ui with hGdef
  set L : Fin 4 → ℤ_[7] := ![coeff 0 G, coeff 1 G, coeff 2 G, coeff 3 G] with hL
  set M : PowerSeries ℤ_[7] := PowerSeries.mk fun n => coeff (n + 4) G with hMdef
  have hG : G = Lpoly L + X ^ 4 * M := split4 G
  -- coefficient bounds
  have bG : ∀ n, ‖coeff n G‖ ≤ ε := by
    intro n
    have := coeff_mul_le hε0 zero_le_one bT (fun n => PadicInt.norm_le_one (coeff n Ui)) n
    rwa [mul_one] at this
  have bM : ∀ n, ‖coeff n M‖ ≤ ε := fun n => by rw [hMdef, coeff_mk]; exact bG _
  -- `1 + M` is invertible
  have hM0 : IsUnit (coeff 0 (1 + M)) := by
    rw [map_add, coeff_one, if_pos rfl]
    apply PadicInt.isUnit_iff.mpr
    have hm : ‖coeff 0 M‖ < 1 := (bM 0).trans_lt hε1
    rw [← norm_ιC, map_add, map_one, norm_add_dom (by rw [norm_ιC, norm_one]; exact hm), norm_one]
  set W : PowerSeries ℤ_[7] := invOfUnit (1 + M) hM0.unit with hWdef
  have hMW : (1 + M) * W = 1 := by
    rw [hWdef]
    exact mul_invOfUnit (1 + M) hM0.unit
      (by rw [← coeff_zero_eq_constantCoeff_apply, IsUnit.unit_spec])
  set H : PowerSeries ℤ_[7] := Lpoly L * (W - 1) with hHdef
  have cL := coeff_Lpoly_lt L
  have bLp : ∀ n, ‖coeff n (Lpoly L)‖ ≤ ε := by
    intro n
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n
      · rw [cL.1]; exact bG 0
      · rw [cL.2.1]; exact bG 1
      · rw [cL.2.2.1]; exact bG 2
      · rw [cL.2.2.2]; exact bG 3
    · rw [coeff_Lpoly_ge _ h, norm_zero]
      exact hε0
  have bW1 : ∀ n, ‖coeff n (W - 1)‖ ≤ ε := by
    have e : W - 1 = -(M * W) := by linear_combination hMW
    intro n
    rw [e, map_neg, norm_neg]
    have := coeff_mul_le hε0 zero_le_one bM (fun n => PadicInt.norm_le_one (coeff n W)) n
    rwa [mul_one] at this
  have bH : ∀ n, ‖coeff n H‖ ≤ ε ^ 2 := by
    intro n
    have := coeff_mul_le hε0 hε0 bLp bW1 n
    rwa [← sq] at this
  -- the coefficient relations
  have cG : ∀ n, coeff n G = ∑ p ∈ Finset.antidiagonal n, coeff p.1 T4 * coeff p.2 Ui :=
    fun n => by rw [hGdef, coeff_mul]
  have cUm : ∀ n, coeff n (U * Ui) =
      ∑ p ∈ Finset.antidiagonal n, coeff p.1 U * coeff p.2 Ui := fun n => coeff_mul _ _ _
  have cU1 : ∀ n, coeff n (U * Ui) = if n = 0 then 1 else 0 := fun n => by
    rw [hUUi, coeff_one]
  have cUc : ∀ n, coeff n U = coeff (n + 4) R := fun n => by rw [hUdef, coeff_mk]
  have L0 : L 0 = coeff 0 G := rfl
  have L1 : L 1 = coeff 1 G := rfl
  have L2 : L 2 = coeff 2 G := rfl
  have L3 : L 3 = coeff 3 G := rfl
  obtain ⟨t0, t1, t2, t3⟩ := cT
  refine ⟨U * (1 + M), H, L, fun j => coeff j Ui, ?_, ?_, bH, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hHdef]
    have hG' : T4 * Ui = Lpoly L + X ^ 4 * M := hG
    linear_combination hR + (-(U * Lpoly L)) * hMW + U * hG' + (-T4) * hUUi
  · exact (isUnit_of_mul_eq_one U Ui hUUi).mul (isUnit_of_mul_eq_one (1 + M) W hMW)
  · rw [L0]; exact bG 0
  · rw [L1]; exact bG 1
  · rw [L2]; exact bG 2
  · rw [L3]; exact bG 3
  · have h := cG 0
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, t0, t1, t2, t3] at h
    rw [L0]
    linear_combination h
  · have h := cG 1
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, t0, t1, t2, t3] at h
    rw [L1]
    linear_combination h
  · have h := cG 2
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, t0, t1, t2, t3] at h
    rw [L2]
    linear_combination h
  · have h := cG 3
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, t0, t1, t2, t3] at h
    rw [L3]
    linear_combination h
  · have h := cU1 0
    rw [cUm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, if_pos rfl] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cUc] at h
    linear_combination h
  · have h := cU1 1
    rw [cUm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      if_neg (show ¬ (1 : ℕ) = 0 by norm_num)] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cUc] at h
    linear_combination h
  · have h := cU1 2
    rw [cUm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      if_neg (show ¬ (2 : ℕ) = 0 by norm_num)] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cUc] at h
    linear_combination h
  · have h := cU1 3
    rw [cUm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      if_neg (show ¬ (3 : ℕ) = 0 by norm_num)] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cUc] at h
    linear_combination h

/-! ## Values at a zero -/

/-- A zero of `V G` with `V` a unit is a zero of `G`. -/
theorem evU_eq_zero_of_unit {V G : PowerSeries ℤ_[7]} (hV : IsUnit V) {z : O7}
    (hz : ‖(z : C7)‖ < 1) (h : evU hz (V * G) = 0) : evU hz G = 0 := by
  obtain ⟨v, rfl⟩ := hV
  have e : G = ↑v⁻¹ * (↑v * G) := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [e, map_mul, h, mul_zero]

/-- The value of a unit series on the open disc has norm `1`. -/
theorem norm_evU_unit {V : PowerSeries ℤ_[7]} (hV : IsUnit V) {z : O7} (hz : ‖(z : C7)‖ < 1) :
    ‖((evU hz V : O7) : C7)‖ = 1 := by
  obtain ⟨v, rfl⟩ := hV
  have h1 : evU hz (↑v : PowerSeries ℤ_[7]) * evU hz (↑v⁻¹ : PowerSeries ℤ_[7]) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have h2 := congrArg (fun t : O7 => ‖(t : C7)‖) h1
  simp only [MulMemClass.coe_mul, norm_mul, OneMemClass.coe_one, norm_one] at h2
  have a1 : ‖((evU hz (↑v : PowerSeries ℤ_[7]) : O7) : C7)‖ ≤ 1 := mem_O7.mp (evU hz _).2
  have a2 : ‖((evU hz (↑v⁻¹ : PowerSeries ℤ_[7]) : O7) : C7)‖ ≤ 1 := mem_O7.mp (evU hz _).2
  nlinarith [norm_nonneg ((evU hz (↑v : PowerSeries ℤ_[7]) : O7) : C7),
    norm_nonneg ((evU hz (↑v⁻¹ : PowerSeries ℤ_[7]) : O7) : C7)]

/-- The value of an integral series with small coefficients is small. -/
theorem norm_evU_le {g : PowerSeries ℤ_[7]} {B : ℝ} (hB : 0 ≤ B) (hg : ∀ n, ‖coeff n g‖ ≤ B)
    {z : O7} (hz : ‖(z : C7)‖ < 1) : ‖((evU hz g : O7) : C7)‖ ≤ B := by
  rw [coe_evU, StrassmannC.ev]
  refine StrassmannC.norm_tsum_le hB fun n => ?_
  rw [norm_mul, norm_ιC, norm_pow]
  calc ‖coeff n g‖ * ‖(z : C7)‖ ^ n ≤ B * 1 :=
        mul_le_mul (hg n) (pow_le_one₀ (norm_nonneg _) hz.le) (by positivity) hB
    _ = B := mul_one B

/-- The value of `X⁴ + L + H` at `z`. -/
theorem coe_evU_G (L : Fin 4 → ℤ_[7]) (H : PowerSeries ℤ_[7]) {z : O7} (hz : ‖(z : C7)‖ < 1) :
    ((evU hz (X ^ 4 + Lpoly L + H) : O7) : C7) =
      (z : C7) ^ 4 + ev4 (fun j => ιC (L j)) (z : C7) +
        StrassmannC.ev (fun n => ιC (coeff n H)) (z : C7) := by
  rw [map_add, map_add, AddMemClass.coe_add, AddMemClass.coe_add, coe_evU hz H]
  simp only [Lpoly, map_add, map_mul, map_pow, evU_X, evU_C, AddMemClass.coe_add,
    MulMemClass.coe_mul, SubmonoidClass.coe_pow, coe_ιZ, ev4, pow_zero, pow_one, mul_one] <;> ring

/-- `(X⁴)' = 4X³`. -/
theorem deriv_X4 : d⁄dX ℤ_[7] ((X : PowerSeries ℤ_[7]) ^ 4) = C 4 * X ^ 3 := by
  ext n
  rw [coeff_derivative, coeff_X_pow, coeff_C_mul_X_pow]
  by_cases h : n = 3
  · subst h
    norm_num
  · rw [if_neg (by omega), if_neg h, zero_mul]

/-- `L' = L₁ + 2L₂X + 3L₃X²`. -/
theorem deriv_Lpoly (L : Fin 4 → ℤ_[7]) :
    d⁄dX ℤ_[7] (Lpoly L) = C (L 1) * X ^ 0 + C (2 * L 2) * X ^ 1 + C (3 * L 3) * X ^ 2 := by
  ext n
  rw [coeff_derivative, coeff_Lpoly, map_add, map_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
    coeff_C_mul_X_pow]
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> simp <;> ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp

/-- **The derivative at a zero.** If `R = V (X⁴ + L + H)` and `(X⁴ + L + H)(z) = 0`, then
`(XR)'(z) = z V(z) (4z³ + L₁ + 2L₂z + 3L₃z² + H'(z))`. -/
theorem evU_deriv_at_zero {R V H : PowerSeries ℤ_[7]} {L : Fin 4 → ℤ_[7]}
    (hRVG : R = V * (X ^ 4 + Lpoly L + H)) {z : O7} (hz : ‖(z : C7)‖ < 1)
    (hG0 : evU hz (X ^ 4 + Lpoly L + H) = 0) :
    ((evU hz (d⁄dX ℤ_[7] (X * R)) : O7) : C7) = (z : C7) * ((evU hz V : O7) : C7) *
      (4 * (z : C7) ^ 3 + ιC (L 1) + 2 * ιC (L 2) * (z : C7) + 3 * ιC (L 3) * (z : C7) ^ 2 +
        ((evU hz (d⁄dX ℤ_[7] H) : O7) : C7)) := by
  have hR0 : evU hz R = 0 := by rw [hRVG, map_mul, hG0, mul_zero]
  have hd : d⁄dX ℤ_[7] (X * R) = R + X * (V * (C 4 * X ^ 3 +
      (C (L 1) * X ^ 0 + C (2 * L 2) * X ^ 1 + C (3 * L 3) * X ^ 2) + d⁄dX ℤ_[7] H) +
        (X ^ 4 + Lpoly L + H) * d⁄dX ℤ_[7] V) := by
    rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one, hRVG,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_add, deriv_X4, deriv_Lpoly]
    ring
  have e1 : ((evU hz (d⁄dX ℤ_[7] (X * R)) : O7) : C7) =
      ((evU hz R : O7) : C7) + (z : C7) * (((evU hz V : O7) : C7) *
        (ιC 4 * (z : C7) ^ 3 + (ιC (L 1) + ιC (2 * L 2) * (z : C7) + ιC (3 * L 3) * (z : C7) ^ 2) +
          ((evU hz (d⁄dX ℤ_[7] H) : O7) : C7)) +
        ((evU hz (X ^ 4 + Lpoly L + H) : O7) : C7) * ((evU hz (d⁄dX ℤ_[7] V) : O7) : C7)) := by
    rw [hd]
    simp only [map_add, map_mul, map_pow, evU_X, evU_C, AddMemClass.coe_add, MulMemClass.coe_mul,
      SubmonoidClass.coe_pow, coe_ιZ, pow_zero, pow_one, mul_one] <;> ring
  rw [e1, hR0, hG0, ZeroMemClass.coe_zero]
  simp only [map_mul, map_ofNat]
  ring

end NahmDR.R2
