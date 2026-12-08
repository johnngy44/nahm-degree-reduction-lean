import NahmDR.R2Int

/-!
# Two series with four common zeros (Proposition 14.15)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.9,
Proposition 14.15: "Selecting all four roots of `W₄` would force `W₄ = W(E₂)`. If `cᵢ` and `jᵢ`
are the coefficients of `Φ` and `E₂` along the first Nahm curve, the constant terms of these two
quartics give the necessary equality `c := (c₁/7)/c₅ = (j₀/7)/j₄ =: j` in `𝔽₇`."

**Statement (`cmp_four`).** Let `u₀, …, u₃` be distinct points of the open unit disc of `ℂ₇` that
are common zeros of two series `f = ∑ fₙ sⁿ` and `g = ∑ gₙ sⁿ` with integral coefficients. If
`‖gₙ‖ ≤ 1/7` for `n < 4`, `g₄` is a unit and `‖f₄‖ ≤ 1/7`, then `‖f₁g₄ − f₅g₀‖ ≤ 1/49`.

**Proof.** Reduce modulo `P = ∏ (X − uᵢ) = X⁴ + c₃X³ + c₂X² + c₁X + c₀` (`R2.rv`, `R2.qv`). A
series `h` with integral coefficients and the four zeros has `∑ₙ hₙ (Xⁿ mod P) = 0`: this is a
cubic with four zeros (`rem_hasSum`, from `R2.cubic_zero` as in `R2.interp`). Its coefficient of
`Xʲ` reads `hⱼ − h₄cⱼ + ∑_{n ≥ 5} hₙ (Xⁿ mod P)ⱼ = 0`. For `n ≥ 5` the reductions are products of
two `c`'s, up to `c`'s of smaller index (`rv_tail`). For `g` this gives, with `M = max ‖cⱼ‖ < 1`,
`M ≤ max(1/7, M²)`, hence `M ≤ 1/7` (`norm_qv_le`), and then `‖g₀ − g₄c₀‖ ≤ 1/49`. The linear
coefficient for `f` gives `‖f₁ − f₅c₀‖ ≤ 1/49`. Eliminating `c₀` proves the claim. No Weierstrass
preparation and no Galois argument is used.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.R2 Filter Topology

namespace NahmDR.Cmp14

/-! ## The reductions of `Xⁿ` for `n ≤ 5` -/

section Small

variable (c : Fin 4 → C7)

theorem rv_0 : rv c 0 0 = 1 ∧ rv c 0 1 = 0 ∧ rv c 0 2 = 0 ∧ rv c 0 3 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem rv_1 : rv c 1 0 = 0 ∧ rv c 1 1 = 1 ∧ rv c 1 2 = 0 ∧ rv c 1 3 = 0 := by
  obtain ⟨a0, a1, a2, a3⟩ := rv_0 c
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc rv c 1 0 = -(rv c 0 3 * c 0) := rv_succ0 c 0
      _ = 0 := by rw [a3]; ring
  · calc rv c 1 1 = rv c 0 0 - rv c 0 3 * c 1 := rv_succ1 c 0
      _ = 1 := by rw [a0, a3]; ring
  · calc rv c 1 2 = rv c 0 1 - rv c 0 3 * c 2 := rv_succ2 c 0
      _ = 0 := by rw [a1, a3]; ring
  · calc rv c 1 3 = rv c 0 2 - rv c 0 3 * c 3 := rv_succ3 c 0
      _ = 0 := by rw [a2, a3]; ring

theorem rv_2 : rv c 2 0 = 0 ∧ rv c 2 1 = 0 ∧ rv c 2 2 = 1 ∧ rv c 2 3 = 0 := by
  obtain ⟨a0, a1, a2, a3⟩ := rv_1 c
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc rv c 2 0 = -(rv c 1 3 * c 0) := rv_succ0 c 1
      _ = 0 := by rw [a3]; ring
  · calc rv c 2 1 = rv c 1 0 - rv c 1 3 * c 1 := rv_succ1 c 1
      _ = 0 := by rw [a0, a3]; ring
  · calc rv c 2 2 = rv c 1 1 - rv c 1 3 * c 2 := rv_succ2 c 1
      _ = 1 := by rw [a1, a3]; ring
  · calc rv c 2 3 = rv c 1 2 - rv c 1 3 * c 3 := rv_succ3 c 1
      _ = 0 := by rw [a2, a3]; ring

theorem rv_3 : rv c 3 0 = 0 ∧ rv c 3 1 = 0 ∧ rv c 3 2 = 0 ∧ rv c 3 3 = 1 := by
  obtain ⟨a0, a1, a2, a3⟩ := rv_2 c
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc rv c 3 0 = -(rv c 2 3 * c 0) := rv_succ0 c 2
      _ = 0 := by rw [a3]; ring
  · calc rv c 3 1 = rv c 2 0 - rv c 2 3 * c 1 := rv_succ1 c 2
      _ = 0 := by rw [a0, a3]; ring
  · calc rv c 3 2 = rv c 2 1 - rv c 2 3 * c 2 := rv_succ2 c 2
      _ = 0 := by rw [a1, a3]; ring
  · calc rv c 3 3 = rv c 2 2 - rv c 2 3 * c 3 := rv_succ3 c 2
      _ = 1 := by rw [a2, a3]; ring

theorem rv_4 : rv c 4 0 = -c 0 ∧ rv c 4 1 = -c 1 ∧ rv c 4 2 = -c 2 ∧ rv c 4 3 = -c 3 := by
  obtain ⟨a0, a1, a2, a3⟩ := rv_3 c
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc rv c 4 0 = -(rv c 3 3 * c 0) := rv_succ0 c 3
      _ = -c 0 := by rw [a3]; ring
  · calc rv c 4 1 = rv c 3 0 - rv c 3 3 * c 1 := rv_succ1 c 3
      _ = -c 1 := by rw [a0, a3]; ring
  · calc rv c 4 2 = rv c 3 1 - rv c 3 3 * c 2 := rv_succ2 c 3
      _ = -c 2 := by rw [a1, a3]; ring
  · calc rv c 4 3 = rv c 3 2 - rv c 3 3 * c 3 := rv_succ3 c 3
      _ = -c 3 := by rw [a2, a3]; ring

theorem rv_5 : rv c 5 0 = c 3 * c 0 ∧ rv c 5 1 = -c 0 + c 3 * c 1 ∧
    rv c 5 2 = -c 1 + c 3 * c 2 ∧ rv c 5 3 = -c 2 + c 3 * c 3 := by
  obtain ⟨a0, a1, a2, a3⟩ := rv_4 c
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc rv c 5 0 = -(rv c 4 3 * c 0) := rv_succ0 c 4
      _ = c 3 * c 0 := by rw [a3]; ring
  · calc rv c 5 1 = rv c 4 0 - rv c 4 3 * c 1 := rv_succ1 c 4
      _ = -c 0 + c 3 * c 1 := by rw [a0, a3]; ring
  · calc rv c 5 2 = rv c 4 1 - rv c 4 3 * c 2 := rv_succ2 c 4
      _ = -c 1 + c 3 * c 2 := by rw [a1, a3]; ring
  · calc rv c 5 3 = rv c 4 2 - rv c 4 3 * c 3 := rv_succ3 c 4
      _ = -c 2 + c 3 * c 3 := by rw [a2, a3]; ring

end Small

/-! ## Bounds for the reductions of `Xⁿ`, `n ≥ 4` -/

section Tail

variable (c : Fin 4 → C7)

theorem nmul_le {x y : C7} {A B : ℝ} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) (hA : 0 ≤ A) :
    ‖x * y‖ ≤ A * B := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) hA

/-- For `n ≥ 4` every coefficient of `Xⁿ mod P` is at most `M` when every `cⱼ` is. -/
theorem rv_le {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (h0 : ‖c 0‖ ≤ M) (h1 : ‖c 1‖ ≤ M)
    (h2 : ‖c 2‖ ≤ M) (h3 : ‖c 3‖ ≤ M) : ∀ k : ℕ, ‖rv c (k + 4) 0‖ ≤ M ∧
      ‖rv c (k + 4) 1‖ ≤ M ∧ ‖rv c (k + 4) 2‖ ≤ M ∧ ‖rv c (k + 4) 3‖ ≤ M := by
  intro k
  induction k with
  | zero =>
    obtain ⟨a0, a1, a2, a3⟩ := rv_4 c
    show ‖rv c 4 0‖ ≤ M ∧ ‖rv c 4 1‖ ≤ M ∧ ‖rv c 4 2‖ ≤ M ∧ ‖rv c 4 3‖ ≤ M
    rw [a0, a1, a2, a3, norm_neg, norm_neg, norm_neg, norm_neg]
    exact ⟨h0, h1, h2, h3⟩
  | succ k ih =>
    obtain ⟨i0, i1, i2, i3⟩ := ih
    have k3 : ∀ {x : C7}, ‖x‖ ≤ M → ‖rv c (k + 4) 3 * x‖ ≤ M := fun hx =>
      (nmul_le i3 hx hM0).trans (mul_le_of_le_one_right hM0 hM1)
    rw [show k + 1 + 4 = k + 4 + 1 by omega]
    rw [rv_succ0 c (k + 4), rv_succ1 c (k + 4), rv_succ2 c (k + 4), rv_succ3 c (k + 4), norm_neg]
    exact ⟨k3 h0, nle_sub2 i0 (k3 h1), nle_sub2 i1 (k3 h2), nle_sub2 i2 (k3 h3)⟩

/-- **The tail.** For `n ≥ 5`, `Xⁿ mod P` is a product of two `c`'s up to `c`'s of smaller
index. -/
theorem rv_tail {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (h0 : ‖c 0‖ ≤ M) (h1 : ‖c 1‖ ≤ M)
    (h2 : ‖c 2‖ ≤ M) (h3 : ‖c 3‖ ≤ M) : ∀ k : ℕ,
      ‖rv c (k + 5) 0‖ ≤ M * M ∧ ‖rv c (k + 5) 1‖ ≤ max (M * M) ‖c 0‖ ∧
      ‖rv c (k + 5) 2‖ ≤ max (max (M * M) ‖c 0‖) ‖c 1‖ ∧
      ‖rv c (k + 5) 3‖ ≤ max (max (max (M * M) ‖c 0‖) ‖c 1‖) ‖c 2‖ := by
  have hle := rv_le c hM0 hM1 h0 h1 h2 h3
  have p : ∀ {x y : C7}, ‖x‖ ≤ M → ‖y‖ ≤ M → ‖x * y‖ ≤ M * M := fun hx hy =>
    nmul_le hx hy hM0
  intro k
  induction k with
  | zero =>
    obtain ⟨a0, a1, a2, a3⟩ := rv_5 c
    show ‖rv c 5 0‖ ≤ M * M ∧ ‖rv c 5 1‖ ≤ max (M * M) ‖c 0‖ ∧
      ‖rv c 5 2‖ ≤ max (max (M * M) ‖c 0‖) ‖c 1‖ ∧
      ‖rv c 5 3‖ ≤ max (max (max (M * M) ‖c 0‖) ‖c 1‖) ‖c 2‖
    rw [a0, a1, a2, a3]
    refine ⟨p h3 h0, ?_, ?_, ?_⟩
    · refine nle_add2 ?_ ((p h3 h1).trans (le_max_left _ _))
      rw [norm_neg]
      exact le_max_right _ _
    · refine nle_add2 ?_ ((p h3 h2).trans ((le_max_left _ _).trans (le_max_left _ _)))
      rw [norm_neg]
      exact le_max_right _ _
    · refine nle_add2 ?_
        ((p h3 h3).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
      rw [norm_neg]
      exact le_max_right _ _
  | succ k ih =>
    obtain ⟨i0, i1, i2, i3⟩ := ih
    obtain ⟨-, -, -, m3⟩ := hle (k + 1)
    have m3' : ‖rv c (k + 5) 3‖ ≤ M := by
      rw [show k + 5 = k + 1 + 4 by omega]
      exact m3
    rw [show k + 1 + 5 = k + 5 + 1 by omega]
    rw [rv_succ0 c (k + 5), rv_succ1 c (k + 5), rv_succ2 c (k + 5), rv_succ3 c (k + 5), norm_neg]
    refine ⟨p m3' h0, ?_, ?_, ?_⟩
    · exact nle_sub2 (i0.trans (le_max_left _ _)) ((p m3' h1).trans (le_max_left _ _))
    · exact nle_sub2 (i1.trans (le_max_left _ _))
        ((p m3' h2).trans ((le_max_left _ _).trans (le_max_left _ _)))
    · exact nle_sub2 (i2.trans (le_max_left _ _))
        ((p m3' h3).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))

/-- For `n ≥ 6` the linear coefficient of `Xⁿ mod P` is a product of two `c`'s. -/
theorem rv_tail1 {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (h0 : ‖c 0‖ ≤ M) (h1 : ‖c 1‖ ≤ M)
    (h2 : ‖c 2‖ ≤ M) (h3 : ‖c 3‖ ≤ M) (k : ℕ) : ‖rv c (k + 6) 1‖ ≤ M * M := by
  obtain ⟨i0, -, -, -⟩ := rv_tail c hM0 hM1 h0 h1 h2 h3 k
  obtain ⟨-, -, -, m3⟩ := rv_le c hM0 hM1 h0 h1 h2 h3 (k + 1)
  have m3' : ‖rv c (k + 5) 3‖ ≤ M := by
    rw [show k + 5 = k + 1 + 4 by omega]
    exact m3
  rw [show k + 6 = k + 5 + 1 by omega, rv_succ1 c (k + 5)]
  exact nle_sub2 i0 (nmul_le m3' h1 hM0)

end Tail

/-! ## A series with the four zeros -/

/-- A sum with every term at most `C` is at most `C`. -/
theorem norm_hasSum_le {F : ℕ → C7} {s : C7} (hs : HasSum F s) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, ‖F n‖ ≤ C) : ‖s‖ ≤ C := by
  rw [← hs.tsum_eq]
  exact StrassmannC.norm_tsum_le hC h

/-- **The reduction of a series with the four zeros vanishes.** -/
theorem rem_hasSum {u : Fin 4 → C7} (hinj : Function.Injective u) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hu : ∀ i, ‖u i‖ ≤ ρ) {h : ℕ → C7} (hh : ∀ n, ‖h n‖ ≤ 1)
    (hz : ∀ i, StrassmannC.ev h (u i) = 0) :
    HasSum (fun n => h n * rv (qv u) n 0) 0 ∧ HasSum (fun n => h n * rv (qv u) n 1) 0 ∧
      HasSum (fun n => h n * rv (qv u) n 2) 0 ∧ HasSum (fun n => h n * rv (qv u) n 3) 0 := by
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
  have A0 := interp_aux zero_le_one hρ0 hρ1 hh (fun n => (one n).1) (fun n => by
    calc ‖rv (qv u) n 0‖ * ρ ^ 3 ≤ ‖rv (qv u) n 0‖ * 1 :=
          mul_le_mul_of_nonneg_left (hρk 3) (norm_nonneg _)
      _ ≤ ρ ^ n := by rw [mul_one]; exact (dec n).1)
  have A1 := interp_aux zero_le_one hρ0 hρ1 hh (fun n => (one n).2.1) (fun n => by
    calc ‖rv (qv u) n 1‖ * ρ ^ 3 = ‖rv (qv u) n 1‖ * ρ * ρ ^ 2 := by ring
      _ ≤ ρ ^ n * 1 := mul_le_mul (dec n).2.1 (hρk 2) (by positivity) (by positivity)
      _ = ρ ^ n := mul_one _)
  have A2 := interp_aux zero_le_one hρ0 hρ1 hh (fun n => (one n).2.2.1) (fun n => by
    calc ‖rv (qv u) n 2‖ * ρ ^ 3 = ‖rv (qv u) n 2‖ * ρ ^ 2 * ρ := by ring
      _ ≤ ρ ^ n * 1 := mul_le_mul (dec n).2.2.1 hρ1' hρ0.le (by positivity)
      _ = ρ ^ n := mul_one _)
  have A3 := interp_aux zero_le_one hρ0 hρ1 hh (fun n => (one n).2.2.2) (fun n => (dec n).2.2.2)
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 4 → C7, Q = fun j => ∑' n, h n * rv (qv u) n j := ⟨_, rfl⟩
  have Q0 : Q 0 = ∑' n, h n * rv (qv u) n 0 := by rw [hQ]
  have Q1 : Q 1 = ∑' n, h n * rv (qv u) n 1 := by rw [hQ]
  have Q2 : Q 2 = ∑' n, h n * rv (qv u) n 2 := by rw [hQ]
  have Q3 : Q 3 = ∑' n, h n * rv (qv u) n 3 := by rw [hQ]
  -- `Q` interpolates `h`
  have key : ∀ i, ev4 Q (u i) = StrassmannC.ev h (u i) := by
    intro i
    have h0 : HasSum (fun n => h n * rv (qv u) n 0) (Q 0) := by rw [Q0]; exact A0.1.hasSum
    have h1 : HasSum (fun n => h n * rv (qv u) n 1 * u i) (Q 1 * u i) := by
      rw [Q1]; exact A1.1.hasSum.mul_right (u i)
    have h2 : HasSum (fun n => h n * rv (qv u) n 2 * u i ^ 2) (Q 2 * u i ^ 2) := by
      rw [Q2]; exact A2.1.hasSum.mul_right (u i ^ 2)
    have h3 : HasSum (fun n => h n * rv (qv u) n 3 * u i ^ 3) (Q 3 * u i ^ 3) := by
      rw [Q3]; exact A3.1.hasSum.mul_right (u i ^ 3)
    have hall : HasSum (fun n => h n * rv (qv u) n 0 + h n * rv (qv u) n 1 * u i +
        h n * rv (qv u) n 2 * u i ^ 2 + h n * rv (qv u) n 3 * u i ^ 3) (ev4 Q (u i)) :=
      ((h0.add h1).add h2).add h3
    have e : (fun n => h n * rv (qv u) n 0 + h n * rv (qv u) n 1 * u i +
        h n * rv (qv u) n 2 * u i ^ 2 + h n * rv (qv u) n 3 * u i ^ 3) =
        fun n => h n * u i ^ n := by
      funext n
      have := ev4_rv (qv u) (root i) n
      rw [ev4] at this
      linear_combination h n * this
    rw [e] at hall
    rw [StrassmannC.ev]
    exact hall.tsum_eq.symm
  obtain ⟨z0, z1, z2, z3⟩ := cubic_zero hinj (Δ := Q) fun i => by rw [key i, hz i]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs := A0.1.hasSum
    rwa [← Q0, z0] at hs
  · have hs := A1.1.hasSum
    rwa [← Q1, z1] at hs
  · have hs := A2.1.hasSum
    rwa [← Q2, z2] at hs
  · have hs := A3.1.hasSum
    rwa [← Q3, z3] at hs

/-- The coefficient of `Xʲ`: `hⱼ − h₄cⱼ + ∑_{n ≥ 5} hₙ (Xⁿ mod P)ⱼ = 0`. -/
theorem split5 (c : Fin 4 → C7) {h : ℕ → C7} {j : Fin 4} (hj : HasSum (fun n => h n * rv c n j) 0)
    {a : C7} (ha : h 0 * rv c 0 j + h 1 * rv c 1 j + h 2 * rv c 2 j + h 3 * rv c 3 j +
      h 4 * rv c 4 j = a) :
    HasSum (fun k => h (k + 5) * rv c (k + 5) j) (-a) := by
  have e := (hasSum_nat_add_iff' 5).mpr hj
  have hs : ∑ i ∈ Finset.range 5, h i * rv c i j = a := by
    rw [← ha]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hs, zero_sub] at e
  exact e

/-- The coefficient of `X`, with the term `n = 5` split off. -/
theorem split6 (c : Fin 4 → C7) {h : ℕ → C7} (hj : HasSum (fun n => h n * rv c n 1) 0)
    {a : C7} (ha : h 0 * rv c 0 1 + h 1 * rv c 1 1 + h 2 * rv c 2 1 + h 3 * rv c 3 1 +
      h 4 * rv c 4 1 + h 5 * rv c 5 1 = a) :
    HasSum (fun k => h (k + 6) * rv c (k + 6) 1) (-a) := by
  have e := (hasSum_nat_add_iff' 6).mpr hj
  have hs : ∑ i ∈ Finset.range 6, h i * rv c i 1 = a := by
    rw [← ha]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hs, zero_sub] at e
  exact e

/-! ## The comparison -/

/-- **Two series with four common zeros.** -/
theorem cmp_four {u : Fin 4 → C7} (hinj : Function.Injective u) (hu : ∀ i, ‖u i‖ < 1)
    {f g : ℕ → C7} (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hg0 : ‖g 0‖ ≤ 7⁻¹) (hg1 : ‖g 1‖ ≤ 7⁻¹) (hg2 : ‖g 2‖ ≤ 7⁻¹) (hg3 : ‖g 3‖ ≤ 7⁻¹)
    (hg4 : ‖g 4‖ = 1) (hf4 : ‖f 4‖ ≤ 7⁻¹)
    (hfz : ∀ i, StrassmannC.ev f (u i) = 0) (hgz : ∀ i, StrassmannC.ev g (u i) = 0) :
    ‖f 1 * g 4 - f 5 * g 0‖ ≤ 7⁻¹ * 7⁻¹ := by
  -- a radius for the four points
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = max (2⁻¹ : ℝ) (max (max ‖u 0‖ ‖u 1‖) (max ‖u 2‖ ‖u 3‖)) :=
    ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρ1 : ρ < 1 := by
    rw [hρ]
    exact max_lt (by norm_num) (max_lt (max_lt (hu 0) (hu 1)) (max_lt (hu 2) (hu 3)))
  have hu' : ∀ i, ‖u i‖ ≤ ρ := by
    intro i
    rw [hρ]
    refine le_trans ?_ (le_max_right _ _)
    fin_cases i
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  -- the coefficients of `P`
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → C7, c = qv u := ⟨_, rfl⟩
  obtain ⟨n0, n1, n2, n3⟩ := norm_qc u hρ0.le hu'
  have hρ1' : ρ ≤ 1 := hρ1.le
  have hρk : ∀ k : ℕ, 1 ≤ k → ρ ^ k ≤ ρ := fun k hk => pow_le_of_le_one hρ0.le hρ1' (by omega)
  have c0 : ‖c 0‖ ≤ ρ := by rw [hc]; exact n0.trans (hρk 4 (by norm_num))
  have c1 : ‖c 1‖ ≤ ρ := by rw [hc]; exact n1.trans (hρk 3 (by norm_num))
  have c2 : ‖c 2‖ ≤ ρ := by rw [hc]; exact n2.trans (hρk 2 (by norm_num))
  have c3 : ‖c 3‖ ≤ ρ := by rw [hc]; exact n3
  -- the reductions vanish
  obtain ⟨g0', g1', g2', g3'⟩ := rem_hasSum hinj hρ0 hρ1 hu' hg hgz
  obtain ⟨-, f1', -, -⟩ := rem_hasSum hinj hρ0 hρ1 hu' hf hfz
  rw [← hc] at g0' g1' g2' g3' f1'
  obtain ⟨a00, a01, a02, a03⟩ := rv_0 c
  obtain ⟨a10, a11, a12, a13⟩ := rv_1 c
  obtain ⟨a20, a21, a22, a23⟩ := rv_2 c
  obtain ⟨a30, a31, a32, a33⟩ := rv_3 c
  obtain ⟨a40, a41, a42, a43⟩ := rv_4 c
  obtain ⟨a50, a51, a52, a53⟩ := rv_5 c
  have t0 := split5 c g0' (a := g 0 - g 4 * c 0) (by
    rw [a00, a10, a20, a30, a40]; ring)
  have t1 := split5 c g1' (a := g 1 - g 4 * c 1) (by
    rw [a01, a11, a21, a31, a41]; ring)
  have t2 := split5 c g2' (a := g 2 - g 4 * c 2) (by
    rw [a02, a12, a22, a32, a42]; ring)
  have t3 := split5 c g3' (a := g 3 - g 4 * c 3) (by
    rw [a03, a13, a23, a33, a43]; ring)
  have tf := split6 c f1' (a := f 1 - f 4 * c 1 + f 5 * (-c 0 + c 3 * c 1)) (by
    rw [a01, a11, a21, a31, a41, a51]; ring)
  -- the bootstrap
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max (max ‖c 0‖ ‖c 1‖) (max ‖c 2‖ ‖c 3‖) := ⟨_, rfl⟩
  have m0 : ‖c 0‖ ≤ M := by rw [hM]; exact (le_max_left _ _).trans (le_max_left _ _)
  have m1 : ‖c 1‖ ≤ M := by rw [hM]; exact (le_max_right _ _).trans (le_max_left _ _)
  have m2 : ‖c 2‖ ≤ M := by rw [hM]; exact (le_max_left _ _).trans (le_max_right _ _)
  have m3 : ‖c 3‖ ≤ M := by rw [hM]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans m0
  have hMρ : M ≤ ρ := by
    rw [hM]
    exact max_le (max_le c0 c1) (max_le c2 c3)
  have hM1 : M ≤ 1 := hMρ.trans hρ1'
  have hMlt : M < 1 := lt_of_le_of_lt hMρ hρ1
  have tl := rv_tail c hM0 hM1 m0 m1 m2 m3
  have hMM : 0 ≤ M * M := mul_nonneg hM0 hM0
  -- the tails of `g`
  have T0 : ‖-(g 0 - g 4 * c 0)‖ ≤ M * M := norm_hasSum_le t0 hMM fun k =>
    (nmul_le (hg (k + 5)) (tl k).1 zero_le_one).trans (le_of_eq (one_mul _))
  have T1 : ‖-(g 1 - g 4 * c 1)‖ ≤ max (M * M) ‖c 0‖ :=
    norm_hasSum_le t1 (hMM.trans (le_max_left _ _)) fun k =>
      (nmul_le (hg (k + 5)) (tl k).2.1 zero_le_one).trans (le_of_eq (one_mul _))
  have T2 : ‖-(g 2 - g 4 * c 2)‖ ≤ max (max (M * M) ‖c 0‖) ‖c 1‖ :=
    norm_hasSum_le t2 (hMM.trans ((le_max_left _ _).trans (le_max_left _ _))) fun k =>
      (nmul_le (hg (k + 5)) (tl k).2.2.1 zero_le_one).trans (le_of_eq (one_mul _))
  have T3 : ‖-(g 3 - g 4 * c 3)‖ ≤ max (max (max (M * M) ‖c 0‖) ‖c 1‖) ‖c 2‖ :=
    norm_hasSum_le t3 (hMM.trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _)))) fun k =>
      (nmul_le (hg (k + 5)) (tl k).2.2.2 zero_le_one).trans (le_of_eq (one_mul _))
  -- `‖cⱼ‖ = ‖g₄cⱼ‖ ≤ max(‖gⱼ‖, tail)`
  have cj : ∀ {j : Fin 4} {B : ℝ}, ‖g j‖ ≤ 7⁻¹ → ‖-(g j - g 4 * c j)‖ ≤ B →
      ‖c j‖ ≤ max 7⁻¹ B := by
    intro j B hgj hT
    have e : g 4 * c j = g j + -(g j - g 4 * c j) := by ring
    have h1 : ‖g 4 * c j‖ = ‖c j‖ := by rw [norm_mul, hg4, one_mul]
    rw [← h1, e]
    exact nle_add2 (hgj.trans (le_max_left _ _)) (hT.trans (le_max_right _ _))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max 7⁻¹ (M * M) := ⟨_, rfl⟩
  have k0 : ‖c 0‖ ≤ K := by rw [hK]; exact cj (j := 0) hg0 T0
  have k1 : ‖c 1‖ ≤ K := by
    have h := cj (j := 1) hg1 T1
    rw [hK]
    refine h.trans (max_le (le_max_left _ _) (max_le (le_max_right _ _) ?_))
    rw [← hK]; exact k0
  have k2 : ‖c 2‖ ≤ K := by
    have h := cj (j := 2) hg2 T2
    rw [hK]
    refine h.trans (max_le (le_max_left _ _) (max_le (max_le (le_max_right _ _) ?_) ?_))
    · rw [← hK]; exact k0
    · rw [← hK]; exact k1
  have k3 : ‖c 3‖ ≤ K := by
    have h := cj (j := 3) hg3 T3
    rw [hK]
    refine h.trans (max_le (le_max_left _ _) (max_le (max_le (max_le (le_max_right _ _) ?_) ?_) ?_))
    · rw [← hK]; exact k0
    · rw [← hK]; exact k1
    · rw [← hK]; exact k2
  have hMK : M ≤ K := by
    rw [hM]
    exact max_le (max_le k0 k1) (max_le k2 k3)
  have hM7 : M ≤ 7⁻¹ := by
    rcases le_total (M * M) 7⁻¹ with h | h
    · rw [hK, max_eq_left h] at hMK
      exact hMK
    · rw [hK, max_eq_right h] at hMK
      have : M ≤ 0 := by nlinarith
      exact this.trans (by norm_num)
  have hMM7 : M * M ≤ 7⁻¹ * 7⁻¹ := mul_le_mul hM7 hM7 hM0 (by norm_num)
  -- `g₀ ≡ g₄c₀` and `f₁ ≡ f₅c₀`
  have G0 : ‖g 0 - g 4 * c 0‖ ≤ 7⁻¹ * 7⁻¹ := by
    rw [← norm_neg]
    exact T0.trans hMM7
  have tl1 := rv_tail1 c hM0 hM1 m0 m1 m2 m3
  have TF : ‖-(f 1 - f 4 * c 1 + f 5 * (-c 0 + c 3 * c 1))‖ ≤ M * M :=
    norm_hasSum_le tf hMM fun k =>
      (nmul_le (hf (k + 6)) (tl1 k) zero_le_one).trans (le_of_eq (one_mul _))
  have F1 : ‖f 1 - f 5 * c 0‖ ≤ 7⁻¹ * 7⁻¹ := by
    have e : f 1 - f 5 * c 0 = f 4 * c 1 - f 5 * (c 3 * c 1) +
        (f 1 - f 4 * c 1 + f 5 * (-c 0 + c 3 * c 1)) := by ring
    rw [e]
    refine nle_add2 (nle_sub2 ?_ ?_) ?_
    · exact nmul_le hf4 (m1.trans hM7) (by norm_num)
    · refine (nmul_le (hf 5) (nmul_le m3 m1 hM0) zero_le_one).trans ?_
      rw [one_mul]
      exact hMM7
    · rw [← norm_neg]
      exact TF.trans hMM7
  -- eliminate `c₀`
  have e : f 1 * g 4 - f 5 * g 0 = g 4 * (f 1 - f 5 * c 0) - f 5 * (g 0 - g 4 * c 0) := by ring
  rw [e]
  refine nle_sub2 ?_ ?_
  · rw [norm_mul, hg4, one_mul]
    exact F1
  · exact (nmul_le (hf 5) G0 zero_le_one).trans (le_of_eq (one_mul _))

end NahmDR.Cmp14
