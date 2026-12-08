import NahmDR.Asm22

/-!
# Theorem 22.1: regular matrices with a shift pole

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22:

> Theorem 22.1 (Regular shift-pole bound). Assume `a, b, d ∈ ℤ₇`, `bE(A) ∈ ℤ₇ˣ`, and rational
> linear shifts `B, C` satisfy `k = -min{v₇(B), v₇(C)} > 0`. Suppose `λ₁ = r ∈ ℚ`,
> `λ₂ = λ₃ = λ₄ = λ₅ = 0`. Then `[K : ℚ] ≤ 4`.

The standing hypotheses of Section 22.1: `K = ℚ(x, y)`, the two Nahm relations hold, the four
letters `X, 1 + X, Y, 1 + Y` (`X = x/(1 - x)`, `Y = y/(1 - y)`) are global units, and
`D = (a + X)(d + Y) - b² ≠ 0`.

* `norm_le_one_of_isIntegral`: an element of `ℂ₇` that is integral over `ℤ` has norm at most `1`.
* `IsGlobalUnit z`: `z ≠ 0`, and `z`, `1/z` are integral over `ℤ`. Then `‖σ z‖ = 1` at every
  embedding `σ : K → ℚ̄₇` (`unit_norm_emb`), and the product of the `σ z` is the norm of `z`,
  which is `±1` (`unit_prod_emb`).
* `embeddings_core`: the theorem from the statements about embeddings: the embeddings are the
  places of `Asm22.core_le_four`, and Lemma 22.3 (`Lemma223.det_unit_embeddings_le_one`) is the
  bound for the places with a unit determinant.
* `finrank_le_four`: **Theorem 22.1**.

As in Lemma 22.3, `a = α/m`, `b = β/m`, `d = δ/m` with `m` prime to `7`, `a₀, b₀, d₀` are the
residues of `a, b, d`, the residue matrix is regular (`Cen22.regular`: `bE(A)` is a unit), and
the shift pole is `max(‖B‖, ‖C‖) ≥ 7`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap NahmDR.Chart1 NahmDR.Cen22 NahmDR.FlatExtra
  NahmDR.Lemma223 NahmDR.Asm22

namespace NahmDR.Thm221

/-! ## Integral elements of `ℂ₇` -/

/-- An element of `ℂ₇` that is integral over `ℤ` has norm at most one. -/
theorem norm_le_one_of_isIntegral {w : C7} (hw : IsIntegral ℤ w) : ‖w‖ ≤ 1 := by
  obtain ⟨p, hp, hev⟩ := hw
  by_contra hcon
  have h1 : 1 < ‖w‖ := not_le.mp hcon
  have h0 : 0 < ‖w‖ := lt_trans zero_lt_one h1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = p.natDegree := ⟨_, rfl⟩
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree,
    map_one (algebraMap ℤ C7), one_mul, ← hn] at hev
  -- the terms below the leading one are smaller than `‖w‖ⁿ`
  have key : ∀ k : ℕ, k ≤ n →
      ‖∑ i ∈ Finset.range k, algebraMap ℤ C7 (p.coeff i) * w ^ i‖ < ‖w‖ ^ n := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, norm_zero]
      exact pow_pos h0 n
    | succ k ih =>
      intro hk
      have hk1 : k ≤ n := by omega
      have hk2 : k < n := by omega
      rw [Finset.sum_range_succ]
      refine nlt_add (ih hk1) ?_
      rw [norm_mul, norm_pow, eq_intCast (algebraMap ℤ C7)]
      have hc : ‖((p.coeff k : ℤ) : C7)‖ ≤ 1 := C7.norm_intCast_le_one _
      have hlt : ‖w‖ ^ k < ‖w‖ ^ n := pow_lt_pow_right₀ h1 hk2
      have hle : ‖((p.coeff k : ℤ) : C7)‖ * ‖w‖ ^ k ≤ 1 * ‖w‖ ^ k :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg w) k)
      rw [one_mul] at hle
      exact lt_of_le_of_lt hle hlt
  have hk := key n le_rfl
  have e : w ^ n = -∑ i ∈ Finset.range n, algebraMap ℤ C7 (p.coeff i) * w ^ i := by
    linear_combination hev
  have hn' : ‖w ^ n‖ = ‖w‖ ^ n := norm_pow w n
  rw [e, norm_neg] at hn'
  rw [hn'] at hk
  exact lt_irrefl _ hk

/-! ## Global units -/

variable {K : Type*} [Field K] [CharZero K]

/-- A unit of the ring of integers of `K`: `z ≠ 0`, and `z` and `1/z` are integral over `ℤ`. -/
def IsGlobalUnit (z : K) : Prop := z ≠ 0 ∧ IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹

/-- An integral element has norm at most one at every embedding. -/
theorem norm_emb_le_one {z : K} (hz : IsIntegral ℤ z) (σ : K →ₐ[ℚ] PadicAlgCl 7) :
    ‖emb σ z‖ ≤ 1 :=
  norm_le_one_of_isIntegral (map_isIntegral_int (emb σ) hz)

/-- A global unit has norm one at every embedding. -/
theorem unit_norm_emb {z : K} (h : IsGlobalUnit z) (σ : K →ₐ[ℚ] PadicAlgCl 7) :
    ‖emb σ z‖ = 1 := by
  obtain ⟨hz0, hz, hzi⟩ := h
  have n1 : ‖emb σ z‖ ≤ 1 := norm_emb_le_one hz σ
  have n2 : ‖emb σ z⁻¹‖ ≤ 1 := norm_emb_le_one hzi σ
  have e : emb σ z * emb σ z⁻¹ = 1 := by
    rw [← RingHom.map_mul (emb σ), mul_inv_cancel₀ hz0, RingHom.map_one (emb σ)]
  have hp : ‖emb σ z‖ * ‖emb σ z⁻¹‖ = 1 := by
    rw [← norm_mul, e, norm_one]
  by_contra hne
  have hlt : ‖emb σ z‖ < 1 := lt_of_le_of_ne n1 hne
  have h3 : ‖emb σ z‖ * ‖emb σ z⁻¹‖ ≤ ‖emb σ z‖ * 1 :=
    mul_le_mul_of_nonneg_left n2 (norm_nonneg _)
  rw [hp, mul_one] at h3
  exact absurd hlt (not_lt.mpr h3)

variable [FiniteDimensional ℚ K]

/-- The product of the conjugates in `ℂ₇` is the norm. -/
theorem prod_emb_eq_norm (z : K) :
    ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ z = ((Algebra.norm ℚ z : ℚ) : C7) := by
  have h := congrArg ιA (Algebra.norm_eq_prod_embeddings ℚ (PadicAlgCl 7) z)
  first
    | rw [map_prod ιA, eq_ratCast (algebraMap ℚ (PadicAlgCl 7)), map_ratCast ιA] at h
    | simp only [map_prod, eq_ratCast, map_ratCast] at h
  first
    | exact h.symm
    | convert h.symm

/-- The norm of a global unit is `±1`: the product of its conjugates in `ℂ₇` is `±1`. -/
theorem unit_prod_emb {z : K} (h : IsGlobalUnit z) :
    ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ z = 1 ∨ ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ z = -1 := by
  obtain ⟨hz0, hz, hzi⟩ := h
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hz)
  obtain ⟨n', hn'⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hzi)
  have hn2 : ((n : ℤ) : ℚ) = Algebra.norm ℚ z := (eq_intCast (algebraMap ℤ ℚ) n).symm.trans hn
  have hn2' : ((n' : ℤ) : ℚ) = Algebra.norm ℚ z⁻¹ :=
    (eq_intCast (algebraMap ℤ ℚ) n').symm.trans hn'
  have e : Algebra.norm ℚ z * Algebra.norm ℚ z⁻¹ = 1 := by
    rw [← MonoidHom.map_mul (Algebra.norm ℚ) z z⁻¹, mul_inv_cancel₀ hz0]
    exact MonoidHom.map_one (Algebra.norm ℚ)
  rw [← hn2, ← hn2'] at e
  have e' : n * n' = 1 := by exact_mod_cast e
  rw [prod_emb_eq_norm z, ← hn2]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one e' with h1 | h1
  · left
    rw [h1]
    first
      | norm_num
      | (push_cast; rfl)
  · right
    rw [h1]
    first
      | norm_num
      | (push_cast; rfl)

/-! ## The scale of the shift -/

set_option maxHeartbeats 1000000 in
/-- The scale `θ` of a rational shift with a pole: `θ = 1/B` or `1/C`, the direction `θ(B, C)`
is integral with a rational residue `(u₀, v₀)` and one of its entries is a unit. -/
theorem shift_scale {B C : C7} (qB : IsRat B) (qC : IsRat C) (hpole : 7 ≤ max ‖B‖ ‖C‖) :
    ∃ (θ : C7) (βr : ℝ) (u0 v0 : ℕ), 7 ≤ βr ∧ ‖θ‖ * βr = 1 ∧ ‖B‖ ≤ βr ∧ ‖C‖ ≤ βr ∧
      ‖θ * B - (u0 : C7)‖ < 1 ∧ ‖θ * C - (v0 : C7)‖ < 1 ∧ (‖θ * B‖ = 1 ∨ ‖θ * C‖ = 1) := by
  by_cases hBC : ‖C‖ ≤ ‖B‖
  · -- `θ = 1/B`, direction `(1 : v)`
    have hβ : 7 ≤ ‖B‖ := by
      rw [max_eq_left hBC] at hpole
      exact hpole
    have hBpos : 0 < ‖B‖ := lt_of_lt_of_le (by norm_num) hβ
    have hB0 : B ≠ 0 := norm_pos_iff.mp hBpos
    obtain ⟨θ, hθd⟩ : ∃ θ : C7, θ = B⁻¹ := ⟨_, rfl⟩
    have hθB : θ * B = 1 := by
      rw [hθd]
      exact inv_mul_cancel₀ hB0
    have hθ : ‖θ‖ * ‖B‖ = 1 := by rw [← norm_mul, hθB, norm_one]
    have qθ : IsRat θ := by
      rw [hθd]
      exact qB.inv
    have iv : ‖θ * C‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hBC (norm_nonneg θ)).trans hθ.le
    obtain ⟨v0, -, cv⟩ := res_rat (qθ.mul qC) iv
    have hu : ‖θ * B - ((1 : ℕ) : C7)‖ < 1 := by
      rw [hθB, Nat.cast_one, sub_self, norm_zero]
      exact zero_lt_one
    have hp : ‖θ * B‖ = 1 := by rw [hθB, norm_one]
    exact ⟨θ, ‖B‖, 1, v0, hβ, hθ, le_rfl, hBC, hu, cv, Or.inl hp⟩
  · -- `θ = 1/C`, direction `(0 : 1)`
    have hlt : ‖B‖ < ‖C‖ := not_le.mp hBC
    have hβ : 7 ≤ ‖C‖ := by
      rw [max_eq_right hlt.le] at hpole
      exact hpole
    have hCpos : 0 < ‖C‖ := lt_of_lt_of_le (by norm_num) hβ
    have hC0 : C ≠ 0 := norm_pos_iff.mp hCpos
    obtain ⟨θ, hθd⟩ : ∃ θ : C7, θ = C⁻¹ := ⟨_, rfl⟩
    have hθC : θ * C = 1 := by
      rw [hθd]
      exact inv_mul_cancel₀ hC0
    have hθ : ‖θ‖ * ‖C‖ = 1 := by rw [← norm_mul, hθC, norm_one]
    have hθpos : 0 < ‖θ‖ := norm_pos_iff.mpr (left_ne_zero_of_mul_eq_one hθC)
    have hu : ‖θ * B - ((0 : ℕ) : C7)‖ < 1 := by
      rw [Nat.cast_zero, sub_zero, norm_mul]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt hθpos) hθ.le
    have cv : ‖θ * C - ((1 : ℕ) : C7)‖ < 1 := by
      rw [hθC, Nat.cast_one, sub_self, norm_zero]
      exact zero_lt_one
    have hp : ‖θ * C‖ = 1 := by rw [hθC, norm_one]
    exact ⟨θ, ‖C‖, 0, 1, hβ, hθ, hlt.le, le_rfl, hu, cv, Or.inr hp⟩

/-! ## The facts at an embedding -/

omit [FiniteDimensional ℚ K] in
set_option maxHeartbeats 1000000 in
/-- The facts at an embedding at which `x, 1 - x, y, 1 - y` are units. -/
theorem pt_of {m : ℕ} {α β δ : ℤ} (aq bq dq Bq Cq rq : ℚ) {x y : K} (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hDK : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (σ : K →ₐ[ℚ] PadicAlgCl 7)
    (hσ : ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1) :
    PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m α β δ (emb σ x)
      (emb σ y) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) := by
  obtain ⟨hUx, hU1x, hUy, hU1y⟩ := hσ
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  obtain ⟨X, hXd⟩ : ∃ X : K, X = x / (1 - x) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : K, Y = y / (1 - y) := ⟨_, rfl⟩
  have hl' : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) X Y j = 0 := by
    intro j hj
    rw [hXd, hYd]
    exact hl j hj
  rw [← hXd, ← hYd] at hl1 hDK
  rw [← hXd, ← hYd]
  have hXx : X * (1 - x) = x := by
    rw [hXd]
    exact div_mul_cancel₀ x h1x
  have hYy : Y * (1 - y) = y := by
    rw [hYd]
    exact div_mul_cancel₀ y h1y
  have h1X1 : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have h1Y1 : (1 + Y) * (1 - y) = 1 := by linear_combination hYy
  have s1x : emb σ (1 - x) = 1 - emb σ x := by rw [map_sub (emb σ), map_one (emb σ)]
  have s1y : emb σ (1 - y) = 1 - emb σ y := by rw [map_sub (emb σ), map_one (emb σ)]
  have nX : ‖emb σ X‖ = 1 := by
    have e := congrArg (fun z => ‖emb σ z‖) hXx
    simp only [map_mul, norm_mul, hU1x, hUx, mul_one] at e
    exact e
  have n1X : ‖1 + emb σ X‖ = 1 := by
    have e := congrArg (fun z => ‖emb σ z‖) h1X1
    simp only [map_mul, map_add, map_one, norm_mul, norm_one, hU1x, mul_one] at e
    exact e
  have nY : ‖emb σ Y‖ = 1 := by
    have e := congrArg (fun z => ‖emb σ z‖) hYy
    simp only [map_mul, norm_mul, hU1y, hUy, mul_one] at e
    exact e
  have n1Y : ‖1 + emb σ Y‖ = 1 := by
    have e := congrArg (fun z => ‖emb σ z‖) h1Y1
    simp only [map_mul, map_add, map_one, norm_mul, norm_one, hU1y, mul_one] at e
    exact e
  have sD : emb σ (hessDet (aq : K) (bq : K) (dq : K) X Y) =
      hessDet (aq : C7) (bq : C7) (dq : C7) (emb σ X) (emb σ Y) := by
    rw [map_hessDet (emb σ), map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ)]
  have L : ∀ j : ℕ, emb σ (lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) X Y j) =
      lam (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (emb σ X) (emb σ Y) j := by
    intro j
    rw [map_lam (emb σ)]
    rw [map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ),
      map_ratCast (emb σ)]
  refine ⟨?_, ?_, hUx, ?_, hUy, ?_, ?_, ?_, nX, n1X, nY, n1Y, ?_, ?_, ?_⟩
  · have e := congrArg (emb σ) hXx
    rwa [map_mul (emb σ), map_sub (emb σ), map_one (emb σ)] at e
  · have e := congrArg (emb σ) hYy
    rwa [map_mul (emb σ), map_sub (emb σ), map_one (emb σ)] at e
  · rw [← s1x]
    exact hU1x
  · rw [← s1y]
    exact hU1y
  · have e := congrArg (emb σ) E1
    simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
  · have e := congrArg (emb σ) E2
    simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
  · rw [← sD]
    exact (map_ne_zero (emb σ)).mpr hDK
  · rw [← L, hl1, map_ratCast (emb σ)]
  · intro j hj
    rw [← L, hl' j hj, map_zero (emb σ)]

/-! ## Theorem 22.1 -/

set_option maxHeartbeats 1000000 in
/-- **Theorem 22.1 from the statements about embeddings.** `x, 1 - x, y, 1 - y` are units at
every embedding into `ℚ̄₇`, and the products of the conjugates of `X, 1 + X, Y, 1 + Y` (the
norms) are `±1`. -/
theorem embeddings_core {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
    (hreg : regular (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hpole : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hDK : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧
      ‖emb σ (1 - y)‖ = 1)
    (nX : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (x / (1 - x)) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (x / (1 - x)) = -1)
    (nX1 : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (1 + x / (1 - x)) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (1 + x / (1 - x)) = -1)
    (nY : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (y / (1 - y)) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (y / (1 - y)) = -1)
    (nY1 : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (1 + y / (1 - y)) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (1 + y / (1 - y)) = -1) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  have haC : (aq : C7) * m = α := by
    have h := congrArg (fun q : ℚ => (q : C7)) haq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hbC : (bq : C7) * m = β := by
    have h := congrArg (fun q : ℚ => (q : C7)) hbq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hdC : (dq : C7) * m = δ := by
    have h := congrArg (fun q : ℚ => (q : C7)) hdq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  -- the scale of the shift
  obtain ⟨θ, βr, u0, v0, hβ, hθ, hB, hC, cu, cv, hprim⟩ :=
    shift_scale (isRat_rat Bq) (isRat_rat Cq) hpole
  -- the places
  have hpt : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m α β δ (emb σ x)
        (emb σ y) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) :=
    fun σ => pt_of aq bq dq Bq Cq rq hx1 hy1 E1 E2 hDK hl1 hl σ (hU σ)
  have sD : ∀ ρ : K →ₐ[ℚ] PadicAlgCl 7,
      emb ρ (hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y))) =
        hessDet (aq : C7) (bq : C7) (dq : C7) (emb ρ (x / (1 - x))) (emb ρ (y / (1 - y))) := by
    intro ρ
    rw [map_hessDet (emb ρ), map_ratCast (emb ρ), map_ratCast (emb ρ), map_ratCast (emb ρ)]
  -- Lemma 22.3: at most one place with a unit determinant
  have hle := det_unit_embeddings_le_one hm aq bq dq Bq Cq rq haq hbq hdq ha0 hb0 hd0 ca cb cd
    hreg hpole hgen hx1 hy1 E1 E2 hl1 hl
  rw [Finset.card_le_one] at hle
  have hunit : ∀ σ τ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖hessDet (aq : C7) (bq : C7) (dq : C7) (emb σ (x / (1 - x)))
        (emb σ (y / (1 - y)))‖ = 1 →
      ‖hessDet (aq : C7) (bq : C7) (dq : C7) (emb τ (x / (1 - x)))
        (emb τ (y / (1 - y)))‖ = 1 → σ = τ := by
    intro σ τ hσ hτ
    obtain ⟨a1, a2, a3, a4⟩ := hU σ
    obtain ⟨b1, b2, b3, b4⟩ := hU τ
    have dσ : ‖emb σ (hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ = 1 := by
      rw [sD σ]
      exact hσ
    have dτ : ‖emb τ (hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ = 1 := by
      rw [sD τ]
      exact hτ
    exact hle σ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, a1, a2, a3, a4, dσ⟩) τ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, b1, b2, b3, b4, dτ⟩)
  -- the norms
  have nX1' : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ (x / (1 - x))) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ (x / (1 - x))) = -1 := by
    have ec : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (1 + x / (1 - x)) =
        ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ (x / (1 - x))) :=
      Finset.prod_congr rfl fun σ _ => by rw [map_add (emb σ), map_one (emb σ)]
    rw [ec] at nX1
    exact nX1
  have nY1' : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ (y / (1 - y))) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ (y / (1 - y))) = -1 := by
    have ec : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (1 + y / (1 - y)) =
        ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ (y / (1 - y))) :=
      Finset.prod_congr rfl fun σ _ => by rw [map_add (emb σ), map_one (emb σ)]
    rw [ec] at nY1
    exact nY1
  have hc := card_embeddings (K := K)
  rw [← hc]
  exact core_le_four hm haC hbC hdC ca cb cd cu cv hreg hβ hθ hB hC hprim
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ x) (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ y)
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ (x / (1 - x)))
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ (y / (1 - y))) hpt
    (fun σ τ hx hy => embedding_ext hgen hx hy) hunit nX nX1' nY nY1'

set_option maxHeartbeats 1000000 in
/-- **Theorem 22.1** (regular shift-pole bound). Let `K = ℚ(x, y)`, where `(x, y)` satisfies the
Nahm equations `(1 - x)^m = x^α y^β`, `(1 - y)^m = x^β y^δ` of the matrix
`(a b; b d) = (α/m, β/m; β/m, δ/m)`, with `m` prime to `7`. Assume that the residue matrix
`(a₀ b₀; b₀ d₀)` modulo `7` is regular, that the rational shifts `B, C` have a pole at `7`, that
`X = x/(1 - x)`, `1 + X`, `Y = y/(1 - y)`, `1 + Y` are global units, that `D ≠ 0`, and that
`λ₁ = r ∈ ℚ`, `λ₂ = λ₃ = λ₄ = λ₅ = 0`. Then `[K : ℚ] ≤ 4`. -/
theorem finrank_le_four {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
    (hreg : regular (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hpole : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hDK : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (gX : IsGlobalUnit (x / (1 - x))) (gX1 : IsGlobalUnit (1 + x / (1 - x)))
    (gY : IsGlobalUnit (y / (1 - y))) (gY1 : IsGlobalUnit (1 + y / (1 - y))) :
    Module.finrank ℚ K ≤ 4 := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  have hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧
      ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 := by
    intro σ
    have aX : ‖emb σ (x / (1 - x))‖ = 1 := unit_norm_emb gX σ
    have aX1 : ‖emb σ (1 + x / (1 - x))‖ = 1 := unit_norm_emb gX1 σ
    have aY : ‖emb σ (y / (1 - y))‖ = 1 := unit_norm_emb gY σ
    have aY1 : ‖emb σ (1 + y / (1 - y))‖ = 1 := unit_norm_emb gY1 σ
    have n1x : ‖emb σ (1 - x)‖ = 1 := by
      have e : emb σ (1 + x / (1 - x)) * emb σ (1 - x) = 1 := by
        rw [← RingHom.map_mul (emb σ), h1X1, RingHom.map_one (emb σ)]
      have e2 := congrArg norm e
      rw [norm_mul, aX1, one_mul, norm_one] at e2
      exact e2
    have nx : ‖emb σ x‖ = 1 := by
      have e : emb σ (x / (1 - x)) * emb σ (1 - x) = emb σ x := by
        rw [← RingHom.map_mul (emb σ), hXx]
      have e2 := congrArg norm e
      rw [norm_mul, aX, n1x, mul_one] at e2
      exact e2.symm
    have n1y : ‖emb σ (1 - y)‖ = 1 := by
      have e : emb σ (1 + y / (1 - y)) * emb σ (1 - y) = 1 := by
        rw [← RingHom.map_mul (emb σ), h1Y1, RingHom.map_one (emb σ)]
      have e2 := congrArg norm e
      rw [norm_mul, aY1, one_mul, norm_one] at e2
      exact e2
    have ny : ‖emb σ y‖ = 1 := by
      have e : emb σ (y / (1 - y)) * emb σ (1 - y) = emb σ y := by
        rw [← RingHom.map_mul (emb σ), hYy]
      have e2 := congrArg norm e
      rw [norm_mul, aY, n1y, mul_one] at e2
      exact e2.symm
    exact ⟨nx, n1x, ny, n1y⟩
  exact embeddings_core hm aq bq dq Bq Cq rq haq hbq hdq ha0 hb0 hd0 ca cb cd hreg hpole hgen
    hx1 hy1 E1 E2 hDK hl1 hl hU (unit_prod_emb gX) (unit_prod_emb gX1) (unit_prod_emb gY)
    (unit_prod_emb gY1)

end NahmDR.Thm221
