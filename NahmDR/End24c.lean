import NahmDR.End24b
import NahmDR.M24

/-!
# The endpoint gap (Theorem 24.4)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 24.7-24.9.
In the situation of `NahmDR.End24.Deep` (the matrix `a = t(z² + ε)`, `b = 1 + tz`, `d = t` with
`v(t) ≥ 1`, a solution `(x, y)` of the Nahm equations with unit letters, `σ = x + y - 1 ≠ 0`,
`v(σ) > v(t)`), assume that the first coefficient `λ₁` is a rational number `r` for rational
shifts `B, C` with a pole. Then `v(w) ≥ 1/2` for `w = x/(1 - x) - z` (`endpoint_gap`).

The proof: if `0 < v(w) < 1/2`, then `v(w) = ρ = 1/(12·7^h)` and
`v(S) = v(ε) - h - 5/12 - ρ` for `S = (XY - 1)/t` (`End24b.depth`). At such a point (`Ctx`)
the polynomial certificate of `M24.lean` gives, for `q = 1/B` or `1/C`:

* case 1 (`U - zV` a unit): `v(q² t r) = -2ρ`;
* case 2 (`U = z + η`, `V = 1`): `v(2 q² t r - 1)` is one of `v(S) - 2ρ`, `v(q) - 2ρ`,
  `v(η) - ρ`.

Each of these is not an integer, while `q² t r` is a rational number.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.FlatExtra NahmDR.ProdExtra NahmDR.Gauss7

open NahmDR.Cubic22 (i_add i_neg i_sub i_mul i_pow i_one n2 n3)

namespace NahmDR.End24

/-! ## Small lemmas -/

/-- An integer is not strictly between `0` and `1`. -/
theorem no_int {N : ℤ} {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (h : (N : ℝ) = c) : False := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by
    rw [h]
    exact h0
  have hN1 : (N : ℝ) < 1 := by
    rw [h]
    exact h1
  have a : 0 < N := by exact_mod_cast hN0
  have b : N < 1 := by exact_mod_cast hN1
  omega

theorem lt_of_factor {a x y Λ : ℝ} (ha : 0 ≤ a) (hxy : x < y) (hΛ : 0 < Λ) (h : a * y ≤ Λ) :
    a * x < Λ := by
  rcases eq_or_lt_of_le ha with h0 | h0
  · rw [← h0, zero_mul]
    exact hΛ
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hxy h0) h

/-- Three terms with different norms and a smaller error: the norm of the sum is the norm of one
of the terms. -/
theorem norm_three {x1 x2 x3 R : C7} (hx1 : x1 ≠ 0) (h13 : ‖x1‖ ≠ ‖x3‖)
    (h12 : x2 ≠ 0 → ‖x1‖ ≠ ‖x2‖) (h32 : x2 ≠ 0 → ‖x3‖ ≠ ‖x2‖)
    (hR : ‖R‖ < max (max ‖x1‖ ‖x3‖) ‖x2‖) :
    ‖x1 + x3 + x2 + R‖ = ‖x1‖ ∨ ‖x1 + x3 + x2 + R‖ = ‖x3‖ ∨
      (x2 ≠ 0 ∧ ‖x1 + x3 + x2 + R‖ = ‖x2‖) := by
  have e13 : ‖x1 + x3‖ = max ‖x1‖ ‖x3‖ :=
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h13
  have hpos : 0 < max ‖x1‖ ‖x3‖ := lt_max_of_lt_left (norm_pos_iff.mpr hx1)
  by_cases hx2 : x2 = 0
  · rw [hx2, norm_zero, max_eq_left hpos.le] at hR
    have hR' : ‖R‖ < ‖x1 + x3‖ := by
      rw [e13]
      exact hR
    have e : ‖x1 + x3 + x2 + R‖ = max ‖x1‖ ‖x3‖ := by
      rw [hx2, add_zero, nadd_of_lt hR', e13]
    rcases max_choice ‖x1‖ ‖x3‖ with hm | hm
    · exact Or.inl (e.trans hm)
    · exact Or.inr (Or.inl (e.trans hm))
  · have hne : ‖x1 + x3‖ ≠ ‖x2‖ := by
      rw [e13]
      rcases max_choice ‖x1‖ ‖x3‖ with hm | hm
      · rw [hm]
        exact h12 hx2
      · rw [hm]
        exact h32 hx2
    have e123 : ‖x1 + x3 + x2‖ = max (max ‖x1‖ ‖x3‖) ‖x2‖ := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, e13]
    have hR' : ‖R‖ < ‖x1 + x3 + x2‖ := by
      rw [e123]
      exact hR
    have e : ‖x1 + x3 + x2 + R‖ = max (max ‖x1‖ ‖x3‖) ‖x2‖ := by
      rw [nadd_of_lt hR', e123]
    rcases max_choice (max ‖x1‖ ‖x3‖) ‖x2‖ with hm | hm
    · rcases max_choice ‖x1‖ ‖x3‖ with hm' | hm'
      · exact Or.inl (e.trans (hm.trans hm'))
      · exact Or.inr (Or.inl (e.trans (hm.trans hm')))
    · exact Or.inr (Or.inr ⟨hx2, e.trans hm⟩)

/-- Valuations from an equality of norms of the form `‖a‖ ‖w‖^m = ‖b‖ ‖w‖^n`. -/
theorem val_of_norm {a b wv : C7} {m n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hw : wv ≠ 0)
    (h : ‖a‖ * ‖wv‖ ^ m = ‖b‖ * ‖wv‖ ^ n) :
    Val7.val a + (m : ℝ) * Val7.val wv = Val7.val b + (n : ℝ) * Val7.val wv := by
  have e : ‖a * wv ^ m‖ = ‖b * wv ^ n‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    exact h
  have h2 := Val7.val_eq_of_norm_eq e
  rw [Val7.val_mul ha (pow_ne_zero m hw), Val7.val_mul hb (pow_ne_zero n hw), Val7.val_pow,
    Val7.val_pow] at h2
  exact h2

theorem rho_bounds (h : ℕ) :
    0 < 1 / (12 * (7 : ℝ) ^ h) ∧ 1 / (12 * (7 : ℝ) ^ h) ≤ 1 / 12 := by
  have h7 : (1 : ℝ) ≤ (7 : ℝ) ^ h := one_le_pow₀ (by norm_num)
  have h12 : (12 : ℝ) ≤ 12 * (7 : ℝ) ^ h := by linarith
  have hpos : (0 : ℝ) < 12 * (7 : ℝ) ^ h := by linarith
  exact ⟨one_div_pos.mpr hpos, one_div_le_one_div_of_le (by norm_num) h12⟩

/-! ## The point of Section 24.9 -/

/-- The point of Section 24.9: the depth `v(w) = 1/(12·7^h)`, `S = (XY - 1)/t` with
`v(S) = v(ε) - h - 5/12 - v(w) > 0`, and `λ₁ = r`. -/
structure Ctx (z t ε wv S Y B C r : C7) (h n0 : ℕ) : Prop where
  uz : ‖z‖ = 1
  uz1 : ‖1 + z‖ = 1
  uX : ‖wv + z‖ = 1
  ht0 : t ≠ 0
  nt : ‖t‖ ≤ 7⁻¹
  hε0 : ε ≠ 0
  vε : Val7.val ε = (n0 : ℝ)
  hw0 : wv ≠ 0
  vw : Val7.val wv = 1 / (12 * (7 : ℝ) ^ h)
  hS0 : S ≠ 0
  vS : Val7.val S = (n0 : ℝ) - (h : ℝ) - 5 / 12 - 1 / (12 * (7 : ℝ) ^ h)
  hs0 : 0 < Val7.val S
  hY : (wv + z) * Y = 1 + t * S
  hD : hessDet (t * (z ^ 2 + ε)) (1 + t * z) t (wv + z) Y ≠ 0
  hlam : lam (t * (z ^ 2 + ε)) (1 + t * z) t B C (wv + z) Y 1 = r

variable {z t ε wv S Y B C r : C7} {h n0 : ℕ}

/-- The numbers `ρ = v(w)` and `s = v(S)`. -/
theorem Ctx.nums (K : Ctx z t ε wv S Y B C r h n0) :
    ∃ ρ s : ℝ, Val7.val wv = ρ ∧ Val7.val S = s ∧ 0 < ρ ∧ ρ ≤ 1 / 12 ∧ 1 / 2 ≤ s ∧
      s = (n0 : ℝ) - (h : ℝ) - 5 / 12 - ρ ∧ (h : ℝ) + 1 ≤ (n0 : ℝ) := by
  obtain ⟨hρ0, hρ1⟩ := rho_bounds h
  have hpos := K.hs0
  rw [K.vS] at hpos
  have h1 : (h : ℝ) < (n0 : ℝ) := by linarith
  have h2 : h < n0 := by exact_mod_cast h1
  have h3' : h + 1 ≤ n0 := by omega
  have h3 : (h : ℝ) + 1 ≤ (n0 : ℝ) := by exact_mod_cast h3'
  refine ⟨1 / (12 * (7 : ℝ) ^ h), Val7.val S, K.vw, rfl, hρ0, hρ1, ?_, K.vS, h3⟩
  rw [K.vS]
  linarith

/-- The sizes at the point. -/
theorem Ctx.norms (K : Ctx z t ε wv S Y B C r h n0) :
    0 < ‖wv‖ ∧ ‖wv‖ < 1 ∧ 7⁻¹ < ‖wv‖ ^ 5 ∧ ‖S‖ < ‖wv‖ ^ 4 ∧ ‖ε‖ < ‖S‖ * ‖wv‖ ^ 4 := by
  obtain ⟨ρ, s, hρ, hs, hρ0, hρ1, hs2, hsn, hn⟩ := K.nums
  have hw0 := K.hw0
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have nw0 : 0 < ‖wv‖ := norm_pos_iff.mpr hw0
  have hvpos : 0 < Val7.val wv := by
    rw [hρ]
    exact hρ0
  have nw1 : ‖wv‖ < 1 := (Val7.val_pos hw0).mp hvpos
  have v4 : Val7.val (wv ^ 4) = 4 * ρ := by
    rw [Val7.val_pow, hρ]
    norm_num
  have v5 : Val7.val (wv ^ 5) = 5 * ρ := by
    rw [Val7.val_pow, hρ]
    norm_num
  have hw4 : wv ^ 4 ≠ 0 := pow_ne_zero 4 hw0
  have hw5 : wv ^ 5 ≠ 0 := pow_ne_zero 5 hw0
  -- `7⁻¹ < ‖w‖⁵`
  have a1 : Val7.val (wv ^ 5) < Val7.val (7 : C7) := by
    rw [v5, Val7.val_seven]
    linarith
  have n7 := (Val7.val_lt_val hw5 Val7.seven_ne_zero).mp a1
  rw [C7.norm_seven, norm_pow] at n7
  -- `‖S‖ < ‖w‖⁴`
  have a2 : Val7.val (wv ^ 4) < Val7.val S := by
    rw [v4, hs]
    linarith
  have nS := (Val7.val_lt_val hw4 K.hS0).mp a2
  rw [norm_pow] at nS
  -- `‖ε‖ < ‖S‖ ‖w‖⁴`
  have hSw : S * wv ^ 4 ≠ 0 := mul_ne_zero K.hS0 hw4
  have a3 : Val7.val (S * wv ^ 4) < Val7.val ε := by
    rw [Val7.val_mul K.hS0 hw4, v4, hs, K.vε]
    linarith
  have nε := (Val7.val_lt_val hSw K.hε0).mp a3
  rw [norm_mul, norm_pow] at nε
  exact ⟨nw0, nw1, n7, nS, nε⟩

/-- `‖Q‖ = ‖w‖²` for `Q = w² + (1 + tX)ε + (X + t(z² + ε))S`. -/
theorem Ctx.normQ (K : Ctx z t ε wv S Y B C r h n0) :
    ‖wv * wv + (1 + t * (wv + z)) * ε + (wv + z + t * (z * z + ε)) * S‖ = ‖wv‖ ^ 2 := by
  obtain ⟨nw0, nw1, n7, nS, nε⟩ := K.norms
  have iw : ‖wv‖ ≤ 1 := nw1.le
  have iz : ‖z‖ ≤ 1 := K.uz.le
  have iX : ‖wv + z‖ ≤ 1 := K.uX.le
  have it : ‖t‖ ≤ 1 := K.nt.trans (by norm_num)
  have hw41 : ‖wv‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) iw
  have iS : ‖S‖ ≤ 1 := nS.le.trans hw41
  have hw42 : ‖wv‖ ^ 4 ≤ ‖wv‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) iw (by norm_num)
  have nS2 : ‖S‖ < ‖wv‖ ^ 2 := lt_of_lt_of_le nS hw42
  have nε2 : ‖ε‖ < ‖wv‖ ^ 2 :=
    lt_trans (lt_of_lt_of_le nε (mul_le_of_le_one_right (norm_nonneg _) hw41)) nS2
  have iε : ‖ε‖ ≤ 1 := nε2.le.trans (pow_le_one₀ (norm_nonneg _) iw)
  have nA : ‖wv * wv‖ = ‖wv‖ ^ 2 := by rw [norm_mul, sq]
  have c1 : ‖1 + t * (wv + z)‖ ≤ 1 := i_add i_one (i_mul it iX)
  have c2 : ‖wv + z + t * (z * z + ε)‖ ≤ 1 := i_add iX (i_mul it (i_add (i_mul iz iz) iε))
  have nB : ‖(1 + t * (wv + z)) * ε‖ < ‖wv * wv‖ := by
    rw [norm_mul, nA]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) c1) nε2
  have nC : ‖(wv + z + t * (z * z + ε)) * S‖ < ‖wv * wv + (1 + t * (wv + z)) * ε‖ := by
    rw [nadd_of_lt nB, norm_mul, nA]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) c2) nS2
  rw [nadd_of_lt nC, nadd_of_lt nB, nA]

/-- **Case 1.** `U - zV` is a unit: `v(q² t r) = -2ρ` is not an integer. -/
theorem Ctx.case1 (K : Ctx z t ε wv S Y B C r h n0) {q U V : C7} (hq0 : q ≠ 0)
    (hq7 : ‖q‖ ≤ 7⁻¹) (hU1 : ‖U‖ ≤ 1) (hV1 : ‖V‖ ≤ 1) (hUV : ‖U - z * V‖ = 1) (hU : U = q * B)
    (hV : V = q * C) (Rr : ℚ) (hRr : q ^ 2 * t * r = (Rr : C7)) : False := by
  obtain ⟨ρ, s, hρ, hs, hρ0, hρ1, hs2, hsn, hn⟩ := K.nums
  obtain ⟨nw0, nw1, n7, nS, nε⟩ := K.norms
  have hw0 := K.hw0
  have hw54 : ‖wv‖ ^ 5 < ‖wv‖ ^ 4 := pow_lt_pow_right_of_lt_one₀ nw0 nw1 (by norm_num)
  have h74 : 7⁻¹ < ‖wv‖ ^ 4 := lt_trans n7 hw54
  have hw41 : ‖wv‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) nw1.le
  have hε4 : ‖ε‖ < ‖wv‖ ^ 4 :=
    lt_trans (lt_of_lt_of_le nε (mul_le_of_le_one_right (norm_nonneg _) hw41)) nS
  have nM := M24.case1 K.uz hw0 nw1 (lt_of_le_of_lt K.nt h74) hε4 nS (lt_of_le_of_lt hq7 h74)
    hU1 hV1 hUV
  have hX0 : wv + z ≠ 0 := Val7.ne_zero_of_unit K.uX
  rw [M24.M4_val K.ht0 hq0 hX0 K.hY K.hD hU hV K.hlam] at nM
  have nQ := K.normQ
  obtain ⟨Q, hQ⟩ : ∃ Q : C7, Q =
      wv * wv + (1 + t * (wv + z)) * ε + (wv + z + t * (z * z + ε)) * S := ⟨_, rfl⟩
  rw [← hQ] at nM nQ
  have e : 24 * q ^ 2 * (wv + z) * t * r * Q ^ 3 = 24 * ((wv + z) * ((Rr : C7) * Q ^ 3)) := by
    rw [← hRr]
    ring
  rw [e, norm_mul, norm_mul, norm_mul, norm_pow, nQ, C7.norm_24, K.uX, one_mul, one_mul] at nM
  -- `nM : ‖Rr‖ (‖w‖²)³ = ‖w‖⁴`
  have hRr0 : Rr ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, norm_zero, zero_mul] at nM
    exact (pow_pos nw0 4).ne nM
  have hRC : (Rr : C7) ≠ 0 := Val7.rat_ne_zero hRr0
  have e2 : ‖(Rr : C7)‖ * ‖wv‖ ^ 6 = ‖(1 : C7)‖ * ‖wv‖ ^ 4 := by
    rw [norm_one, one_mul, ← nM]
    ring
  have hv := val_of_norm hRC one_ne_zero hw0 e2
  rw [Val7.val_one, hρ] at hv
  push_cast at hv
  obtain ⟨n, hnR⟩ := Val7.val_rat hRr0
  rw [hnR] at hv
  have hc : (((-n : ℤ)) : ℝ) = 2 * ρ := by
    push_cast
    linarith
  exact no_int (by linarith) (by linarith) hc

/-- **Case 2.** `U = z + η`, `V = 1`: `v(2 q² t r - 1)` is one of `v(S) - 2ρ`, `v(q) - 2ρ`,
`v(η) - ρ`, and none of them is an integer. -/
theorem Ctx.case2 (K : Ctx z t ε wv S Y B C r h n0) {q η : C7} (hq0 : q ≠ 0) (hq7 : ‖q‖ ≤ 7⁻¹)
    (hη7 : ‖η‖ ≤ 7⁻¹) (hU : z + η = q * B) (hV : 1 = q * C) (κ : ℤ)
    (hκ : Val7.val q = (κ : ℝ)) (hηint : η ≠ 0 → ∃ j : ℤ, Val7.val η = (j : ℝ)) (Tq : ℚ)
    (hT : 2 * (q ^ 2 * t * r) - 1 = (Tq : C7)) : False := by
  obtain ⟨ρ, s, hρ, hs, hρ0, hρ1, hs2, hsn, hn⟩ := K.nums
  obtain ⟨nw0, nw1, n7, nS, nε⟩ := K.norms
  have hw0 := K.hw0
  have hS0 := K.hS0
  have nSpos : 0 < ‖S‖ := norm_pos_iff.mpr hS0
  have nqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hw54 : ‖wv‖ ^ 5 < ‖wv‖ ^ 4 := pow_lt_pow_right_of_lt_one₀ nw0 nw1 (by norm_num)
  have hw65 : ‖wv‖ ^ 6 < ‖wv‖ ^ 5 := pow_lt_pow_right_of_lt_one₀ nw0 nw1 (by norm_num)
  have h74 : 7⁻¹ < ‖wv‖ ^ 4 := lt_trans n7 hw54
  have hw41 : ‖wv‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) nw1.le
  have iS : ‖S‖ ≤ 1 := nS.le.trans hw41
  have iε : ‖ε‖ ≤ 1 := (nε.le.trans (mul_le_of_le_one_right (norm_nonneg _) hw41)).trans iS
  have i7 : (7⁻¹ : ℝ) ≤ 1 := by norm_num
  have hX0 : wv + z ≠ 0 := Val7.ne_zero_of_unit K.uX
  have uz1' : ‖z + 1‖ = 1 := by
    rw [add_comm]
    exact K.uz1
  -- the value of `M4b` and the decomposition
  have eM := M24.M4b_val (V := 0) K.ht0 hq0 hX0 K.hY K.hD hU hV K.hlam
  have esp := M24.eval_split2 z wv t ε S η 0 q
  rw [eM] at esp
  have nQ := K.normQ
  obtain ⟨Q, hQ⟩ : ∃ Q : C7, Q =
      wv * wv + (1 + t * (wv + z)) * ε + (wv + z + t * (z * z + ε)) * S := ⟨_, rfl⟩
  rw [← hQ] at esp nQ
  obtain ⟨L1, hL1⟩ : ∃ L1 : C7, L1 = -12 * (z ^ 2 * S * wv ^ 4) := ⟨_, rfl⟩
  obtain ⟨L3, hL3⟩ : ∃ L3 : C7, L3 = 24 * (z ^ 2 * (z + 1) * q * wv ^ 4) := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L2 : C7, L2 = -24 * (z * η * wv ^ 5) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : C7, R = QPoly.eval (M24.pt z wv t ε S η 0 q) M24.Rem2 := ⟨_, rfl⟩
  rw [← hL1, ← hL3, ← hL2, ← hR] at esp
  have eT : L1 + L3 + L2 + R = 12 * ((wv + z) * ((Tq : C7) * Q ^ 3)) := by
    rw [← esp, ← hT]
    ring
  -- the three leading terms
  have nL1 : ‖L1‖ = ‖S‖ * ‖wv‖ ^ 4 := by
    rw [hL1, norm_mul, norm_neg, C7.norm_twelve, norm_mul, norm_mul, norm_pow, norm_pow, K.uz]
    ring
  have nL3 : ‖L3‖ = ‖q‖ * ‖wv‖ ^ 4 := by
    rw [hL3, norm_mul, C7.norm_24, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, K.uz, uz1']
    ring
  have nL2 : ‖L2‖ = ‖η‖ * ‖wv‖ ^ 5 := by
    rw [hL2, norm_mul, norm_neg, C7.norm_24, norm_mul, norm_mul, norm_pow, K.uz]
    ring
  have hL1pos : 0 < ‖L1‖ := by
    rw [nL1]
    exact mul_pos nSpos (pow_pos nw0 4)
  have hL10 : L1 ≠ 0 := norm_pos_iff.mp hL1pos
  have hL3pos : 0 < ‖L3‖ := by
    rw [nL3]
    exact mul_pos nqpos (pow_pos nw0 4)
  have hηL : L2 ≠ 0 → η ≠ 0 := by
    intro h2 h0
    apply h2
    rw [hL2, h0]
    ring
  -- the remainder
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = max (max ‖L1‖ ‖L3‖) ‖L2‖ := ⟨_, rfl⟩
  have bL1 : ‖S‖ * ‖wv‖ ^ 4 ≤ Λ := by
    rw [hΛ, ← nL1]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have bL3 : ‖q‖ * ‖wv‖ ^ 4 ≤ Λ := by
    rw [hΛ, ← nL3]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have bL2 : ‖η‖ * ‖wv‖ ^ 5 ≤ Λ := by
    rw [hΛ, ← nL2]
    exact le_max_right _ _
  have hΛpos : 0 < Λ := lt_of_lt_of_le (mul_pos nSpos (pow_pos nw0 4)) bL1
  have t4 : ‖t‖ < ‖wv‖ ^ 4 := lt_of_le_of_lt K.nt h74
  have t5 : ‖t‖ < ‖wv‖ ^ 5 := lt_of_le_of_lt K.nt n7
  have η4 : ‖η‖ < ‖wv‖ ^ 4 := lt_of_le_of_lt hη7 h74
  have η5 : ‖η‖ < ‖wv‖ ^ 5 := lt_of_le_of_lt hη7 n7
  have q4 : ‖q‖ < ‖wv‖ ^ 4 := lt_of_le_of_lt hq7 h74
  have b2 : ‖S‖ ^ 2 < Λ := by
    rw [sq]
    exact lt_of_factor (norm_nonneg _) nS hΛpos bL1
  have b9 : ‖η‖ * ‖q‖ < Λ := by
    rw [mul_comm]
    exact lt_of_factor (norm_nonneg _) η4 hΛpos bL3
  have b7 : ‖η‖ ^ 2 < Λ := by
    rw [sq]
    exact lt_of_factor (norm_nonneg _) η5 hΛpos bL2
  have b11 : ‖q‖ ^ 2 < Λ := by
    rw [sq]
    exact lt_of_factor (norm_nonneg _) q4 hΛpos bL3
  have hRlt : ‖R‖ < Λ := by
    rw [hR]
    exact M24.case2 K.uz.le nw1.le (K.nt.trans i7) iε iS (hη7.trans i7) (by simp)
      (hq7.trans i7) hΛpos (lt_of_lt_of_le nε bL1) b2
      (lt_of_factor (norm_nonneg _) t4 hΛpos bL1) (lt_of_factor (norm_nonneg _) η4 hΛpos bL1)
      (lt_of_factor (norm_nonneg _) q4 hΛpos bL1) (lt_of_factor (norm_nonneg _) hw54 hΛpos bL1)
      b7 (lt_of_factor (norm_nonneg _) t5 hΛpos bL2) b9
      (lt_of_factor (norm_nonneg _) hw65 hΛpos bL2) b11
      (lt_of_factor (norm_nonneg _) t4 hΛpos bL3) (lt_of_factor (norm_nonneg _) hw54 hΛpos bL3)
  rw [hΛ] at hRlt
  -- the valuations of the leading terms are different
  have hvq : Val7.val q = (κ : ℝ) := hκ
  have h13 : ‖L1‖ ≠ ‖L3‖ := by
    intro heq
    rw [nL1, nL3] at heq
    have hv := val_of_norm hS0 hq0 hw0 heq
    rw [hs, hvq, hρ] at hv
    have hc : ((((n0 : ℤ) - (h : ℤ) - κ : ℤ)) : ℝ) = 5 / 12 + ρ := by
      push_cast
      linarith
    exact no_int (by linarith) (by linarith) hc
  have h12 : L2 ≠ 0 → ‖L1‖ ≠ ‖L2‖ := by
    intro h2 heq
    have hη0 := hηL h2
    obtain ⟨j, hj⟩ := hηint hη0
    rw [nL1, nL2] at heq
    have hv := val_of_norm hS0 hη0 hw0 heq
    rw [hs, hj, hρ] at hv
    push_cast at hv
    have hc : ((((n0 : ℤ) - (h : ℤ) - j : ℤ)) : ℝ) = 5 / 12 + 2 * ρ := by
      push_cast
      linarith
    exact no_int (by linarith) (by linarith) hc
  have h32 : L2 ≠ 0 → ‖L3‖ ≠ ‖L2‖ := by
    intro h2 heq
    have hη0 := hηL h2
    obtain ⟨j, hj⟩ := hηint hη0
    rw [nL3, nL2] at heq
    have hv := val_of_norm hq0 hη0 hw0 heq
    rw [hvq, hj, hρ] at hv
    push_cast at hv
    have hc : (((κ - j : ℤ)) : ℝ) = ρ := by
      push_cast
      linarith
    exact no_int hρ0 (by linarith) hc
  -- the norm of the sum
  have nT : ‖L1 + L3 + L2 + R‖ = ‖(Tq : C7)‖ * ‖wv‖ ^ 6 := by
    rw [eT, norm_mul, norm_mul, norm_mul, norm_pow, nQ, C7.norm_twelve, K.uX]
    ring
  have key : ∀ {a : C7} {mm : ℕ}, a ≠ 0 → ‖L1 + L3 + L2 + R‖ = ‖a‖ * ‖wv‖ ^ mm →
      ∃ N : ℤ, (N : ℝ) + 6 * ρ = Val7.val a + (mm : ℝ) * ρ := by
    intro a mm ha hnorm
    rw [nT] at hnorm
    have hTq0 : Tq ≠ 0 := by
      intro h0
      rw [h0, Rat.cast_zero, norm_zero, zero_mul] at hnorm
      exact (mul_pos (norm_pos_iff.mpr ha) (pow_pos nw0 mm)).ne hnorm
    obtain ⟨N, hN⟩ := Val7.val_rat hTq0
    have hv := val_of_norm (Val7.rat_ne_zero hTq0) ha hw0 hnorm
    rw [hN, hρ] at hv
    push_cast at hv
    exact ⟨N, hv⟩
  rcases norm_three hL10 h13 h12 h32 hRlt with hc | hc | ⟨h2, hc⟩
  · -- the term `S w⁴`
    rw [nL1] at hc
    obtain ⟨N, hN⟩ := key hS0 hc
    rw [hs] at hN
    push_cast at hN
    have hc' : ((((n0 : ℤ) - (h : ℤ) - N : ℤ)) : ℝ) = 5 / 12 + 3 * ρ := by
      push_cast
      linarith
    exact no_int (by linarith) (by linarith) hc'
  · -- the term `q w⁴`
    rw [nL3] at hc
    obtain ⟨N, hN⟩ := key hq0 hc
    rw [hvq] at hN
    push_cast at hN
    have hc' : (((κ - N : ℤ)) : ℝ) = 2 * ρ := by
      push_cast
      linarith
    exact no_int (by linarith) (by linarith) hc'
  · -- the term `η w⁵`
    have hη0 := hηL h2
    obtain ⟨j, hj⟩ := hηint hη0
    rw [nL2] at hc
    obtain ⟨N, hN⟩ := key hη0 hc
    rw [hj] at hN
    push_cast at hN
    have hc' : (((j - N : ℤ)) : ℝ) = ρ := by
      push_cast
      linarith
    exact no_int hρ0 (by linarith) hc'

/-! ## Theorem 24.4 -/

variable {tq zq εq : ℚ} {m : ℕ} {α β δ : ℤ} {x y : C7}

/-- **Theorem 24.4 (endpoint gap).** In the situation of `Deep`, with `ε ∈ 7ℤ₇`, rational shifts
`B, C` with a pole, `D ≠ 0` and a rational first coefficient `λ₁ = r`: if `v(w) > 0` for
`w = x/(1 - x) - z`, then `v(w) ≥ 1/2`. -/
theorem endpoint_gap (D : Deep tq zq εq m α β δ x y) (hε : ‖(εq : C7)‖ < 1) (Bq Cq rq : ℚ)
    (hpole : 1 < max ‖(Bq : C7)‖ ‖(Cq : C7)‖)
    (hD0 : hessDet ((tq : C7) * ((zq : C7) ^ 2 + (εq : C7))) (1 + (tq : C7) * (zq : C7))
      (tq : C7) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hlam : lam ((tq : C7) * ((zq : C7) ^ 2 + (εq : C7))) (1 + (tq : C7) * (zq : C7)) (tq : C7)
      (Bq : C7) (Cq : C7) (x / (1 - x)) (y / (1 - y)) 1 = (rq : C7))
    (hw : ‖x / (1 - x) - (zq : C7)‖ < 1) : ‖x / (1 - x) - (zq : C7)‖ ^ 2 ≤ 7⁻¹ := by
  by_contra hcon
  have hw2 : 7⁻¹ < ‖x / (1 - x) - (zq : C7)‖ ^ 2 := not_le.mp hcon
  obtain ⟨h, n0, hρ, hεq, vε, hs⟩ := depth D hε hw hw2
  have h1x : 1 - x ≠ 0 := Val7.ne_zero_of_unit D.u1x
  have h1y : 1 - y ≠ 0 := Val7.ne_zero_of_unit D.u1y
  have ht0 : (tq : C7) ≠ 0 := Val7.rat_ne_zero D.ht0
  -- the letters
  obtain ⟨X, hXd⟩ : ∃ X : C7, X = x / (1 - x) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : C7, Y = y / (1 - y) := ⟨_, rfl⟩
  rw [← hXd] at hρ hw hw2 hD0 hlam
  rw [← hYd] at hD0 hlam
  obtain ⟨wv, hwv⟩ : ∃ wv : C7, wv = X - (zq : C7) := ⟨_, rfl⟩
  rw [← hwv] at hρ hw hw2
  have eX : wv + (zq : C7) = X := by
    rw [hwv]
    ring
  rw [← eX] at hD0 hlam
  have hX' : X * (1 - x) = x := by
    rw [hXd]
    exact div_mul_cancel₀ x h1x
  have hY' : Y * (1 - y) = y := by
    rw [hYd]
    exact div_mul_cancel₀ y h1y
  have uX : ‖wv + (zq : C7)‖ = 1 := by
    rw [eX, hXd, norm_div, D.ux, D.u1x, div_one]
  have hw0 : wv ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw2
    norm_num at hw2
  -- `S = (XY - 1)/t`
  obtain ⟨S, hSd⟩ : ∃ S : C7, S = (X * Y - 1) / (tq : C7) := ⟨_, rfl⟩
  have eS : S * (tq : C7) = X * Y - 1 := by
    rw [hSd]
    exact div_mul_cancel₀ _ ht0
  have eXY : (X * Y - 1) * ((1 - x) * (1 - y)) = x + y - 1 := by
    linear_combination (Y * (1 - y)) * hX' + x * hY'
  have nSt : ‖S * (tq : C7)‖ = ‖x + y - 1‖ := by
    rw [eS, ← eXY, norm_mul, norm_mul, D.u1x, D.u1y, mul_one, mul_one]
  have hSt0 : S * (tq : C7) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at nSt
    exact D.hσ0 (norm_eq_zero.mp nSt.symm)
  have hS0 : S ≠ 0 := left_ne_zero_of_mul hSt0
  have vSt : Val7.val S + Val7.val (tq : C7) = Val7.val (x + y - 1) := by
    rw [← Val7.val_mul hS0 ht0]
    exact Val7.val_eq_of_norm_eq nSt
  have vS : Val7.val S = (n0 : ℝ) - (h : ℝ) - 5 / 12 - 1 / (12 * (7 : ℝ) ^ h) := by
    linarith
  have hs0 : 0 < Val7.val S := by
    have hlt := (Val7.val_lt_val ht0 D.hσ0).mpr D.hσ
    linarith
  have hY : (wv + (zq : C7)) * Y = 1 + (tq : C7) * S := by
    rw [eX]
    linear_combination (-1 : C7) * eS
  have K : Ctx (zq : C7) (tq : C7) (εq : C7) wv S Y (Bq : C7) (Cq : C7) (rq : C7) h n0 :=
    { uz := D.uz
      uz1 := D.uz1
      uX := uX
      ht0 := ht0
      nt := Val7.rat_small D.ht
      hε0 := Val7.rat_ne_zero hεq
      vε := vε
      hw0 := hw0
      vw := hρ
      hS0 := hS0
      vS := vS
      hs0 := hs0
      hY := hY
      hD := hD0
      hlam := hlam }
  -- the scale of the shifts
  rcases le_or_lt ‖(Bq : C7)‖ ‖(Cq : C7)‖ with hBC | hBC
  · -- `q = 1/C`, `V = 1`, `U = B/C`
    rw [max_eq_right hBC] at hpole
    have hCq : Cq ≠ 0 := by
      intro h0
      rw [h0, Rat.cast_zero, norm_zero] at hpole
      norm_num at hpole
    have hC0 : (Cq : C7) ≠ 0 := Val7.rat_ne_zero hCq
    have hCpos : 0 < ‖(Cq : C7)‖ := norm_pos_iff.mpr hC0
    have hq0' : Cq⁻¹ ≠ 0 := inv_ne_zero hCq
    have hq0 : ((Cq⁻¹ : ℚ) : C7) ≠ 0 := Val7.rat_ne_zero hq0'
    have eq : ((Cq⁻¹ : ℚ) : C7) = (Cq : C7)⁻¹ := Rat.cast_inv Cq
    have nq : ‖((Cq⁻¹ : ℚ) : C7)‖ < 1 := by
      rw [eq, norm_inv]
      exact inv_lt_one_of_one_lt₀ hpole
    have hq7 : ‖((Cq⁻¹ : ℚ) : C7)‖ ≤ 7⁻¹ := Val7.rat_small nq
    have hV : (1 : C7) = ((Cq⁻¹ : ℚ) : C7) * (Cq : C7) := by
      rw [eq, inv_mul_cancel₀ hC0]
    have eU : (((Cq⁻¹ * Bq : ℚ)) : C7) = ((Cq⁻¹ : ℚ) : C7) * (Bq : C7) := Rat.cast_mul _ _
    have nU : ‖(((Cq⁻¹ * Bq : ℚ)) : C7)‖ ≤ 1 := by
      rw [eU, eq, norm_mul, norm_inv, inv_mul_le_iff₀ hCpos, mul_one]
      exact hBC
    by_cases hu : ‖(((Cq⁻¹ * Bq : ℚ)) : C7) - (zq : C7)‖ = 1
    · -- case 1
      have hUV : ‖(((Cq⁻¹ * Bq : ℚ)) : C7) - (zq : C7) * 1‖ = 1 := by
        rw [mul_one]
        exact hu
      have hRr : ((Cq⁻¹ : ℚ) : C7) ^ 2 * (tq : C7) * (rq : C7) =
          (((Cq⁻¹ ^ 2 * tq * rq : ℚ)) : C7) := by
        first | (push_cast; ring) | push_cast
      exact K.case1 hq0 hq7 nU (le_of_eq norm_one) hUV eU hV _ hRr
    · -- case 2
      have eη : (((Cq⁻¹ * Bq - zq : ℚ)) : C7) = (((Cq⁻¹ * Bq : ℚ)) : C7) - (zq : C7) :=
        Rat.cast_sub _ _
      have nη1 : ‖(((Cq⁻¹ * Bq - zq : ℚ)) : C7)‖ < 1 := by
        rw [eη]
        exact lt_of_le_of_ne (i_sub nU D.uz.le) hu
      have hη7 : ‖(((Cq⁻¹ * Bq - zq : ℚ)) : C7)‖ ≤ 7⁻¹ := Val7.rat_small nη1
      have hU : (zq : C7) + (((Cq⁻¹ * Bq - zq : ℚ)) : C7) =
          ((Cq⁻¹ : ℚ) : C7) * (Bq : C7) := by
        rw [eη, eU]
        ring
      obtain ⟨κ, hκ⟩ := Val7.val_rat hq0'
      have hηint : (((Cq⁻¹ * Bq - zq : ℚ)) : C7) ≠ 0 →
          ∃ j : ℤ, Val7.val (((Cq⁻¹ * Bq - zq : ℚ)) : C7) = (j : ℝ) := by
        intro hne
        have hne' : Cq⁻¹ * Bq - zq ≠ 0 := by
          intro h0
          apply hne
          rw [h0, Rat.cast_zero]
        exact Val7.val_rat hne'
      have hT : 2 * (((Cq⁻¹ : ℚ) : C7) ^ 2 * (tq : C7) * (rq : C7)) - 1 =
          (((2 * (Cq⁻¹ ^ 2 * tq * rq) - 1 : ℚ)) : C7) := by
        first | (push_cast; ring) | push_cast
      exact K.case2 hq0 hq7 hη7 hU hV κ hκ hηint _ hT
  · -- `q = 1/B`, `U = 1`, `V = C/B`
    rw [max_eq_left hBC.le] at hpole
    have hBq : Bq ≠ 0 := by
      intro h0
      rw [h0, Rat.cast_zero, norm_zero] at hpole
      norm_num at hpole
    have hB0 : (Bq : C7) ≠ 0 := Val7.rat_ne_zero hBq
    have hBpos : 0 < ‖(Bq : C7)‖ := norm_pos_iff.mpr hB0
    have hq0' : Bq⁻¹ ≠ 0 := inv_ne_zero hBq
    have hq0 : ((Bq⁻¹ : ℚ) : C7) ≠ 0 := Val7.rat_ne_zero hq0'
    have eq : ((Bq⁻¹ : ℚ) : C7) = (Bq : C7)⁻¹ := Rat.cast_inv Bq
    have nq : ‖((Bq⁻¹ : ℚ) : C7)‖ < 1 := by
      rw [eq, norm_inv]
      exact inv_lt_one_of_one_lt₀ hpole
    have hq7 : ‖((Bq⁻¹ : ℚ) : C7)‖ ≤ 7⁻¹ := Val7.rat_small nq
    have hU : (1 : C7) = ((Bq⁻¹ : ℚ) : C7) * (Bq : C7) := by
      rw [eq, inv_mul_cancel₀ hB0]
    have nV : ‖((Bq⁻¹ : ℚ) : C7) * (Cq : C7)‖ < 1 := by
      rw [eq, norm_mul, norm_inv, inv_mul_lt_iff₀ hBpos, mul_one]
      exact hBC
    have nzV : ‖(zq : C7) * (((Bq⁻¹ : ℚ) : C7) * (Cq : C7))‖ < 1 := by
      rw [norm_mul, D.uz, one_mul]
      exact nV
    have hUV : ‖(1 : C7) - (zq : C7) * (((Bq⁻¹ : ℚ) : C7) * (Cq : C7))‖ = 1 := by
      refine norm_eq_one_of_norm_sub_one_lt ?_
      have e1 : (1 : C7) - (zq : C7) * (((Bq⁻¹ : ℚ) : C7) * (Cq : C7)) - 1 =
          -((zq : C7) * (((Bq⁻¹ : ℚ) : C7) * (Cq : C7))) := by ring
      rw [e1, norm_neg]
      exact nzV
    have hRr : ((Bq⁻¹ : ℚ) : C7) ^ 2 * (tq : C7) * (rq : C7) =
        (((Bq⁻¹ ^ 2 * tq * rq : ℚ)) : C7) := by
      first | (push_cast; ring) | push_cast
    exact K.case1 hq0 hq7 (le_of_eq norm_one) nV.le hUV hU rfl _ hRr

end NahmDR.End24
