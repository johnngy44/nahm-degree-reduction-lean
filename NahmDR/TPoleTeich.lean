import NahmDR.Val7

/-!
# Unit places of the τ-pole chart: the two letters are close to roots of unity (Lemma 11.15 (b))

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.25,
Lemma 11.15 (b). At a place where the four letters `x, 1 - x, y, 1 - y` are units, the signed
Nahm equations of the canonical matrix `(1, -h; -h, τ)`, `v₇(h) = s > 0`, `v₇(τ) = -T < 0`, read

`X^{2N} = y^{2M}`, `M = 7ˢ M₀`, and `y^{2nN} = ((1 - y)^{2Nd'} x^{2Md'})^{7ᵀ}`, `d = 7ᵀ d'`.

Let `q = 7ᶠ` be such that the residues of `X` and `y` are fixed by `u ↦ u^q`, and `Q = q - 1`.
Then `X^Q` and `y^Q` are principal units, and

`‖y^Q - 1‖ ≤ 7^{-(T+1)}`, `‖X^Q - 1‖ ≤ 7^{-(s+T+1)}` (`teich_congr`).

The paper derives this from the fact that the place is unramified. Here it follows from the two
equations alone: a seventh power moves a principal unit strictly closer to `1` (`pow7_lt`), by a
factor `7` once it is within `1/7` (`pow7_small`); and `(1 + z)^q ≡ 1 + z^q` modulo `7`
(`frob_mod7`), so the principal units of `1 - y` and of `x` are as close to `1` as those of `y`
and `X`, up to `1/7` (`norm_one_add_pow`). The second equation then says that the distance `e`
of `y^Q` to `1` is at most the distance of a `7ᵀ`-th power of a unit at distance
`≤ max(1/7, e)`, which forces `e ≤ 7^{-(T+1)}`.

Consequence (`curve_congr`): if `X ≡ -y` (the curve `X_I + Y_I + 1 = 0` of the inverse chart),
then `‖X + y‖ ≤ 7^{-(T+1)}`.
-/

set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra NahmDR.Val7

open NahmDR.Cubic22 (i_add i_mul i_pow i_one n3)

namespace NahmDR.TPoleTeich

/-! ## Seventh powers of principal units -/

/-- `‖u⁷ - 1‖ ≤ max(‖u - 1‖⁷, ‖u - 1‖/7)`. -/
theorem norm_pow7_sub_one_le {u : C7} (h : ‖u - 1‖ ≤ 1) :
    ‖u ^ 7 - 1‖ ≤ max (‖u - 1‖ ^ 7) (7⁻¹ * ‖u - 1‖) := by
  obtain ⟨δ, hδ⟩ : ∃ δ : C7, δ = u - 1 := ⟨_, rfl⟩
  have hu : u = 1 + δ := by
    rw [hδ]
    ring
  rw [← hδ] at h ⊢
  have hc : ‖3 + 5 * δ + 5 * δ ^ 2 + 3 * δ ^ 3 + δ ^ 4‖ ≤ 1 :=
    i_add (i_add (i_add (i_add n3 (i_mul n5 h)) (i_mul n5 (i_pow h 2)))
      (i_mul n3 (i_pow h 3))) (i_pow h 4)
  have hG : ‖1 + δ * (3 + 5 * δ + 5 * δ ^ 2 + 3 * δ ^ 3 + δ ^ 4)‖ ≤ 1 :=
    i_add i_one (i_mul h hc)
  rw [hu, pow7_split δ]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (le_trans ?_ (le_max_left _ _)) (le_trans ?_ (le_max_right _ _)))
  · exact (norm_pow δ 7).le
  · rw [norm_mul, norm_mul, C7.norm_seven]
    exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (norm_nonneg _)) hG

/-- Within `1/7` of `1`, a seventh power gains a factor `7`. -/
theorem pow7_small {u : C7} {t : ℝ} (ht : t ≤ 7⁻¹) (h : ‖u - 1‖ ≤ t) :
    ‖u ^ 7 - 1‖ ≤ 7⁻¹ * t := by
  have h0 : 0 ≤ ‖u - 1‖ := norm_nonneg _
  have h7 : ‖u - 1‖ ≤ 7⁻¹ := h.trans ht
  have h1 : ‖u - 1‖ ≤ 1 := h7.trans (by norm_num)
  have h6 : ‖u - 1‖ ^ 6 ≤ 7⁻¹ := by
    calc ‖u - 1‖ ^ 6 ≤ (7⁻¹ : ℝ) ^ 6 := pow_le_pow_left₀ h0 h7 6
      _ ≤ 7⁻¹ := by norm_num
  have e7 : ‖u - 1‖ ^ 7 ≤ 7⁻¹ * ‖u - 1‖ := by
    calc ‖u - 1‖ ^ 7 = ‖u - 1‖ ^ 6 * ‖u - 1‖ := by ring
      _ ≤ 7⁻¹ * ‖u - 1‖ := mul_le_mul_of_nonneg_right h6 h0
  exact ((norm_pow7_sub_one_le h1).trans (max_le e7 le_rfl)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))

/-- `‖u - 1‖ ≤ 7^{-k}`, `k ≥ 1`, gives `‖u^{7ʲ} - 1‖ ≤ 7^{-(k+j)}`. -/
theorem iter7_le {u : C7} {k : ℕ} (hk : 1 ≤ k) (h : ‖u - 1‖ ≤ (7⁻¹ : ℝ) ^ k) :
    ∀ j : ℕ, ‖u ^ 7 ^ j - 1‖ ≤ (7⁻¹ : ℝ) ^ (k + j) := by
  intro j
  induction j with
  | zero =>
    rw [pow_zero, pow_one, add_zero]
    exact h
  | succ j ih =>
    have ht : (7⁻¹ : ℝ) ^ (k + j) ≤ 7⁻¹ :=
      pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 := pow7_small ht ih
    have e : (7⁻¹ : ℝ) ^ (k + (j + 1)) = 7⁻¹ * (7⁻¹ : ℝ) ^ (k + j) := by
      rw [← add_assoc, pow_succ']
    rw [pow_seven_succ, e]
    exact h2

/-- A seventh power moves a principal unit `u ≠ 1` strictly closer to `1`. -/
theorem pow7_lt {u : C7} (h0 : u ≠ 1) (h1 : ‖u - 1‖ < 1) : ‖u ^ 7 - 1‖ < ‖u - 1‖ := by
  have hpos : 0 < ‖u - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
  have h6 : ‖u - 1‖ ^ 6 < 1 := pow_lt_one₀ (norm_nonneg _) h1 (by norm_num)
  refine (norm_pow7_sub_one_le h1.le).trans_lt (max_lt ?_ ?_)
  · calc ‖u - 1‖ ^ 7 = ‖u - 1‖ * ‖u - 1‖ ^ 6 := by ring
      _ < ‖u - 1‖ * 1 := mul_lt_mul_of_pos_left h6 hpos
      _ = ‖u - 1‖ := mul_one _
  · calc 7⁻¹ * ‖u - 1‖ < 1 * ‖u - 1‖ := mul_lt_mul_of_pos_right (by norm_num) hpos
      _ = ‖u - 1‖ := one_mul _

/-- The same for a `7ʲ`-th power, `j ≥ 1`. -/
theorem iter7_lt {u : C7} (h0 : u ≠ 1) (h1 : ‖u - 1‖ < 1) {j : ℕ} (hj : 1 ≤ j) :
    ‖u ^ 7 ^ j - 1‖ < ‖u - 1‖ := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
  have h7 := pow7_lt h0 h1
  have e : u ^ 7 ^ (i + 1) = (u ^ 7) ^ 7 ^ i := by rw [pow_succ' (7 : ℕ) i, pow_mul]
  rw [e]
  exact (norm_pow_sub_one_le (h7.trans h1) (7 ^ i)).trans_lt h7

/-- A power prime to `7` of a principal unit keeps the distance to `1`. -/
theorem norm_pow_unit {u : C7} (h1 : ‖u - 1‖ < 1) {N : ℕ} (hN : ‖(N : C7)‖ = 1) :
    ‖u ^ N - 1‖ = ‖u - 1‖ := by
  have hNz : ‖(((N : ℕ) : ℤ) : C7)‖ = 1 := by
    rw [Int.cast_natCast]
    exact hN
  have h := zpow_unit (δ := u - 1) h1 hNz
  have e : (1 : C7) + (u - 1) = u := by ring
  rw [e, zpow_natCast] at h
  exact h

/-- The same for an integer exponent. -/
theorem norm_zpow_unit {u : C7} (h1 : ‖u - 1‖ < 1) {k : ℤ} (hk : ‖(k : C7)‖ = 1) :
    ‖u ^ k - 1‖ = ‖u - 1‖ := by
  have h := zpow_unit (δ := u - 1) h1 hk
  have e : (1 : C7) + (u - 1) = u := by ring
  rw [e] at h
  exact h

/-! ## The Frobenius congruence -/

/-- `(1 + z)^{7ᶠ} ≡ 1 + z^{7ᶠ}` modulo `7`. -/
theorem frob_mod7 {z : C7} (hz : ‖z‖ ≤ 1) :
    ∀ f : ℕ, ‖(1 + z) ^ 7 ^ f - (1 + z ^ 7 ^ f)‖ ≤ 7⁻¹ := by
  intro f
  induction f with
  | zero =>
    rw [pow_zero, pow_one, pow_one, sub_self, norm_zero]
    norm_num
  | succ f ih =>
    obtain ⟨A, hA⟩ : ∃ A : C7, A = (1 + z) ^ 7 ^ f := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : C7, w = z ^ 7 ^ f := ⟨_, rfl⟩
    have nA : ‖A‖ ≤ 1 := by
      rw [hA]
      exact i_pow (i_add i_one hz) _
    have nw : ‖w‖ ≤ 1 := by
      rw [hw]
      exact i_pow hz _
    have nB : ‖1 + w‖ ≤ 1 := i_add i_one nw
    rw [← hA, ← hw] at ih
    obtain ⟨S, hS⟩ : ∃ S : C7, S = A ^ 6 + A ^ 5 * (1 + w) + A ^ 4 * (1 + w) ^ 2 +
        A ^ 3 * (1 + w) ^ 3 + A ^ 2 * (1 + w) ^ 4 + A * (1 + w) ^ 5 + (1 + w) ^ 6 := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G : C7, G = w * (1 + w * (3 + 5 * w + 5 * w ^ 2 + 3 * w ^ 3 + w ^ 4)) :=
      ⟨_, rfl⟩
    have nS : ‖S‖ ≤ 1 := by
      rw [hS]
      exact i_add (i_add (i_add (i_add (i_add (i_add (i_pow nA 6) (i_mul (i_pow nA 5) nB))
        (i_mul (i_pow nA 4) (i_pow nB 2))) (i_mul (i_pow nA 3) (i_pow nB 3)))
        (i_mul (i_pow nA 2) (i_pow nB 4))) (i_mul nA (i_pow nB 5))) (i_pow nB 6)
    have nG : ‖G‖ ≤ 1 := by
      rw [hG]
      exact i_mul nw (i_add i_one (i_mul nw (i_add (i_add (i_add (i_add n3 (i_mul n5 nw))
        (i_mul n5 (i_pow nw 2))) (i_mul n3 (i_pow nw 3))) (i_pow nw 4))))
    have e : (1 + z) ^ 7 ^ (f + 1) - (1 + z ^ 7 ^ (f + 1)) = (A - (1 + w)) * S + 7 * G := by
      rw [hS, hG, pow_seven_succ, pow_seven_succ, ← hA, ← hw]
      ring
    rw [e]
    refine nle_add ?_ (norm_seven_mul_le G nG)
    rw [norm_mul]
    calc ‖A - (1 + w)‖ * ‖S‖ ≤ 7⁻¹ * 1 := mul_le_mul ih nS (norm_nonneg _) (by norm_num)
      _ = 7⁻¹ := mul_one _

/-- The principal unit of `1 + z` is as close to `1` as that of `z`, up to `1/7`. -/
theorem norm_one_add_pow {z : C7} (hz : ‖z‖ = 1) (h1z : ‖1 + z‖ = 1) {f Q : ℕ}
    (hQ : 7 ^ f = Q + 1) : ‖(1 + z) ^ Q - 1‖ ≤ max 7⁻¹ ‖z ^ Q - 1‖ := by
  have hc := frob_mod7 hz.le f
  rw [hQ] at hc
  have e : ((1 + z) ^ Q - 1) * (1 + z) =
      ((1 + z) ^ (Q + 1) - (1 + z ^ (Q + 1))) + z * (z ^ Q - 1) := by ring
  have h2 : ‖((1 + z) ^ Q - 1) * (1 + z)‖ ≤ max 7⁻¹ ‖z ^ Q - 1‖ := by
    rw [e]
    have hzz : ‖z * (z ^ Q - 1)‖ = ‖z ^ Q - 1‖ := by rw [norm_mul, hz, one_mul]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hc.trans (le_max_left _ _)) (hzz.le.trans (le_max_right _ _)))
  rwa [norm_mul, h1z, mul_one] at h2

/-- `7ᶠ - 1` is even. -/
theorem even_of_pow {f Q : ℕ} (hQ : 7 ^ f = Q + 1) : Even Q := by
  have h2 : 7 ^ f % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 7 ^ f := ⟨_, rfl⟩
  rw [← hA] at h2 hQ
  rw [Nat.even_iff]
  omega

/-! ## Lemma 11.15 (b) -/

set_option maxHeartbeats 1000000 in
/-- **Lemma 11.15 (b).** At a place where the four letters are units, the principal units of
`y` and `X` satisfy `‖y^Q - 1‖ ≤ 7^{-(T+1)}` and `‖X^Q - 1‖ ≤ 7^{-(s+T+1)}`. -/
theorem teich_congr {s T M0 N M d d' Q f : ℕ} {n : ℤ} (hs : 1 ≤ s) (hT : 1 ≤ T)
    (hN : ‖(N : C7)‖ = 1) (hn : ‖(n : C7)‖ = 1) (hM : M = 7 ^ s * M0) (hd : d = 7 ^ T * d')
    (hQ : 7 ^ f = Q + 1) {x y X : C7} (hx : ‖x‖ = 1) (h1x : ‖1 - x‖ = 1) (hy : ‖y‖ = 1)
    (h1y : ‖1 - y‖ = 1) (hXx : X * (1 - x) = x)
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (pX : ‖X ^ Q - 1‖ < 1) (py : ‖y ^ Q - 1‖ < 1) :
    ‖y ^ Q - 1‖ ≤ (7⁻¹ : ℝ) ^ (T + 1) ∧ ‖X ^ Q - 1‖ ≤ (7⁻¹ : ℝ) ^ (s + T + 1) := by
  -- the exponents prime to `7`
  have h2N : ‖((2 * N : ℕ) : C7)‖ = 1 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, norm_mul, C7.norm_two, hN, one_mul]
  have h2nN : ‖((2 * n * N : ℤ) : C7)‖ = 1 := by
    rw [Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, norm_mul, norm_mul,
      C7.norm_two, hn, hN, one_mul, one_mul]
  -- the letters
  have hX1x : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have hxX : x * (1 + X) = X := by linear_combination (-1 : C7) * hXx
  have hXn : ‖X‖ = 1 := by
    have e := congrArg norm hXx
    rwa [norm_mul, h1x, mul_one, hx] at e
  have h1Xn : ‖1 + X‖ = 1 := by
    have e := congrArg norm hX1x
    rwa [norm_mul, h1x, mul_one, norm_one] at e
  have h1x0 : (1 : C7) - x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h1x
    exact zero_ne_one h1x
  have hEven : Even Q := even_of_pow hQ
  -- the principal units of `1 + X`, `1 - y`, `x`
  have hX1 : ‖(1 + X) ^ Q - 1‖ ≤ max 7⁻¹ ‖X ^ Q - 1‖ := norm_one_add_pow hXn h1Xn hQ
  have hy1 : ‖(1 - y) ^ Q - 1‖ ≤ max 7⁻¹ ‖y ^ Q - 1‖ := by
    have hny : ‖-y‖ = 1 := by
      rw [norm_neg]
      exact hy
    have hn1y : ‖1 + -y‖ = 1 := by
      rw [← sub_eq_add_neg]
      exact h1y
    have h := norm_one_add_pow hny hn1y hQ
    rwa [← sub_eq_add_neg, hEven.neg_pow] at h
  have nu1X : ‖(1 + X) ^ Q‖ = 1 := by rw [norm_pow, h1Xn, one_pow]
  have hmul : x ^ Q * (1 + X) ^ Q = X ^ Q := by rw [← mul_pow, hxX]
  have hx1 : ‖x ^ Q - 1‖ ≤ max 7⁻¹ ‖X ^ Q - 1‖ := by
    have e : (x ^ Q - 1) * (1 + X) ^ Q = (X ^ Q - 1) + -((1 + X) ^ Q - 1) := by
      linear_combination hmul
    have h2 : ‖(x ^ Q - 1) * (1 + X) ^ Q‖ ≤ max 7⁻¹ ‖X ^ Q - 1‖ := by
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_max_right _ _) ?_)
      rw [norm_neg]
      exact hX1
    rwa [norm_mul, nu1X, mul_one] at h2
  -- the first equation
  have hXy : X ^ (2 * N) = y ^ (2 * M) := by
    have h1 : X ^ (2 * N) * (1 - x) ^ (2 * N) = y ^ (2 * M) * (1 - x) ^ (2 * N) := by
      rw [← mul_pow, hXx, ← E1, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero _ h1x0) h1
  have hpowX : (X ^ Q) ^ (2 * N) = ((y ^ Q) ^ (2 * M0)) ^ 7 ^ s := by
    have e2 : 2 * M = 2 * M0 * 7 ^ s := by
      rw [hM]
      ring
    calc (X ^ Q) ^ (2 * N) = (X ^ (2 * N)) ^ Q := pow_right_comm X Q (2 * N)
      _ = (y ^ (2 * M)) ^ Q := by rw [hXy]
      _ = (y ^ Q) ^ (2 * M) := pow_right_comm y (2 * M) Q
      _ = (y ^ Q) ^ (2 * M0 * 7 ^ s) := by rw [e2]
      _ = ((y ^ Q) ^ (2 * M0)) ^ 7 ^ s := pow_mul _ _ _
  -- the second equation
  have hE2 : (((1 - y) ^ Q) ^ (2 * N * d') * (x ^ Q) ^ (2 * M * d')) ^ 7 ^ T =
      (y ^ Q) ^ (2 * n * N) := by
    have e3 : 2 * N * d = 2 * N * d' * 7 ^ T := by
      rw [hd]
      ring
    have e4 : 2 * M * d = 2 * M * d' * 7 ^ T := by
      rw [hd]
      ring
    have hl : ((1 - y) ^ (2 * N * d) * x ^ (2 * M * d)) ^ Q =
        (((1 - y) ^ Q) ^ (2 * N * d') * (x ^ Q) ^ (2 * M * d')) ^ 7 ^ T := by
      calc ((1 - y) ^ (2 * N * d) * x ^ (2 * M * d)) ^ Q
          = ((1 - y) ^ (2 * N * d)) ^ Q * (x ^ (2 * M * d)) ^ Q := mul_pow _ _ _
        _ = ((1 - y) ^ Q) ^ (2 * N * d) * (x ^ Q) ^ (2 * M * d) := by
            rw [pow_right_comm (1 - y) (2 * N * d) Q, pow_right_comm x (2 * M * d) Q]
        _ = ((1 - y) ^ Q) ^ (2 * N * d' * 7 ^ T) * (x ^ Q) ^ (2 * M * d' * 7 ^ T) := by
            rw [e3, e4]
        _ = (((1 - y) ^ Q) ^ (2 * N * d')) ^ 7 ^ T * ((x ^ Q) ^ (2 * M * d')) ^ 7 ^ T := by
            rw [pow_mul ((1 - y) ^ Q) (2 * N * d') (7 ^ T), pow_mul (x ^ Q) (2 * M * d') (7 ^ T)]
        _ = (((1 - y) ^ Q) ^ (2 * N * d') * (x ^ Q) ^ (2 * M * d')) ^ 7 ^ T :=
            (mul_pow _ _ _).symm
    have hr : (y ^ (2 * n * N)) ^ Q = (y ^ Q) ^ (2 * n * N) := by
      rw [← zpow_natCast (y ^ (2 * n * N)) Q, ← zpow_natCast y Q, ← zpow_mul, ← zpow_mul,
        mul_comm (2 * n * (N : ℤ)) (Q : ℤ)]
    rw [← hl, E2, hr]
  -- `X^Q` is at least as close to `1` as `y^Q`
  have hp2 : ‖(y ^ Q) ^ (2 * M0) - 1‖ ≤ ‖y ^ Q - 1‖ := norm_pow_sub_one_le py _
  have hXeq : ‖X ^ Q - 1‖ = ‖((y ^ Q) ^ (2 * M0)) ^ 7 ^ s - 1‖ := by
    rw [← hpowX]
    exact (norm_pow_unit pX h2N).symm
  have hXle : ‖X ^ Q - 1‖ ≤ ‖y ^ Q - 1‖ := by
    rw [hXeq]
    exact (norm_pow_sub_one_le (hp2.trans_lt py) _).trans hp2
  -- the unit under the `7ᵀ`-th power
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max 7⁻¹ ‖y ^ Q - 1‖ := ⟨_, rfl⟩
  have hm1 : m < 1 := by
    rw [hm]
    exact max_lt (by norm_num) py
  have hu1y : ‖(1 - y) ^ Q - 1‖ ≤ m := by
    rw [hm]
    exact hy1
  have hux : ‖x ^ Q - 1‖ ≤ m := by
    rw [hm]
    exact hx1.trans (max_le (le_max_left _ _) (hXle.trans (le_max_right _ _)))
  obtain ⟨a, ha⟩ : ∃ a : C7, a = ((1 - y) ^ Q) ^ (2 * N * d') := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : C7, b = (x ^ Q) ^ (2 * M * d') := ⟨_, rfl⟩
  have na1 : ‖a - 1‖ ≤ m := by
    rw [ha]
    exact (norm_pow_sub_one_le (hu1y.trans_lt hm1) _).trans hu1y
  have nb1 : ‖b - 1‖ ≤ m := by
    rw [hb]
    exact (norm_pow_sub_one_le (hux.trans_lt hm1) _).trans hux
  have na : ‖a‖ = 1 := norm_eq_one_of_norm_sub_one_lt (na1.trans_lt hm1)
  have nw : ‖a * b - 1‖ ≤ m := by
    have e : a * b - 1 = a * (b - 1) + (a - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ na1)
    rw [norm_mul, na, one_mul]
    exact nb1
  rw [← ha, ← hb] at hE2
  have hey : ‖y ^ Q - 1‖ = ‖(a * b) ^ 7 ^ T - 1‖ := by
    rw [hE2]
    exact (norm_zpow_unit py h2nN).symm
  -- the distance of `y^Q` to `1`
  have hey1 : ‖y ^ Q - 1‖ ≤ (7⁻¹ : ℝ) ^ (T + 1) := by
    rcases le_or_gt ‖y ^ Q - 1‖ 7⁻¹ with hle | hgt
    · have hw7 : ‖a * b - 1‖ ≤ (7⁻¹ : ℝ) ^ 1 := by
        rw [pow_one]
        refine nw.trans ?_
        rw [hm]
        exact max_le le_rfl hle
      have h := iter7_le le_rfl hw7 T
      rw [hey, add_comm T 1]
      exact h
    · exfalso
      have hmy : m = ‖y ^ Q - 1‖ := by
        rw [hm]
        exact max_eq_right hgt.le
      have hw1 : ‖a * b - 1‖ < 1 := nw.trans_lt hm1
      have hne : a * b ≠ 1 := by
        intro h1
        have hey' := hey
        rw [h1, one_pow, sub_self, norm_zero] at hey'
        rw [hey'] at hgt
        norm_num at hgt
      have h := iter7_lt hne hw1 hT
      rw [← hey] at h
      have h2 : ‖a * b - 1‖ ≤ ‖y ^ Q - 1‖ := by
        rw [← hmy]
        exact nw
      exact absurd (h.trans_le h2) (lt_irrefl _)
  refine ⟨hey1, ?_⟩
  have hp3 : ‖(y ^ Q) ^ (2 * M0) - 1‖ ≤ (7⁻¹ : ℝ) ^ (T + 1) := hp2.trans hey1
  have h := iter7_le (by omega : 1 ≤ T + 1) hp3 s
  have e5 : s + T + 1 = T + 1 + s := by omega
  rw [hXeq, e5]
  exact h

/-! ## The curve `X = -y` -/

set_option maxHeartbeats 1000000 in
/-- **On the curve.** If moreover `X ≡ -y`, then `‖X + y‖ ≤ 7^{-(T+1)}`. -/
theorem curve_congr {s T M0 N M d d' Q f : ℕ} {n : ℤ} (hs : 1 ≤ s) (hT : 1 ≤ T) (hf : 1 ≤ f)
    (hN : ‖(N : C7)‖ = 1) (hn : ‖(n : C7)‖ = 1) (hM : M = 7 ^ s * M0) (hd : d = 7 ^ T * d')
    (hQ : 7 ^ f = Q + 1) {x y X : C7} (hx : ‖x‖ = 1) (h1x : ‖1 - x‖ = 1) (hy : ‖y‖ = 1)
    (h1y : ‖1 - y‖ = 1) (hXx : X * (1 - x) = x)
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (pX : ‖X ^ Q - 1‖ < 1) (py : ‖y ^ Q - 1‖ < 1) (hres : ‖X + y‖ < 1) :
    ‖X + y‖ ≤ (7⁻¹ : ℝ) ^ (T + 1) := by
  obtain ⟨hyQ, hXQ⟩ := teich_congr hs hT hN hn hM hd hQ hx h1x hy h1y hXx E1 E2 pX py
  have hXQ' : ‖X ^ Q - 1‖ ≤ (7⁻¹ : ℝ) ^ (T + 1) :=
    hXQ.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hy
    exact zero_ne_one hy
  have hEven : Even Q := even_of_pow hQ
  -- `Q = 7ᶠ - 1` is prime to `7`
  have hQn : ‖(Q : C7)‖ = 1 := by
    have h1 := congrArg (fun k : ℕ => (k : C7)) hQ
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h1
    have hQc : (Q : C7) = -1 + (7 : C7) ^ f := by linear_combination -h1
    have h7f : ‖(7 : C7) ^ f‖ < ‖(-1 : C7)‖ := by
      rw [norm_neg, norm_one, norm_pow, C7.norm_seven]
      exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    rw [hQc, nadd_of_lt h7f, norm_neg, norm_one]
  -- the principal unit `u = -X/y`
  obtain ⟨u, hu⟩ : ∃ u : C7, u = -X * y⁻¹ := ⟨_, rfl⟩
  have huy : u * y = -X := by
    rw [hu, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
  have e1 : (u - 1) * y = -(X + y) := by linear_combination huy
  have hu1 : ‖u - 1‖ = ‖X + y‖ := by
    have e := congrArg norm e1
    rwa [norm_mul, hy, mul_one, norm_neg] at e
  have hmul : u ^ Q * y ^ Q = X ^ Q := by rw [← mul_pow, huy, hEven.neg_pow]
  have nyQ : ‖y ^ Q‖ = 1 := by rw [norm_pow, hy, one_pow]
  have huQ : ‖u ^ Q - 1‖ ≤ (7⁻¹ : ℝ) ^ (T + 1) := by
    have e : (u ^ Q - 1) * y ^ Q = (X ^ Q - 1) + -(y ^ Q - 1) := by linear_combination hmul
    have h2 : ‖(u ^ Q - 1) * y ^ Q‖ ≤ (7⁻¹ : ℝ) ^ (T + 1) := by
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hXQ' ?_)
      rw [norm_neg]
      exact hyQ
    rwa [norm_mul, nyQ, mul_one] at h2
  have hu1' : ‖u - 1‖ < 1 := by
    rw [hu1]
    exact hres
  rw [← hu1, ← norm_pow_unit hu1' hQn]
  exact huQ

end NahmDR.TPoleTeich
