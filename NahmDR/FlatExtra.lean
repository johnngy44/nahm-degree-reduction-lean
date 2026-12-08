import NahmDR.USubst

/-!
# The flat locus is approached slowly: `‖xy - 1‖ < ‖τ + 2h‖`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), the curve class
`(0, 1, 0)` of the unit part. At a unit place of the class the residue point lies on the flat
curve `X + Y + 1 = 0`, i.e. `xy ≡ 1`. The Nahm equations

  `(1 - x)^{2N} y^{2M} = x^{2N}`,   `(1 - y)^{2Nd} x^{2Md} = y^{2nN}`   (`h = M/N`, `τ = n/d`)

give `(y(1 - x))^{2Nd} y^K = (xy)^{2Nd + 2Md} (1 - y)^{2Nd}` with `K = 2nN + 4Md = 2Nd(τ + 2h)`,
and from it `‖xy - 1‖ = ‖y^K - 1‖`, since the linear coefficient `2Nd·y/(1 - y) - 2Md` is a unit
(`7 ∣ M`). The bound `‖y^K - 1‖ < ‖K‖` (`flat_extra`) is an unramifiedness statement, proved
without Hensel's lemma:

* `y^{K₀}` is a principal unit (`K = 7^v K₀`, `frob_unit`); its `K₀`-th root `ν` (the principal
  branch) gives a root of unity `ζ = y/ν` of order prime to `7`;
* in `a = ν - 1`, `b = xζ - 1` the Nahm equations read `β₁ + c₁b + O(b²) = O(<|a|)`,
  `β₂ + c₂a + O(a²) = O(<|a|, <|b|)` with unit coefficients `c₁, c₂` and `β₁, β₂ ∈ ℤ[ζ]`
  (`two_eq`), so `max(‖a‖, ‖b‖)` is `‖β₁‖` or `‖β₂‖`;
* an element of `ℤ[ζ]` of norm `< 1` has norm `≤ 1/7`, by the Frobenius congruence
  `β^{7^f} ≡ β mod 7` (`frob_root`);
* so `‖y^{K₀} - 1‖ ≤ 1/7` and `‖y^K - 1‖ ≤ 7^{-v-1} < ‖K‖` (`norm_pow7v_sub_le`).
-/

noncomputable section

namespace NahmDR

namespace FlatExtra

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 Polynomial

/-! ## Ultrametric helpers -/

theorem nadd_of_lt {x y : C7} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

theorem nle_add {x y : C7} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem nlt_add {x y : C7} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x + y‖ < r :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

theorem norm_nat_le (n : ℕ) : ‖(n : C7)‖ ≤ 1 := UCensus.nnat_le_one n

theorem norm_int_le (z : ℤ) : ‖(z : C7)‖ ≤ 1 := UCensus.nint_le_one z

theorem norm_seven_mul_le (z : C7) (hz : ‖z‖ ≤ 1) : ‖7 * z‖ ≤ 7⁻¹ := by
  rw [norm_mul, C7.norm_seven]
  exact mul_le_of_le_one_right (by norm_num) hz

theorem norm_int_dvd7 {z : ℤ} (h : (7 : ℤ) ∣ z) : ‖(z : C7)‖ ≤ 7⁻¹ := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  exact norm_seven_mul_le _ (norm_int_le k)

theorem norm_nat_dvd7 {m : ℕ} (h : 7 ∣ m) : ‖(m : C7)‖ ≤ 7⁻¹ := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  exact norm_seven_mul_le _ (norm_nat_le k)

theorem norm_inv_sub_one {u : C7} (hu : ‖u‖ = 1) : ‖u⁻¹ - 1‖ = ‖u - 1‖ := by
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu
    exact zero_ne_one hu
  have e : u⁻¹ - 1 = -(u - 1) * u⁻¹ := by
    rw [neg_sub, sub_mul, one_mul, mul_inv_cancel₀ hu0]
  rw [e, norm_mul, norm_neg, norm_inv, hu, inv_one, mul_one]

/-! ## Binomial expansions -/

theorem binom_succ (p q : C7) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    ∀ k : ℕ, ∃ S : C7, ‖S‖ ≤ 1 ∧
      (p + q) ^ (k + 1) = p ^ (k + 1) + ((k : C7) + 1) * p ^ k * q + q ^ 2 * S
  | 0 => ⟨0, by simp, by push_cast; ring⟩
  | k + 1 => by
    obtain ⟨S, hS, e⟩ := binom_succ p q hp hq k
    refine ⟨((k : C7) + 1) * p ^ k + S * (p + q), ?_, ?_⟩
    · refine nle_add ?_ ?_
      · rw [norm_mul, norm_pow]
        have hk : ((k : C7) + 1) = ((k + 1 : ℕ) : C7) := by push_cast; ring
        rw [hk]
        exact mul_le_one₀ (norm_nat_le _) (by positivity) (pow_le_one₀ (norm_nonneg _) hp)
      · rw [norm_mul]
        exact mul_le_one₀ hS (norm_nonneg _) (nle_add hp hq)
    · rw [pow_succ, e]
      push_cast
      ring

theorem binom (p q : C7) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ S : C7, ‖S‖ ≤ 1 ∧ (p + q) ^ n = p ^ n + (n : C7) * p ^ (n - 1) * q + q ^ 2 * S := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨S, hS, e⟩ := binom_succ p q hp hq k
  refine ⟨S, hS, ?_⟩
  rw [e, Nat.add_sub_cancel]
  push_cast
  ring

/-! ## Powers of principal units -/

theorem seven_identity (a : C7) :
    (1 + a) ^ 7 - 1 = 7 * (a * (1 + 3 * a + 5 * a ^ 2 + 5 * a ^ 3 + 3 * a ^ 4 + a ^ 5)) + a ^ 7 := by
  ring

theorem norm_septic_le {a : C7} (ha : ‖a‖ ≤ 1) :
    ‖(1 + 3 * a + 5 * a ^ 2 + 5 * a ^ 3 + 3 * a ^ 4 + a ^ 5 : C7)‖ ≤ 1 := by
  have t : ∀ (c k : ℕ), ‖(c : C7) * a ^ k‖ ≤ 1 := fun c k => by
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (norm_nat_le c) (by positivity) (pow_le_one₀ (norm_nonneg _) ha)
  have e : (1 + 3 * a + 5 * a ^ 2 + 5 * a ^ 3 + 3 * a ^ 4 + a ^ 5 : C7) =
      ((1 : ℕ) : C7) * a ^ 0 + ((3 : ℕ) : C7) * a ^ 1 + ((5 : ℕ) : C7) * a ^ 2 +
        ((5 : ℕ) : C7) * a ^ 3 + ((3 : ℕ) : C7) * a ^ 4 + ((1 : ℕ) : C7) * a ^ 5 := by
    push_cast
    ring
  rw [e]
  exact nle_add (nle_add (nle_add (nle_add (nle_add (t 1 0) (t 3 1)) (t 5 2)) (t 5 3)) (t 3 4))
    (t 1 5)

theorem norm_pow7_sub_lt {a : C7} (ha : ‖a‖ < 1) (ha0 : a ≠ 0) : ‖(1 + a) ^ 7 - 1‖ < ‖a‖ := by
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hP := norm_septic_le ha.le
  rw [seven_identity]
  refine nlt_add ?_ ?_
  · rw [norm_mul, C7.norm_seven, norm_mul]
    calc 7⁻¹ * (‖a‖ * ‖(1 + 3 * a + 5 * a ^ 2 + 5 * a ^ 3 + 3 * a ^ 4 + a ^ 5 : C7)‖)
        ≤ 7⁻¹ * (‖a‖ * 1) := by gcongr
      _ < ‖a‖ := by linarith
  · rw [norm_pow]
    calc ‖a‖ ^ 7 = ‖a‖ * ‖a‖ ^ 6 := by ring
      _ < ‖a‖ * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ (norm_nonneg _) ha (by norm_num)) hpos
      _ = ‖a‖ := mul_one _

theorem norm_pow7k_sub_lt {a : C7} (ha : ‖a‖ < 1) (ha0 : a ≠ 0) (k : ℕ) :
    ‖(1 + a) ^ (7 * k) - 1‖ < ‖a‖ := by
  have h := norm_pow7_sub_lt ha ha0
  rw [pow_mul]
  exact (norm_pow_sub_one_le (h.trans ha) k).trans_lt h

/-- **Powers of principal units by multiples of `7` contract.** -/
theorem norm_prin_zpow_lt {a : C7} (ha : ‖a‖ < 1) {r : ℝ} (hr : 0 < r) (har : ‖a‖ ≤ r) {m : ℤ}
    (hm : (7 : ℤ) ∣ m) : ‖(1 + a) ^ m - 1‖ < r := by
  by_cases ha0 : a = 0
  · rw [ha0, add_zero, one_zpow, sub_self, norm_zero]
    exact hr
  have hu : ‖1 + a‖ = 1 := by
    have h := nadd_of_lt (x := 1) (y := a) (by rwa [norm_one])
    rwa [norm_one] at h
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [show (7 : ℤ) * (j : ℤ) = ((7 * j : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    exact (norm_pow7k_sub_lt ha ha0 j).trans_le har
  · rw [show (7 : ℤ) * -(j : ℤ) = -((7 * j : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      norm_inv_sub_one (by rw [norm_pow, hu, one_pow])]
    exact (norm_pow7k_sub_lt ha ha0 j).trans_le har

/-! ## Frobenius on principal units -/

theorem frob_identity (u : C7) :
    (u - 1) ^ 7 = (u ^ 7 - 1) - 7 * (u * (u - 1) * (u ^ 2 - u + 1) ^ 2) := by
  ring

/-- If `u^{7^v}` is a principal unit, so is `u`. -/
theorem frob_unit {u : C7} (hu : ‖u‖ ≤ 1) : ∀ v : ℕ, ‖u ^ (7 ^ v) - 1‖ < 1 → ‖u - 1‖ < 1
  | 0, h => by simpa using h
  | v + 1, h => by
    refine frob_unit hu v ?_
    have hw : ‖u ^ (7 ^ v)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hu
    have hw7 : (u ^ (7 ^ v)) ^ 7 = u ^ (7 ^ (v + 1)) := by rw [← pow_mul, ← pow_succ]
    have hT : ‖u ^ (7 ^ v) * (u ^ (7 ^ v) - 1) * ((u ^ (7 ^ v)) ^ 2 - u ^ (7 ^ v) + 1) ^ 2‖ ≤ 1 := by
      have h1 : ‖u ^ (7 ^ v) - 1‖ ≤ 1 := by
        rw [sub_eq_add_neg]
        exact nle_add hw (by simp)
      have h2 : ‖(u ^ (7 ^ v)) ^ 2 - u ^ (7 ^ v) + 1‖ ≤ 1 := by
        rw [sub_eq_add_neg]
        refine nle_add (nle_add ?_ (by rw [norm_neg]; exact hw)) (by simp)
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hw
      have h3 : ‖((u ^ (7 ^ v)) ^ 2 - u ^ (7 ^ v) + 1) ^ 2‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) h2
      rw [norm_mul, norm_mul]
      exact mul_le_one₀ (mul_le_one₀ hw (norm_nonneg _) h1) (norm_nonneg _) h3
    have key : ‖(u ^ (7 ^ v) - 1) ^ 7‖ < 1 := by
      rw [frob_identity, hw7, sub_eq_add_neg]
      refine nlt_add h ?_
      rw [norm_neg]
      exact (norm_seven_mul_le _ hT).trans_lt (by norm_num)
    rw [norm_pow] at key
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp key

/-! ## The binomial estimate -/

theorem norm_pow7_sub_le {t : C7} (ht : ‖t‖ ≤ 7⁻¹) : ‖(1 + t) ^ 7 - 1‖ ≤ ‖t‖ * 7⁻¹ := by
  have ht1 : ‖t‖ ≤ 1 := ht.trans (by norm_num)
  have hP := norm_septic_le ht1
  rw [seven_identity]
  refine nle_add ?_ ?_
  · rw [norm_mul, C7.norm_seven, norm_mul]
    calc 7⁻¹ * (‖t‖ * ‖(1 + 3 * t + 5 * t ^ 2 + 5 * t ^ 3 + 3 * t ^ 4 + t ^ 5 : C7)‖)
        ≤ 7⁻¹ * (‖t‖ * 1) := by gcongr
      _ = ‖t‖ * 7⁻¹ := by ring
  · rw [norm_pow]
    have h6 : ‖t‖ ^ 6 ≤ 7⁻¹ := by
      calc ‖t‖ ^ 6 ≤ (7⁻¹ : ℝ) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) ht 6
        _ ≤ 7⁻¹ := by norm_num
    calc ‖t‖ ^ 7 = ‖t‖ * ‖t‖ ^ 6 := by ring
      _ ≤ ‖t‖ * 7⁻¹ := mul_le_mul_of_nonneg_left h6 (norm_nonneg _)

/-- `‖(1 + t)^{7^v} - 1‖ ≤ 7^{-v} ‖t‖` for `‖t‖ ≤ 1/7`. -/
theorem norm_pow7v_sub_le : ∀ (v : ℕ) {t : C7}, ‖t‖ ≤ 7⁻¹ →
    ‖(1 + t) ^ (7 ^ v) - 1‖ ≤ ‖t‖ * 7⁻¹ ^ v
  | 0, t, _ => by simp
  | v + 1, t, ht => by
    have h1 := norm_pow7_sub_le ht
    have ht' : ‖(1 + t) ^ 7 - 1‖ ≤ 7⁻¹ := by
      refine h1.trans ?_
      have : ‖t‖ ≤ 1 := ht.trans (by norm_num)
      nlinarith [norm_nonneg t]
    have h2 := norm_pow7v_sub_le v ht'
    rw [show (1 + ((1 + t) ^ 7 - 1)) = (1 + t) ^ 7 by ring, ← pow_mul, ← pow_succ'] at h2
    calc ‖(1 + t) ^ (7 ^ (v + 1)) - 1‖ ≤ ‖(1 + t) ^ 7 - 1‖ * 7⁻¹ ^ v := h2
      _ ≤ ‖t‖ * 7⁻¹ * 7⁻¹ ^ v := by gcongr
      _ = ‖t‖ * 7⁻¹ ^ (v + 1) := by ring

/-! ## The Frobenius congruence on `ℤ[ζ]` -/

theorem sum7_identity (A B : C7) :
    (A + B) ^ 7 - A ^ 7 - B ^ 7 = 7 * (A * B * (A + B) * (A ^ 2 + A * B + B ^ 2) ^ 2) := by
  ring

theorem int_pow7_sub (c : ℤ) : (7 : ℤ) ∣ c ^ 7 - c := by
  haveI := Fact.mk Nat.prime_seven
  have h : ((c ^ 7 - c : ℤ) : ZMod 7) = 0 := by
    push_cast
    rw [ZMod.pow_card, sub_self]
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h
  exact_mod_cast this

theorem aeval_intC (z : C7) (c : ℤ) : aeval z (C c) = (c : C7) := by
  rw [aeval_C, algebraMap_int_eq, eq_intCast]

theorem norm_aeval_le {z : C7} (hz : ‖z‖ ≤ 1) (P : ℤ[X]) : ‖aeval z P‖ ≤ 1 := by
  refine Polynomial.induction_on P (fun c => ?_) (fun p q hp hq => ?_) (fun k c _ => ?_)
  · rw [aeval_intC]
    exact norm_int_le c
  · rw [map_add]
    exact nle_add hp hq
  · rw [map_mul, aeval_intC, map_pow, aeval_X, norm_mul, norm_pow]
    exact mul_le_one₀ (norm_int_le c) (by positivity) (pow_le_one₀ (norm_nonneg _) hz)

theorem norm_mul4_le {A B : C7} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖A * B * (A + B) * (A ^ 2 + A * B + B ^ 2) ^ 2‖ ≤ 1 := by
  have h1 : ‖A + B‖ ≤ 1 := nle_add hA hB
  have h2 : ‖A ^ 2 + A * B + B ^ 2‖ ≤ 1 := by
    refine nle_add (nle_add ?_ ?_) ?_
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA
    · rw [norm_mul]; exact mul_le_one₀ hA (norm_nonneg _) hB
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hB
  rw [norm_mul, norm_mul, norm_mul, norm_pow]
  exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ hA (norm_nonneg _) hB) (norm_nonneg _) h1)
    (by positivity) (pow_le_one₀ (norm_nonneg _) h2)

/-- `P(z)^7 ≡ P(z^7) mod 7` for `P ∈ ℤ[X]`. -/
theorem frob_step {z : C7} (hz : ‖z‖ ≤ 1) (P : ℤ[X]) :
    ‖(aeval z P) ^ 7 - aeval (z ^ 7) P‖ ≤ 7⁻¹ := by
  have hz7 : ‖z ^ 7‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  refine Polynomial.induction_on P (fun c => ?_) (fun p q hp hq => ?_) (fun k c _ => ?_)
  · rw [aeval_intC, aeval_intC, ← Int.cast_pow, ← Int.cast_sub]
    exact norm_int_dvd7 (int_pow7_sub c)
  · rw [map_add, map_add]
    have hA := norm_aeval_le hz p
    have hB := norm_aeval_le hz q
    have e : (aeval z p + aeval z q) ^ 7 - (aeval (z ^ 7) p + aeval (z ^ 7) q) =
        ((aeval z p + aeval z q) ^ 7 - (aeval z p) ^ 7 - (aeval z q) ^ 7) +
          ((aeval z p) ^ 7 - aeval (z ^ 7) p) + ((aeval z q) ^ 7 - aeval (z ^ 7) q) := by ring
    rw [e, sum7_identity]
    exact nle_add (nle_add (norm_seven_mul_le _ (norm_mul4_le hA hB)) hp) hq
  · rw [map_mul, map_mul, aeval_intC, aeval_intC, map_pow, map_pow, aeval_X, aeval_X]
    have e : ((c : C7) * z ^ (k + 1)) ^ 7 - (c : C7) * (z ^ 7) ^ (k + 1) =
        ((c ^ 7 - c : ℤ) : C7) * z ^ (7 * (k + 1)) := by
      push_cast
      ring
    rw [e, norm_mul, norm_pow]
    calc ‖((c ^ 7 - c : ℤ) : C7)‖ * ‖z‖ ^ (7 * (k + 1)) ≤ 7⁻¹ * 1 :=
          mul_le_mul (norm_int_dvd7 (int_pow7_sub c)) (pow_le_one₀ (norm_nonneg _) hz)
            (by positivity) (by norm_num)
      _ = 7⁻¹ := mul_one _

theorem frob_iter {z : C7} (hz : ‖z‖ ≤ 1) (P : ℤ[X]) :
    ∀ f : ℕ, ‖(aeval z P) ^ (7 ^ f) - aeval (z ^ (7 ^ f)) P‖ ≤ 7⁻¹
  | 0 => by simp
  | f + 1 => by
    have ih := frob_iter hz P f
    have hz' : ‖z ^ (7 ^ f)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
    have step := frob_step hz' P
    have hA : ‖(aeval z P) ^ (7 ^ f)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (norm_aeval_le hz P)
    have hB : ‖aeval (z ^ (7 ^ f)) P‖ ≤ 1 := norm_aeval_le hz' P
    have hdiff : ‖((aeval z P) ^ (7 ^ f)) ^ 7 - (aeval (z ^ (7 ^ f)) P) ^ 7‖ ≤ 7⁻¹ :=
      Univ.norm_pow_sub_pow_le hA hB (by norm_num) ih 7
    have e1 : (aeval z P) ^ (7 ^ (f + 1)) = ((aeval z P) ^ (7 ^ f)) ^ 7 := by
      rw [← pow_mul, pow_succ]
    have e2 : z ^ (7 ^ (f + 1)) = (z ^ (7 ^ f)) ^ 7 := by rw [← pow_mul, pow_succ]
    rw [e1, e2]
    have e : ((aeval z P) ^ (7 ^ f)) ^ 7 - aeval ((z ^ (7 ^ f)) ^ 7) P =
        (((aeval z P) ^ (7 ^ f)) ^ 7 - (aeval (z ^ (7 ^ f)) P) ^ 7) +
          ((aeval (z ^ (7 ^ f)) P) ^ 7 - aeval ((z ^ (7 ^ f)) ^ 7) P) := by ring
    rw [e]
    exact nle_add hdiff step

/-- **An element of `ℤ[ζ]`, `ζ` a root of unity of order prime to `7`, of norm `< 1` has norm
`≤ 1/7`.** -/
theorem frob_root {ζ : C7} {Q : ℕ} (hQ : Nat.Coprime 7 Q) (hζ : ζ ^ Q = 1) (P : ℤ[X])
    (hβ : ‖aeval ζ P‖ < 1) : ‖aeval ζ P‖ ≤ 7⁻¹ := by
  have hQ0 : 0 < Q := Nat.pos_of_ne_zero (by rintro rfl; simp at hQ)
  have hζn : ‖ζ‖ = 1 := by
    have h := congrArg norm hζ
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hQ0.ne').mp h
  have hf : 0 < Nat.totient Q := Nat.totient_pos.mpr hQ0
  have hmod : 7 ^ Nat.totient Q ≡ 1 [MOD Q] := Nat.ModEq.pow_totient hQ
  have h1le : 1 ≤ 7 ^ Nat.totient Q := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨k, hk⟩ : Q ∣ 7 ^ Nat.totient Q - 1 := (Nat.modEq_iff_dvd' h1le).mp hmod.symm
  have h7f : 7 ^ Nat.totient Q = Q * k + 1 := by omega
  have hzf : ζ ^ (7 ^ Nat.totient Q) = ζ := by
    rw [h7f, pow_add, pow_mul, hζ, one_pow, one_mul, pow_one]
  have hit := frob_iter hζn.le P (Nat.totient Q)
  rw [hzf] at hit
  by_cases hβ0 : aeval ζ P = 0
  · rw [hβ0, norm_zero]
    norm_num
  have hpos : 0 < ‖aeval ζ P‖ := norm_pos_iff.mpr hβ0
  have h7 : 1 < 7 ^ Nat.totient Q := Nat.one_lt_pow hf.ne' (by norm_num)
  have hlt : ‖(aeval ζ P) ^ (7 ^ Nat.totient Q)‖ < ‖aeval ζ P‖ := by
    rw [norm_pow]
    have e : ‖aeval ζ P‖ ^ (7 ^ Nat.totient Q) =
        ‖aeval ζ P‖ * ‖aeval ζ P‖ ^ (7 ^ Nat.totient Q - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel h1le]
    rw [e]
    calc ‖aeval ζ P‖ * ‖aeval ζ P‖ ^ (7 ^ Nat.totient Q - 1) < ‖aeval ζ P‖ * 1 :=
          mul_lt_mul_of_pos_left (pow_lt_one₀ (norm_nonneg _) hβ (by omega)) hpos
      _ = ‖aeval ζ P‖ := mul_one _
  by_contra hcon
  push_neg at hcon
  have hsmall : ‖-((aeval ζ P) ^ (7 ^ Nat.totient Q) - aeval ζ P)‖ < ‖aeval ζ P‖ := by
    rw [norm_neg]
    exact hit.trans_lt hcon
  have e : aeval ζ P = -((aeval ζ P) ^ (7 ^ Nat.totient Q) - aeval ζ P) +
      (aeval ζ P) ^ (7 ^ Nat.totient Q) := by ring
  have h2 : ‖aeval ζ P‖ ≤ max ‖-((aeval ζ P) ^ (7 ^ Nat.totient Q) - aeval ζ P)‖
      ‖(aeval ζ P) ^ (7 ^ Nat.totient Q)‖ := by
    conv_lhs => rw [e]
    exact IsUltrametricDist.norm_add_le_max _ _
  rcases le_max_iff.mp h2 with h | h <;> linarith

/-- An integer power of a root of unity of order `Q` is a natural power. -/
theorem zpow_emod {ζ : C7} {Q : ℕ} (hQ : 0 < Q) (hζ : ζ ^ Q = 1) (k : ℤ) :
    ζ ^ k = ζ ^ (k % (Q : ℤ)).toNat := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hQ.ne'] at hζ
    exact zero_ne_one hζ
  have hnn : 0 ≤ k % (Q : ℤ) := Int.emod_nonneg k (by exact_mod_cast hQ.ne')
  conv_lhs => rw [← Int.emod_add_mul_ediv k (Q : ℤ)]
  rw [zpow_add₀ hζ0, zpow_mul, zpow_natCast, hζ, one_zpow, mul_one, ← zpow_natCast,
    Int.toNat_of_nonneg hnn]

/-! ## Two equations with unit linear terms -/

theorem two_eq {a b β1 β2 c1 c2 S1 S2 r1 r2 : C7} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hc1 : ‖c1‖ = 1) (hc2 : ‖c2‖ = 1) (hS1 : ‖S1‖ ≤ 1) (hS2 : ‖S2‖ ≤ 1)
    (e1 : β1 + c1 * b + b ^ 2 * S1 = r1) (e2 : β2 + c2 * a + a ^ 2 * S2 = r2)
    (hr1 : ∀ m : ℝ, 0 < m → ‖a‖ ≤ m → ‖b‖ ≤ m → ‖r1‖ < m)
    (hr2 : ∀ m : ℝ, 0 < m → ‖a‖ ≤ m → ‖b‖ ≤ m → ‖r2‖ < m)
    (hβ1 : ‖β1‖ < 1 → ‖β1‖ ≤ 7⁻¹) (hβ2 : ‖β2‖ < 1 → ‖β2‖ ≤ 7⁻¹) : ‖a‖ ≤ 7⁻¹ := by
  rcases eq_or_lt_of_le (le_max_of_le_left (norm_nonneg a) : (0 : ℝ) ≤ max ‖a‖ ‖b‖) with h0 | hm
  · have : ‖a‖ ≤ max ‖a‖ ‖b‖ := le_max_left _ _
    rw [← h0] at this
    linarith [norm_nonneg a, (by norm_num : (0 : ℝ) ≤ 7⁻¹)]
  have hm1 : max ‖a‖ ‖b‖ < 1 := max_lt ha hb
  have hsq : ∀ {z S : C7}, ‖z‖ ≤ max ‖a‖ ‖b‖ → ‖S‖ ≤ 1 → ‖z ^ 2 * S‖ < max ‖a‖ ‖b‖ := by
    intro z S hz hS
    rw [norm_mul, norm_pow]
    calc ‖z‖ ^ 2 * ‖S‖ ≤ ‖z‖ ^ 2 * 1 := by gcongr
      _ = ‖z‖ * ‖z‖ := by ring
      _ ≤ max ‖a‖ ‖b‖ * max ‖a‖ ‖b‖ := mul_le_mul hz hz (norm_nonneg _) hm.le
      _ < max ‖a‖ ‖b‖ * 1 := mul_lt_mul_of_pos_left hm1 hm
      _ = max ‖a‖ ‖b‖ := mul_one _
  have k1 : ‖β1 + c1 * b‖ < max ‖a‖ ‖b‖ := by
    have e : β1 + c1 * b = r1 + -(b ^ 2 * S1) := by rw [← e1]; ring
    rw [e]
    exact nlt_add (hr1 _ hm (le_max_left _ _) (le_max_right _ _))
      (by rw [norm_neg]; exact hsq (le_max_right _ _) hS1)
  have k2 : ‖β2 + c2 * a‖ < max ‖a‖ ‖b‖ := by
    have e : β2 + c2 * a = r2 + -(a ^ 2 * S2) := by rw [← e2]; ring
    rw [e]
    exact nlt_add (hr2 _ hm (le_max_left _ _) (le_max_right _ _))
      (by rw [norm_neg]; exact hsq (le_max_left _ _) hS2)
  rcases le_total ‖b‖ ‖a‖ with hab | hab
  · have hma : max ‖a‖ ‖b‖ = ‖a‖ := max_eq_left hab
    have hn : ‖β2‖ = ‖a‖ := by
      have e : β2 = -(c2 * a) + (β2 + c2 * a) := by ring
      have hca : ‖-(c2 * a)‖ = ‖a‖ := by rw [norm_neg, norm_mul, hc2, one_mul]
      rw [e, nadd_of_lt (x := -(c2 * a)) (y := β2 + c2 * a) (by rw [hca, ← hma]; exact k2), hca]
    have h := hβ2 (by rw [hn]; exact ha)
    rwa [hn] at h
  · have hmb : max ‖a‖ ‖b‖ = ‖b‖ := max_eq_right hab
    have hn : ‖β1‖ = ‖b‖ := by
      have e : β1 = -(c1 * b) + (β1 + c1 * b) := by ring
      have hcb : ‖-(c1 * b)‖ = ‖b‖ := by rw [norm_neg, norm_mul, hc1, one_mul]
      rw [e, nadd_of_lt (x := -(c1 * b)) (y := β1 + c1 * b) (by rw [hcb, ← hmb]; exact k1), hcb]
    have h := hβ1 (by rw [hn]; exact hb)
    rw [hn] at h
    linarith

/-! ## The Nahm equations near a root of unity -/

theorem norm_le_one_of_eq {z : C7} (h : ‖z‖ = 1) : ‖z‖ ≤ 1 := h.le

theorem norm_sub_one_le_one {z : C7} (hz : ‖z‖ ≤ 1) : ‖z - 1‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact nle_add hz (by simp)

theorem norm_one_sub_le_one {z : C7} (hz : ‖z‖ ≤ 1) : ‖1 - z‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact nle_add (by simp) (by rw [norm_neg]; exact hz)

/-- **Near a root of unity the Nahm point is unramified.** If `y = ζ(1 + a)`, `xζ = 1 + b` with
`a, b` small and `ζ` a root of unity of order prime to `7`, then `‖a‖ ≤ 1/7`. -/
theorem unram_bound {N M d Q : ℕ} {n : ℤ} (hN : Nat.Coprime 7 N) (hd : Nat.Coprime 7 d)
    (hM : 7 ∣ M) (hn : (7 : ℤ) ∣ n) (hQ : Nat.Coprime 7 Q) {x y ζ a b : C7}
    (hζQ : ζ ^ Q = 1) (hζn : ‖ζ‖ = 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hy : y = ζ * (1 + a)) (hxb : x * ζ = 1 + b)
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N)) : ‖a‖ ≤ 7⁻¹ := by
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζn; exact zero_ne_one hζn
  have hQ0 : 0 < Q := Nat.pos_of_ne_zero (by rintro rfl; simp at hQ)
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have h2N : 1 ≤ 2 * N := by omega
  have h2Nd : 1 ≤ 2 * N * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hd0)
  have hNn : ‖(N : C7)‖ = 1 := C7.norm_natCast_eq_one hN
  have hdn : ‖(d : C7)‖ = 1 := C7.norm_natCast_eq_one hd
  have h2n : ‖(2 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 2) (by decide)
  have hz1 : ‖ζ - 1‖ ≤ 1 := norm_sub_one_le_one hζn.le
  have hz1' : ‖1 - ζ‖ ≤ 1 := norm_one_sub_le_one hζn.le
  -- the first equation in `a, b`
  have F1 : (ζ - 1 + -b) ^ (2 * N) * ζ ^ (2 * M) * (1 + a) ^ (2 * M) = (1 + b) ^ (2 * N) := by
    have hb1 : ζ - 1 + -b = (1 - x) * ζ := by linear_combination hxb
    rw [hb1, mul_pow, ← hxb, mul_pow]
    rw [hy, mul_pow] at E1
    linear_combination ζ ^ (2 * N) * E1
  -- the second equation in `a, b`
  have hk2 : ζ ^ (2 * n * N + 2 * M * d : ℤ) = ζ ^ (2 * n * N) * ζ ^ (2 * M * d) := by
    rw [show (2 * n * N + 2 * M * d : ℤ) = 2 * n * N + ((2 * M * d : ℕ) : ℤ) by push_cast; ring,
      zpow_add₀ hζ0, zpow_natCast]
  have hyz : y ^ (2 * n * N) = ζ ^ (2 * n * N) * (1 + a) ^ (2 * n * N) := by rw [hy, mul_zpow]
  have F2 : (1 - ζ + -(ζ * a)) ^ (2 * N * d) * (1 + b) ^ (2 * M * d) =
      ζ ^ (2 * n * N + 2 * M * d : ℤ) * (1 + a) ^ (2 * n * N) := by
    have h1 : 1 - ζ + -(ζ * a) = 1 - y := by rw [hy]; ring
    rw [h1, ← hxb, mul_pow, hk2]
    rw [hyz] at E2
    linear_combination ζ ^ (2 * M * d) * E2
  -- binomial expansions
  obtain ⟨S1a, hS1a, eS1⟩ := binom (ζ - 1) (-b) hz1 (by rw [norm_neg]; exact hb.le) h2N
  obtain ⟨S1b, hS1b, eS1'⟩ := binom 1 b (by simp) hb.le h2N
  obtain ⟨S2a, hS2a, eS2⟩ := binom (1 - ζ) (-(ζ * a)) hz1'
    (by rw [norm_neg, norm_mul, hζn, one_mul]; exact ha.le) h2Nd
  push_cast at eS1 eS1' eS2
  simp only [one_pow, mul_one] at eS1'
  -- the two equations
  have e1 : ((ζ - 1) ^ (2 * N) * ζ ^ (2 * M) - 1) +
      (-(2 * (N : C7)) * (ζ - 1) ^ (2 * N - 1) * ζ ^ (2 * M) - 2 * N) * b +
      b ^ 2 * (S1a * ζ ^ (2 * M) - S1b) =
      -((ζ - 1 + -b) ^ (2 * N) * ζ ^ (2 * M)) * ((1 + a) ^ (2 * M) - 1) := by
    linear_combination F1 - ζ ^ (2 * M) * eS1 + eS1'
  have e2 : ((1 - ζ) ^ (2 * N * d) - ζ ^ (2 * n * N + 2 * M * d : ℤ)) +
      (-(2 * (N : C7) * d) * (1 - ζ) ^ (2 * N * d - 1) * ζ) * a + a ^ 2 * (ζ ^ 2 * S2a) =
      ζ ^ (2 * n * N + 2 * M * d : ℤ) * ((1 + a) ^ (2 * n * N) - 1) +
        -((1 - ζ + -(ζ * a)) ^ (2 * N * d) * ((1 + b) ^ (2 * M * d) - 1)) := by
    linear_combination F2 - eS2
  -- the remainders
  have hT1 : ‖(ζ - 1 + -b) ^ (2 * N) * ζ ^ (2 * M)‖ ≤ 1 := by
    rw [norm_mul, norm_pow, norm_pow, hζn, one_pow, mul_one]
    exact pow_le_one₀ (norm_nonneg _) (nle_add hz1 (by rw [norm_neg]; exact hb.le))
  have hT2 : ‖(1 - ζ + -(ζ * a)) ^ (2 * N * d)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _)
      (nle_add hz1' (by rw [norm_neg, norm_mul, hζn, one_mul]; exact ha.le))
  have hzk : ‖ζ ^ (2 * n * N + 2 * M * d : ℤ)‖ = 1 := by rw [norm_zpow, hζn, one_zpow]
  have h7M : (7 : ℤ) ∣ ((2 * M : ℕ) : ℤ) := by exact_mod_cast Dvd.dvd.mul_left hM 2
  have h7Md : (7 : ℤ) ∣ ((2 * M * d : ℕ) : ℤ) := by
    exact_mod_cast Dvd.dvd.mul_right (Dvd.dvd.mul_left hM 2) d
  have h7n : (7 : ℤ) ∣ 2 * n * N := Dvd.dvd.mul_right (Dvd.dvd.mul_left hn 2) _
  have hr1 : ∀ m : ℝ, 0 < m → ‖a‖ ≤ m → ‖b‖ ≤ m →
      ‖-((ζ - 1 + -b) ^ (2 * N) * ζ ^ (2 * M)) * ((1 + a) ^ (2 * M) - 1)‖ < m := by
    intro m hm ham _
    have h := norm_prin_zpow_lt ha hm ham h7M
    rw [zpow_natCast] at h
    rw [norm_mul, norm_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hT1) h
  have hr2 : ∀ m : ℝ, 0 < m → ‖a‖ ≤ m → ‖b‖ ≤ m →
      ‖ζ ^ (2 * n * N + 2 * M * d : ℤ) * ((1 + a) ^ (2 * n * N) - 1) +
        -((1 - ζ + -(ζ * a)) ^ (2 * N * d) * ((1 + b) ^ (2 * M * d) - 1))‖ < m := by
    intro m hm ham hbm
    refine nlt_add ?_ ?_
    · rw [norm_mul, hzk, one_mul]
      exact norm_prin_zpow_lt ha hm ham h7n
    · have h := norm_prin_zpow_lt hb hm hbm h7Md
      rw [zpow_natCast] at h
      rw [norm_neg, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hT2) h
  -- the constant terms are small, hence in `ℤ[ζ]` at most `1/7`
  have hc1le : ‖-(2 * (N : C7)) * (ζ - 1) ^ (2 * N - 1) * ζ ^ (2 * M) - 2 * N‖ ≤ 1 := by
    have h2N' : ‖(2 * (N : C7))‖ ≤ 1 := by rw [norm_mul, h2n, hNn, one_mul]
    rw [sub_eq_add_neg]
    refine nle_add ?_ (by rw [norm_neg]; exact h2N')
    rw [norm_mul, norm_mul, norm_neg, norm_pow, norm_pow, hζn, one_pow, mul_one]
    exact mul_le_one₀ h2N' (by positivity) (pow_le_one₀ (norm_nonneg _) hz1)
  have hc2le : ‖-(2 * (N : C7) * d) * (1 - ζ) ^ (2 * N * d - 1) * ζ‖ ≤ 1 := by
    rw [norm_mul, norm_mul, norm_neg, norm_pow, hζn, mul_one, norm_mul, norm_mul, h2n, hNn, hdn,
      one_mul, one_mul, one_mul]
    exact pow_le_one₀ (norm_nonneg _) hz1'
  have hβ1lt : ‖(ζ - 1) ^ (2 * N) * ζ ^ (2 * M) - 1‖ < 1 := by
    have e : (ζ - 1) ^ (2 * N) * ζ ^ (2 * M) - 1 =
        -((ζ - 1 + -b) ^ (2 * N) * ζ ^ (2 * M)) * ((1 + a) ^ (2 * M) - 1) +
          (-((-(2 * (N : C7)) * (ζ - 1) ^ (2 * N - 1) * ζ ^ (2 * M) - 2 * N) * b) +
            -(b ^ 2 * (S1a * ζ ^ (2 * M) - S1b))) := by
      rw [← e1]; ring
    rw [e]
    refine nlt_add (hr1 1 one_pos ha.le hb.le) (nlt_add ?_ ?_)
    · rw [norm_neg, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hc1le) hb
    · rw [norm_neg, norm_mul, norm_pow]
      have hS : ‖S1a * ζ ^ (2 * M) - S1b‖ ≤ 1 := by
        rw [sub_eq_add_neg]
        refine nle_add ?_ (by rw [norm_neg]; exact hS1b)
        rw [norm_mul, norm_pow, hζn, one_pow, mul_one]
        exact hS1a
      calc ‖b‖ ^ 2 * ‖S1a * ζ ^ (2 * M) - S1b‖ ≤ ‖b‖ ^ 2 * 1 := by gcongr
        _ < 1 := by rw [mul_one]; exact pow_lt_one₀ (norm_nonneg _) hb (by norm_num)
  have hβ2lt : ‖(1 - ζ) ^ (2 * N * d) - ζ ^ (2 * n * N + 2 * M * d : ℤ)‖ < 1 := by
    have e : (1 - ζ) ^ (2 * N * d) - ζ ^ (2 * n * N + 2 * M * d : ℤ) =
        (ζ ^ (2 * n * N + 2 * M * d : ℤ) * ((1 + a) ^ (2 * n * N) - 1) +
          -((1 - ζ + -(ζ * a)) ^ (2 * N * d) * ((1 + b) ^ (2 * M * d) - 1))) +
          (-((-(2 * (N : C7) * d) * (1 - ζ) ^ (2 * N * d - 1) * ζ) * a) +
            -(a ^ 2 * (ζ ^ 2 * S2a))) := by
      rw [← e2]; ring
    rw [e]
    refine nlt_add (hr2 1 one_pos ha.le hb.le) (nlt_add ?_ ?_)
    · rw [norm_neg, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hc2le) ha
    · rw [norm_neg, norm_mul, norm_pow, norm_mul, norm_pow, hζn, one_pow, one_mul]
      calc ‖a‖ ^ 2 * ‖S2a‖ ≤ ‖a‖ ^ 2 * 1 := by gcongr
        _ < 1 := by rw [mul_one]; exact pow_lt_one₀ (norm_nonneg _) ha (by norm_num)
  -- the linear coefficients are units
  have hc1 : ‖-(2 * (N : C7)) * (ζ - 1) ^ (2 * N - 1) * ζ ^ (2 * M) - 2 * N‖ = 1 := by
    have hp : (ζ - 1) ^ (2 * N - 1) * (ζ - 1) = (ζ - 1) ^ (2 * N) := by
      rw [← pow_succ, Nat.sub_add_cancel h2N]
    have key : (-(2 * (N : C7)) * (ζ - 1) ^ (2 * N - 1) * ζ ^ (2 * M) - 2 * N) * (ζ - 1) =
        -(2 * (N : C7)) * (ζ + ((ζ - 1) ^ (2 * N) * ζ ^ (2 * M) - 1)) := by
      linear_combination (-(2 * (N : C7)) * ζ ^ (2 * M)) * hp
    have hu : ‖ζ + ((ζ - 1) ^ (2 * N) * ζ ^ (2 * M) - 1)‖ = 1 := by
      rw [nadd_of_lt (x := ζ) (y := (ζ - 1) ^ (2 * N) * ζ ^ (2 * M) - 1) (by rw [hζn]; exact hβ1lt),
        hζn]
    have hk : ‖-(2 * (N : C7)) * (ζ - 1) ^ (2 * N - 1) * ζ ^ (2 * M) - 2 * N‖ * ‖ζ - 1‖ = 1 := by
      rw [← norm_mul, key]
      simp only [norm_mul, norm_neg, h2n, hNn, hu, one_mul, mul_one]
    refine le_antisymm hc1le ?_
    by_contra hlt
    push_neg at hlt
    have : ‖-(2 * (N : C7)) * (ζ - 1) ^ (2 * N - 1) * ζ ^ (2 * M) - 2 * N‖ * ‖ζ - 1‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hz1) hlt
    linarith
  have hc2 : ‖-(2 * (N : C7) * d) * (1 - ζ) ^ (2 * N * d - 1) * ζ‖ = 1 := by
    have hp : (1 - ζ) ^ (2 * N * d - 1) * (1 - ζ) = (1 - ζ) ^ (2 * N * d) := by
      rw [← pow_succ, Nat.sub_add_cancel h2Nd]
    have key : (-(2 * (N : C7) * d) * (1 - ζ) ^ (2 * N * d - 1) * ζ) * (1 - ζ) =
        -(2 * (N : C7) * d) * ζ * (ζ ^ (2 * n * N + 2 * M * d : ℤ) +
          ((1 - ζ) ^ (2 * N * d) - ζ ^ (2 * n * N + 2 * M * d : ℤ))) := by
      linear_combination (-(2 * (N : C7) * d) * ζ) * hp
    have hu : ‖ζ ^ (2 * n * N + 2 * M * d : ℤ) +
        ((1 - ζ) ^ (2 * N * d) - ζ ^ (2 * n * N + 2 * M * d : ℤ))‖ = 1 := by
      rw [nadd_of_lt (x := ζ ^ (2 * n * N + 2 * M * d : ℤ))
        (y := (1 - ζ) ^ (2 * N * d) - ζ ^ (2 * n * N + 2 * M * d : ℤ)) (by rw [hzk]; exact hβ2lt),
        hzk]
    have hk : ‖-(2 * (N : C7) * d) * (1 - ζ) ^ (2 * N * d - 1) * ζ‖ * ‖1 - ζ‖ = 1 := by
      rw [← norm_mul, key]
      simp only [norm_mul, norm_neg, h2n, hNn, hdn, hζn, hu, one_mul, mul_one]
    refine le_antisymm hc2le ?_
    by_contra hlt
    push_neg at hlt
    have : ‖-(2 * (N : C7) * d) * (1 - ζ) ^ (2 * N * d - 1) * ζ‖ * ‖1 - ζ‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hz1') hlt
    linarith
  -- the constant terms are values of integer polynomials at `ζ`
  have hβ1 : ‖(ζ - 1) ^ (2 * N) * ζ ^ (2 * M) - 1‖ < 1 →
      ‖(ζ - 1) ^ (2 * N) * ζ ^ (2 * M) - 1‖ ≤ 7⁻¹ := by
    intro h
    have e : aeval ζ ((X - 1) ^ (2 * N) * X ^ (2 * M) - 1 : ℤ[X]) =
        (ζ - 1) ^ (2 * N) * ζ ^ (2 * M) - 1 := by simp
    rw [← e] at h ⊢
    exact frob_root hQ hζQ _ h
  have hβ2 : ‖(1 - ζ) ^ (2 * N * d) - ζ ^ (2 * n * N + 2 * M * d : ℤ)‖ < 1 →
      ‖(1 - ζ) ^ (2 * N * d) - ζ ^ (2 * n * N + 2 * M * d : ℤ)‖ ≤ 7⁻¹ := by
    intro h
    rw [zpow_emod hQ0 hζQ] at h ⊢
    have e : aeval ζ ((1 - X) ^ (2 * N * d) - X ^ ((2 * n * N + 2 * M * d : ℤ) % (Q : ℤ)).toNat :
        ℤ[X]) = (1 - ζ) ^ (2 * N * d) - ζ ^ ((2 * n * N + 2 * M * d : ℤ) % (Q : ℤ)).toNat := by
      simp
    rw [← e] at h ⊢
    exact frob_root hQ hζQ _ h
  have hS1 : ‖S1a * ζ ^ (2 * M) - S1b‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine nle_add ?_ (by rw [norm_neg]; exact hS1b)
    rw [norm_mul, norm_pow, hζn, one_pow, mul_one]
    exact hS1a
  have hS2 : ‖ζ ^ 2 * S2a‖ ≤ 1 := by
    rw [norm_mul, norm_pow, hζn, one_pow, one_mul]
    exact hS2a
  exact two_eq ha hb hc1 hc2 hS1 hS2 e1 e2 hr1 hr2 hβ1 hβ2

/-- **The `K₀`-th root of a principal unit**: `y = ζν` with `ζ^{K₀} = 1` and `ν` principal. -/
theorem teich_root {y : C7} (hy : ‖y‖ = 1) {K0 : ℕ} (hK0 : Nat.Coprime 7 K0)
    (hU : ‖y ^ K0 - 1‖ < 1) :
    ∃ ν ζ : C7, ‖ν - 1‖ ≤ ‖y ^ K0 - 1‖ ∧ ν ^ K0 = y ^ K0 ∧ ζ ^ K0 = 1 ∧ y = ζ * ν ∧
      ‖ζ‖ = 1 ∧ ‖ν‖ = 1 := by
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy; exact zero_ne_one hy
  have hK0z : ‖(K0 : ℤ_[7])‖ = 1 := by
    rw [PadicInt.norm_def, PadicInt.coe_natCast]
    exact Padic.norm_natCast_eq_one_iff.mpr hK0
  obtain ⟨hinv, hhinv⟩ := (PadicInt.isUnit_iff.mpr hK0z).exists_right_inv
  have hmem : y ^ K0 - 1 ∈ O7 := by
    rw [mem_O7]
    exact norm_sub_one_le_one (by rw [norm_pow, hy, one_pow])
  have hξ : ‖((⟨y ^ K0 - 1, hmem⟩ : O7) : C7)‖ < 1 := hU
  obtain ⟨ν, hνdef⟩ : ∃ ν : C7, ν = ((br hinv hξ : O7) : C7) := ⟨_, rfl⟩
  have hνpow : ν ^ K0 = y ^ K0 := by
    have h := br_pow hinv hξ (N := K0) (M := 1) (by rw [hhinv, Nat.cast_one])
    have h' := congrArg (fun z : O7 => (z : C7)) h
    rw [hνdef]
    simpa using h'
  have hν1 : ‖ν - 1‖ ≤ ‖y ^ K0 - 1‖ := by
    rw [hνdef]
    exact norm_br_sub_one_le hinv hξ
  have hνn : ‖ν‖ = 1 := norm_eq_one_of_norm_sub_one_lt (hν1.trans_lt hU)
  have hν0 : ν ≠ 0 := fun h => by rw [h, norm_zero] at hνn; exact zero_ne_one hνn
  refine ⟨ν, y * ν⁻¹, hν1, hνpow, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, inv_pow, ← hνpow]
    exact mul_inv_cancel₀ (pow_ne_zero _ hν0)
  · rw [mul_assoc, inv_mul_cancel₀ hν0, mul_one]
  · rw [norm_mul, norm_inv, hy, hνn, inv_one, mul_one]
  · exact hνn

/-- **`‖y^K - 1‖ < ‖K‖`** at a unit place of the flat class. -/
theorem teich_bound {N M d : ℕ} {n : ℤ} (hN : Nat.Coprime 7 N) (hd : Nat.Coprime 7 d)
    (hM : 7 ∣ M) (hn : (7 : ℤ) ∣ n) {x y : C7} (hy : ‖y‖ = 1)
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hη : ‖x * y - 1‖ < 1) {K : ℤ} (hK0 : K ≠ 0) (hyK : ‖y ^ K - 1‖ < 1) :
    ‖y ^ K - 1‖ < ‖(K : C7)‖ := by
  obtain ⟨Kn, hKn⟩ := Int.eq_nat_or_neg K
  have hKn0 : Kn ≠ 0 := by
    rintro rfl
    rcases hKn with h | h <;> simp at h <;> exact hK0 h
  have hyKn : ‖y ^ Kn - 1‖ = ‖y ^ K - 1‖ := by
    rcases hKn with rfl | rfl
    · rw [zpow_natCast]
    · rw [zpow_neg, zpow_natCast, norm_inv_sub_one (by rw [norm_pow, hy, one_pow])]
  have hKnorm : ‖(K : C7)‖ = ‖(Kn : C7)‖ := by
    rcases hKn with rfl | rfl <;> simp
  rw [← hyKn, hKnorm]
  rw [← hyKn] at hyK
  obtain ⟨v, K0, hK0d, hKe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hKn0 7 (by norm_num)
  have hK0c : Nat.Coprime 7 K0 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hK0d
  have hUpow : y ^ Kn = (y ^ K0) ^ (7 ^ v) := by rw [hKe, mul_comm, pow_mul]
  have hUn : ‖y ^ K0‖ = 1 := by rw [norm_pow, hy, one_pow]
  have hU1 : ‖y ^ K0 - 1‖ < 1 := frob_unit hUn.le v (by rw [← hUpow]; exact hyK)
  obtain ⟨ν, ζ, hν1, hνpow, hζQ, hyζ, hζn, hνn⟩ := teich_root hy hK0c hU1
  have hν0 : ν ≠ 0 := fun h => by rw [h, norm_zero] at hνn; exact zero_ne_one hνn
  -- `a = ν - 1`, `b = xζ - 1`
  have ha : ‖ν - 1‖ < 1 := hν1.trans_lt hU1
  have hb : ‖x * ζ - 1‖ < 1 := by
    have e : x * ζ - 1 = ((x * y - 1) + -(ν - 1)) * ν⁻¹ := by
      rw [hyζ]
      have h := mul_inv_cancel₀ hν0
      linear_combination (-(x * ζ) + 1) * h
    rw [e, norm_mul, norm_inv, hνn, inv_one, mul_one]
    exact nlt_add hη (by rw [norm_neg]; exact ha)
  have hy' : y = ζ * (1 + (ν - 1)) := by rw [hyζ]; ring
  have hxb : x * ζ = 1 + (x * ζ - 1) := by ring
  have hbound := unram_bound hN hd hM hn hK0c hζQ hζn ha hb hy' hxb E1 E2
  -- back to `y^K`
  have hU17 : ‖y ^ K0 - 1‖ ≤ 7⁻¹ := by
    rw [← hνpow]
    exact (norm_pow_sub_one_le ha K0).trans hbound
  have hpow := norm_pow7v_sub_le v hU17
  rw [show (1 + (y ^ K0 - 1)) = y ^ K0 by ring, ← hUpow] at hpow
  have hKn7 : ‖(Kn : C7)‖ = 7⁻¹ ^ v := by
    rw [hKe]
    push_cast
    rw [norm_mul, norm_pow, C7.norm_seven, C7.norm_natCast_eq_one hK0c, mul_one]
  rw [hKn7]
  have hv : (0 : ℝ) < 7⁻¹ ^ v := by positivity
  calc ‖y ^ Kn - 1‖ ≤ ‖y ^ K0 - 1‖ * 7⁻¹ ^ v := hpow
    _ ≤ 7⁻¹ * 7⁻¹ ^ v := by gcongr
    _ < 1 * 7⁻¹ ^ v := mul_lt_mul_of_pos_right (by norm_num) hv
    _ = 7⁻¹ ^ v := one_mul _

/-! ## The estimate -/

/-- The Nahm equations combine to `(y(1 - x))^{2Nd} y^K = (xy)^{2Nd+2Md} (1 - y)^{2Nd}`. -/
theorem nahm_identity {N M d : ℕ} {n : ℤ} {x y : C7} (hy0 : y ≠ 0)
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N)) :
    (y * (1 - x)) ^ (2 * N * d) * y ^ (2 * n * N + 4 * M * d : ℤ) =
      (x * y) ^ (2 * N * d + 2 * M * d) * (1 - y) ^ (2 * N * d) := by
  have E1d : (1 - x) ^ (2 * N * d) * y ^ (2 * M * d) = x ^ (2 * N * d) := by
    have h := congrArg (· ^ d) E1
    simp only at h
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h
    exact h
  have hK : y ^ (2 * n * N + 4 * M * d : ℤ) = y ^ (2 * n * N) * y ^ (4 * M * d) := by
    rw [show (2 * n * N + 4 * M * d : ℤ) = 2 * n * N + ((4 * M * d : ℕ) : ℤ) by push_cast; ring,
      zpow_add₀ hy0, zpow_natCast]
  rw [hK, ← E2, mul_pow y (1 - x)]
  linear_combination
    (y ^ (2 * N * d) * (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) * y ^ (2 * M * d)) * E1d

/-- **Lemma (the flat locus is approached slowly).** At a point where `x, 1 - x, y, 1 - y` are
units and `xy ≡ 1`, either `xy = 1` or `‖xy - 1‖ < ‖2nN + 4Md‖ = ‖τ + 2h‖`. -/
theorem flat_extra {N M d : ℕ} {n : ℤ} (hN : Nat.Coprime 7 N) (hd : Nat.Coprime 7 d)
    (hM : 7 ∣ M) (hn : (7 : ℤ) ∣ n) {x y : C7} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h1y : ‖1 - y‖ = 1)
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hη : ‖x * y - 1‖ < 1) :
    x * y = 1 ∨ ‖x * y - 1‖ < ‖((2 * n * N + 4 * M * d : ℤ) : C7)‖ := by
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy; exact zero_ne_one hy
  have h1y0 : (1 : C7) - y ≠ 0 := fun h => by rw [h, norm_zero] at h1y; exact zero_ne_one h1y
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have h2Nd : 1 ≤ 2 * N * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hd0)
  have hNn : ‖(N : C7)‖ = 1 := C7.norm_natCast_eq_one hN
  have hdn : ‖(d : C7)‖ = 1 := C7.norm_natCast_eq_one hd
  have h2n : ‖(2 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 2) (by decide)
  have hId := nahm_identity hy0 E1 E2
  obtain ⟨K, hKdef⟩ : ∃ K : ℤ, K = 2 * n * N + 4 * M * d := ⟨_, rfl⟩
  rw [← hKdef] at hId ⊢
  obtain ⟨η, hηdef⟩ : ∃ η : C7, η = x * y - 1 := ⟨_, rfl⟩
  rw [← hηdef] at hη
  obtain ⟨u1, hu1def⟩ : ∃ u : C7, u = η * (1 - y)⁻¹ := ⟨_, rfl⟩
  have hI : (1 - y) * (1 - y)⁻¹ = 1 := mul_inv_cancel₀ h1y0
  have hyx : y * (1 - x) = -((1 - y) * (1 + u1)) := by
    rw [hu1def]
    linear_combination η * hI + hηdef
  have hxy : x * y = 1 + η := by rw [hηdef]; ring
  rw [hyx, Even.neg_pow (show Even (2 * N * d) from ⟨N * d, by ring⟩), mul_pow, hxy] at hId
  have hcan : (1 + u1) ^ (2 * N * d) * y ^ K = (1 + η) ^ (2 * N * d + 2 * M * d) := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * N * d) h1y0)
    linear_combination hId
  have hu1n : ‖u1‖ = ‖η‖ := by rw [hu1def, norm_mul, norm_inv, h1y, inv_one, mul_one]
  have hq : ‖1 + u1‖ = 1 := by
    have h := nadd_of_lt (x := 1) (y := u1) (by rw [norm_one, hu1n]; exact hη)
    rwa [norm_one] at h
  obtain ⟨S1, hS1, eS1⟩ := binom 1 u1 (by simp) (by rw [hu1n]; exact hη.le) h2Nd
  obtain ⟨S2, hS2, eS2⟩ := binom 1 η (by simp) hη.le (n := 2 * N * d + 2 * M * d)
    (le_add_right h2Nd)
  push_cast at eS1 eS2
  simp only [one_pow, mul_one] at eS1 eS2
  -- `(1 + u₁)^{2Nd}(1 - y^K) = ηc + η²S`
  have hA : (1 + u1) ^ (2 * N * d) * (1 - y ^ K) =
      η * (2 * (N : C7) * d * (1 - y)⁻¹ - 2 * N * d - 2 * M * d) +
        η ^ 2 * (S1 * ((1 - y)⁻¹) ^ 2 - S2) := by
    linear_combination (-1 : C7) * hcan + eS1 - eS2 +
      (2 * (N : C7) * d + S1 * (u1 + η * (1 - y)⁻¹)) * hu1def
  have hc : ‖2 * (N : C7) * d * (1 - y)⁻¹ - 2 * N * d - 2 * M * d‖ = 1 := by
    have e : 2 * (N : C7) * d * (1 - y)⁻¹ - 2 * N * d - 2 * M * d =
        2 * (N : C7) * d * (y * (1 - y)⁻¹) + -(((2 * M * d : ℕ) : C7)) := by
      push_cast
      linear_combination (2 * (N : C7) * d) * hI
    have h1 : ‖2 * (N : C7) * d * (y * (1 - y)⁻¹)‖ = 1 := by
      simp only [norm_mul, norm_inv, h2n, hNn, hdn, hy, h1y]
      norm_num
    have h2 : ‖-(((2 * M * d : ℕ) : C7))‖ < 1 := by
      rw [norm_neg]
      exact (norm_nat_dvd7 (Dvd.dvd.mul_right (Dvd.dvd.mul_left hM 2) d)).trans_lt
        (by norm_num)
    rw [e, nadd_of_lt (x := 2 * (N : C7) * d * (y * (1 - y)⁻¹)) (y := -(((2 * M * d : ℕ) : C7)))
      (by rw [h1]; exact h2), h1]
  have hS : ‖S1 * ((1 - y)⁻¹) ^ 2 - S2‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine nle_add ?_ (by rw [norm_neg]; exact hS2)
    rw [norm_mul, norm_pow, norm_inv, h1y, inv_one, one_pow, mul_one]
    exact hS1
  by_cases hη0 : η = 0
  · left
    linear_combination hη0 - hηdef
  right
  rw [← hηdef]
  have hpos : 0 < ‖η‖ := norm_pos_iff.mpr hη0
  have hAn : ‖η * (2 * (N : C7) * d * (1 - y)⁻¹ - 2 * N * d - 2 * M * d) +
      η ^ 2 * (S1 * ((1 - y)⁻¹) ^ 2 - S2)‖ = ‖η‖ := by
    have hlin : ‖η * (2 * (N : C7) * d * (1 - y)⁻¹ - 2 * N * d - 2 * M * d)‖ = ‖η‖ := by
      rw [norm_mul, hc, mul_one]
    have hsq : ‖η ^ 2 * (S1 * ((1 - y)⁻¹) ^ 2 - S2)‖ < ‖η‖ := by
      rw [norm_mul, norm_pow]
      calc ‖η‖ ^ 2 * ‖S1 * ((1 - y)⁻¹) ^ 2 - S2‖ ≤ ‖η‖ ^ 2 * 1 := by gcongr
        _ = ‖η‖ * ‖η‖ := by ring
        _ < ‖η‖ * 1 := mul_lt_mul_of_pos_left hη hpos
        _ = ‖η‖ := mul_one _
    rw [nadd_of_lt (x := η * (2 * (N : C7) * d * (1 - y)⁻¹ - 2 * N * d - 2 * M * d))
      (y := η ^ 2 * (S1 * ((1 - y)⁻¹) ^ 2 - S2)) (by rw [hlin]; exact hsq), hlin]
  have hyK : ‖y ^ K - 1‖ = ‖η‖ := by
    have h := congrArg norm hA
    rw [hAn, norm_mul, norm_pow, hq, one_pow, one_mul, norm_sub_rev] at h
    exact h
  by_cases hK0 : K = 0
  · exfalso
    rw [hK0, zpow_zero, sub_self, norm_zero] at hyK
    linarith
  rw [← hyK]
  exact teich_bound hN hd hM hn hy E1 E2 (by rw [← hηdef]; exact hη) hK0 (by rw [hyK]; exact hη)

end FlatExtra

end NahmDR
