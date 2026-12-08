import NahmDR.Wst2
import NahmDR.Soft22

/-!
# The local lengths at the determinant points with `b ≡ 0`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.9:

> When `b = 0` in the residue field and `h` is a unit, `Y = -d` on `D = 0` and
> `V(D) = hY(1 + Y) ≠ 0`, giving length two. … At a rank-zero point `b = h = d + Y = 0`, the two
> equations have independent nonzero quadratic initial forms in the two coordinates. The initial
> ideal contains `(u², v²)`, so the length is at most four.

Let `A = (a b; b d)` have entries `α/m, β/m, δ/m` with `7 ∤ m`, and `7 ∣ β`. The Nahm equations are
`(1 - x)^m = x^α y^β`, `(1 - y)^m = x^β y^δ`. Let `S` be a finite set of solutions in the residue
disc of an integral base point `(x₀, y₀)`, with `x₀, 1 - x₀, y₀, 1 - y₀` units of `ℤ₇` and
`X₀ = x₀/(1 - x₀)`, `Y₀ = y₀/(1 - y₀)`. With `x = x₀(1 + s)`, `y = y₀(1 + t)` the equations
become `F₁ = F₂ = 0`, where (`NF`, `NG`)

  `F₁ = K₁ (1 - X₀ S)^m (1 + S)^{-α} (1 + T)^{-β} - 1`,
  `F₂ = K₂ (1 - Y₀ T)^m (1 + T)^{-δ} (1 + S)^{-β} - 1`,

with `K₁ = (1 - x₀)^m x₀^{-α} y₀^{-β}`, `K₂ = (1 - y₀)^m y₀^{-δ} x₀^{-β}` (`point_facts`). Every
solution forces `K₁ ≡ K₂ ≡ 1` (`K_near_one_NF`). The coefficients modulo `7`: the `S`-coefficients
of `F₁` are `K₁ c_k (1 + T)^{-β} - [k = 0]` with `(1 + T)^{-β} ≡ 1` modulo `(7, T⁷)` (as `7 ∣ β`),
`c₁ = -(α + m X₀)` and `2 c₂ ≡ α (1 + X₀)` when `c₁ ≡ 0` (`coeff_P1`, `P1_c2_unit`).

* `fold_count`: if `α + m X₀` (that is `m h`) is a unit and `δ + m Y₀` (`m j`) is small, with
  `d` a unit, there are at most two solutions (`Wst2.count_one`).
* `rank_zero_count`: if `α + m X₀` and `δ + m Y₀` are small, with `a, d` units, there are at most
  four solutions (`Wst2.count_two`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open PowerSeries IsLocalRing NahmDR.Strassmann NahmDR.Gauss7 NahmDR.Branch7 NahmDR.Soft22
  NahmDR.Wst2

namespace NahmDR.B0Loc

/-! ## `ℤ₇` -/

theorem mem_max_iff (x : ℤ_[7]) : x ∈ maximalIdeal ℤ_[7] ↔ ‖x‖ < 1 := by
  rw [mem_maximalIdeal, PadicInt.mem_nonunits]

theorem norm_add_of_lt {a b : ℤ_[7]} (h : ‖a‖ < ‖b‖) : ‖a + b‖ = ‖b‖ := by
  rw [PadicInt.norm_add_eq_max_of_ne (ne_of_lt h), max_eq_right (le_of_lt h)]

theorem norm_natZ {n : ℕ} (hn : Nat.Coprime 7 n) : ‖(n : ℤ_[7])‖ = 1 := by
  rw [← norm_ιC, map_natCast]
  exact C7.norm_natCast_eq_one hn

theorem norm_two : ‖(2 : ℤ_[7])‖ = 1 := by
  have h := norm_natZ (n := 2) (by decide)
  rwa [Nat.cast_ofNat] at h

theorem choose_one' (r : ℤ_[7]) : Ring.choose r 1 = r := by
  have h := choose_absorb r 0
  rw [Nat.cast_zero, zero_add, one_mul, Ring.choose_zero_right, mul_one] at h
  exact h

theorem choose_two' (r : ℤ_[7]) : 2 * Ring.choose r 2 = r * (r - 1) := by
  have h := choose_absorb r 1
  rw [choose_one' (r - 1), Nat.cast_one] at h
  have e2 : (1 : ℤ_[7]) + 1 = 2 := by norm_num
  rw [e2] at h
  exact h

/-- The binomial coefficients `(e choose j)`, `1 ≤ j ≤ 6`, of a small exponent are small. -/
theorem choose_small {e : ℤ_[7]} (he : ‖e‖ < 1) {j : ℕ} (hj1 : 1 ≤ j) (hj7 : j < 7) :
    ‖Ring.choose e j‖ < 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have h := choose_absorb e n
  have hn : ‖((n : ℤ_[7]) + 1)‖ = 1 := by
    have e1 : ((n : ℤ_[7]) + 1) = ((n + 1 : ℕ) : ℤ_[7]) := (Nat.cast_succ n).symm
    rw [e1]
    refine norm_natZ ?_
    have hn6 : n < 6 := by omega
    interval_cases n <;> decide
  have h2 := congrArg norm h
  rw [norm_mul, norm_mul, hn, one_mul] at h2
  rw [h2]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) he

theorem two_choose_two : ∀ m : ℕ,
    (2 : ℤ_[7]) * (m.choose 2 : ℤ_[7]) = (m : ℤ_[7]) * ((m : ℤ_[7]) - 1)
  | 0 => by
    rw [show Nat.choose 0 2 = 0 from rfl]
    simp
  | n + 1 => by
    have ih := two_choose_two n
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast
    linear_combination ih

/-! ## The series -/

theorem coeff_binom (e : ℤ_[7]) (j : ℕ) :
    coeff j (binomialSeries ℤ_[7] e) = Ring.choose e j := by
  rw [binomialSeries_coeff, smul_eq_mul, mul_one]

/-- `K (1 - X₀ X)^m (1 + X)^e`, a series over `ℤ₇`. -/
def P1 (K X0 : ℤ_[7]) (m : ℕ) (e : ℤ_[7]) : A7 :=
  C K * ((1 - C X0 * X) ^ m * binomialSeries ℤ_[7] e)

theorem coeff_P1 (K X0 : ℤ_[7]) (m : ℕ) (e : ℤ_[7]) :
    coeff 0 (P1 K X0 m e) = K ∧ coeff 1 (P1 K X0 m e) = K * (e - m * X0) ∧
      2 * coeff 2 (P1 K X0 m e) =
        K * (e * (e - 1) - 2 * m * X0 * e + m * (m - 1) * X0 ^ 2) := by
  have hu0 : coeff 0 (1 - C X0 * X : A7) = 1 := by simp [coeff_one, coeff_X]
  have hu1 : coeff 1 (1 - C X0 * X : A7) = -X0 := by simp [coeff_one, coeff_X]
  have hu2 : coeff 2 (1 - C X0 * X : A7) = 0 := by simp [coeff_one, coeff_X]
  obtain ⟨p0, p1, p2⟩ := NahmDR.TCount.coeff_pow_of_one (1 - C X0 * X : A7) hu0 m
  rw [hu1] at p1 p2
  rw [hu2] at p2
  have b0 := coeff_binom e 0
  have b1 := coeff_binom e 1
  have b2 := coeff_binom e 2
  rw [Ring.choose_zero_right] at b0
  rw [choose_one'] at b1
  have c2 := choose_two' e
  have m2 := two_choose_two m
  refine ⟨?_, ?_, ?_⟩
  · rw [P1, coeff_C_mul, NahmDR.TCount.coeff_zero_mul', p0, b0, mul_one, mul_one]
  · rw [P1, coeff_C_mul, NahmDR.TCount.coeff_one_mul', p0, p1, b0, b1]
    ring
  · rw [P1, coeff_C_mul, NahmDR.TCount.coeff_two_mul', p0, p1, p2, b0, b1, b2]
    linear_combination K * c2 + K * X0 ^ 2 * m2

/-- The first Nahm equation: `K (1 - X₀ S)^m (1 + S)^{e₁} (1 + T)^{e₂} - 1`. -/
def NF (K X0 : ℤ_[7]) (m : ℕ) (e1 e2 : ℤ_[7]) : PowerSeries A7 :=
  PowerSeries.map (C : ℤ_[7] →+* A7) (P1 K X0 m e1) * C (binomialSeries ℤ_[7] e2) - 1

/-- The second Nahm equation: `K (1 - Y₀ T)^m (1 + T)^{e₁} (1 + S)^{e₂} - 1`. -/
def NG (K Y0 : ℤ_[7]) (m : ℕ) (e1 e2 : ℤ_[7]) : PowerSeries A7 :=
  C (P1 K Y0 m e1) * PowerSeries.map (C : ℤ_[7] →+* A7) (binomialSeries ℤ_[7] e2) - 1

theorem coeff_NF (K X0 : ℤ_[7]) (m : ℕ) (e1 e2 : ℤ_[7]) (k : ℕ) :
    coeff k (NF K X0 m e1 e2) =
      C (coeff k (P1 K X0 m e1)) * binomialSeries ℤ_[7] e2 - (if k = 0 then 1 else 0) := by
  rw [NF, map_sub, coeff_mul_C, coeff_map, coeff_one]

theorem coeff_NG_zero (K Y0 : ℤ_[7]) (m : ℕ) (e1 e2 : ℤ_[7]) :
    coeff 0 (NG K Y0 m e1 e2) = P1 K Y0 m e1 - 1 := by
  rw [NG, map_sub, coeff_C_mul, coeff_map, coeff_binom, Ring.choose_zero_right, map_one,
    mul_one, coeff_one, if_pos rfl]

/-! ## Evaluation -/

theorem ev2_mapC (s t : O7) (hs : ‖(s : C7)‖ < 1) (ht : ‖(t : C7)‖ < 1) (f : A7) :
    ev2 s t hs ht (PowerSeries.map (C : ℤ_[7] →+* A7) f) = evZ s hs f := by
  have hc : (evZ t ht).comp (C : ℤ_[7] →+* A7) = ιZ := RingHom.ext fun c => evZ_C t ht c
  have h1 : ev2 s t hs ht (PowerSeries.map (C : ℤ_[7] →+* A7) f) =
      evO s hs (PowerSeries.map ιZ f) := by
    rw [ev2, RingHom.comp_apply,
      ← RingHom.comp_apply (PowerSeries.map (evZ t ht)) (PowerSeries.map (C : ℤ_[7] →+* A7)) f,
      ← PowerSeries.map_comp, hc]
  rw [h1]
  apply Subtype.ext
  rw [coe_evO_eq_ev, evZ, coe_eval₂Hom_eq_ev _ hs]
  congr 1

theorem coe_evZ_binom (s : O7) (hs : ‖(s : C7)‖ < 1) (e : ℤ_[7]) :
    ((evZ s hs (binomialSeries ℤ_[7] e) : O7) : C7) = cbr e hs := rfl

theorem ev2_NF (K X0 : ℤ_[7]) (m : ℕ) (e1 e2 : ℤ_[7]) (s t : O7) (hs : ‖(s : C7)‖ < 1)
    (ht : ‖(t : C7)‖ < 1) :
    ev2 s t hs ht (NF K X0 m e1 e2) =
      ιZ K * ((1 - ιZ X0 * s) ^ m * evZ s hs (binomialSeries ℤ_[7] e1)) *
        evZ t ht (binomialSeries ℤ_[7] e2) - 1 := by
  rw [NF, map_sub, map_one, map_mul, ev2_mapC, ev2_C, P1, map_mul, evZ_C, map_mul, map_pow,
    map_sub, map_one, map_mul, evZ_C, evZ_X]

theorem ev2_NG (K Y0 : ℤ_[7]) (m : ℕ) (e1 e2 : ℤ_[7]) (s t : O7) (hs : ‖(s : C7)‖ < 1)
    (ht : ‖(t : C7)‖ < 1) :
    ev2 s t hs ht (NG K Y0 m e1 e2) =
      ιZ K * ((1 - ιZ Y0 * t) ^ m * evZ t ht (binomialSeries ℤ_[7] e1)) *
        evZ s hs (binomialSeries ℤ_[7] e2) - 1 := by
  rw [NG, map_sub, map_one, map_mul, ev2_C, ev2_mapC, P1, map_mul, evZ_C, map_mul, map_pow,
    map_sub, map_one, map_mul, evZ_C, evZ_X]

theorem coe_ev2_NF (K X0 : ℤ_[7]) (m : ℕ) (e1 e2 : ℤ_[7]) (s t : O7) (hs : ‖(s : C7)‖ < 1)
    (ht : ‖(t : C7)‖ < 1) :
    ((ev2 s t hs ht (NF K X0 m e1 e2) : O7) : C7) =
      ιC K * ((1 - ιC X0 * (s : C7)) ^ m * cbr e1 hs) * cbr e2 ht - 1 := by
  rw [ev2_NF]
  simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    OneMemClass.coe_one]
  rfl

theorem coe_ev2_NG (K Y0 : ℤ_[7]) (m : ℕ) (e1 e2 : ℤ_[7]) (s t : O7) (hs : ‖(s : C7)‖ < 1)
    (ht : ‖(t : C7)‖ < 1) :
    ((ev2 s t hs ht (NG K Y0 m e1 e2) : O7) : C7) =
      ιC K * ((1 - ιC Y0 * (t : C7)) ^ m * cbr e1 ht) * cbr e2 hs - 1 := by
  rw [ev2_NG]
  simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    OneMemClass.coe_one]
  rfl

/-! ## The constants -/

theorem exists_K (x0 y0 : ℤ_[7]) (nx0 : ‖x0‖ = 1) (ny0 : ‖y0‖ = 1) (n1x0 : ‖1 - x0‖ = 1)
    (m : ℕ) (α β : ℤ) :
    ∃ K : ℤ_[7], ιC K = (1 - ιC x0) ^ m * ιC x0 ^ (-α) * ιC y0 ^ (-β) ∧ ‖K‖ = 1 := by
  obtain ⟨k, hk⟩ : ∃ k : ℚ_[7],
      k = (1 - (x0 : ℚ_[7])) ^ m * (x0 : ℚ_[7]) ^ (-α) * (y0 : ℚ_[7]) ^ (-β) := ⟨_, rfl⟩
  have hval : ιQ k = (1 - ιC x0) ^ m * ιC x0 ^ (-α) * ιC y0 ^ (-β) := by
    show ιQ k = (1 - ιQ (x0 : ℚ_[7])) ^ m * ιQ (x0 : ℚ_[7]) ^ (-α) * ιQ (y0 : ℚ_[7]) ^ (-β)
    rw [hk, map_mul, map_mul, map_pow, map_zpow₀, map_zpow₀, map_sub, map_one]
  have n1 : ‖1 - ιC x0‖ = 1 := by
    rw [← map_one ιC, ← map_sub, norm_ιC]
    exact n1x0
  have n2 : ‖ιC x0‖ = 1 := by rw [norm_ιC]; exact nx0
  have n3 : ‖ιC y0‖ = 1 := by rw [norm_ιC]; exact ny0
  have nk : ‖k‖ = 1 := by
    rw [← norm_ιQ, hval, norm_mul, norm_mul, norm_pow, norm_zpow, norm_zpow, n1, n2, n3, one_pow,
      one_zpow, one_zpow, mul_one, mul_one]
  refine ⟨⟨k, le_of_eq nk⟩, ?_, nk⟩
  exact hval

/-! ## Points -/

/-- A point of the closed unit disc of `ℂ₇` as an element of `O₇` (zero elsewhere). -/
def toO (z : C7) : O7 := if h : ‖z‖ ≤ 1 then ⟨z, mem_O7.mpr h⟩ else 0

theorem coe_toO {z : C7} (h : ‖z‖ ≤ 1) : ((toO z : O7) : C7) = z := by
  rw [toO, dif_pos h]

theorem small_dev {x x0 : C7} (hx0 : ‖x0‖ = 1) (cx : ‖x - x0‖ < 1) : ‖x / x0 - 1‖ < 1 := by
  have hx00 : x0 ≠ 0 := fun h => by rw [h, norm_zero] at hx0; exact zero_ne_one hx0
  have e : x / x0 - 1 = (x - x0) / x0 := by field_simp
  rw [e, norm_div, hx0, div_one]
  exact cx

theorem norm_of_close {x x0 : C7} (hx0 : ‖x0‖ = 1) (cx : ‖x - x0‖ < 1) : ‖x‖ = 1 := by
  have h : ‖x - x0‖ < ‖x0‖ := by rw [hx0]; exact cx
  have e : x = x0 + (x - x0) := by ring
  rw [e, NahmDR.Chart1.ultra_norm_add_of_lt h, hx0]

/-- The value of the Nahm series at the deviations of a solution is zero. -/
theorem nahm_zero {m : ℕ} {α β : ℤ} {x0 y0 X0 x y K : C7} (hx0 : x0 ≠ 0) (hy0 : y0 ≠ 0)
    (h1x0 : 1 - x0 ≠ 0) (hX0 : X0 * (1 - x0) = x0)
    (hK : K = (1 - x0) ^ m * x0 ^ (-α) * y0 ^ (-β)) (hx : x ≠ 0) (hy : y ≠ 0)
    (E : (1 - x) ^ m = x ^ α * y ^ β) :
    K * ((1 - X0 * (x / x0 - 1)) ^ m * (1 + (x / x0 - 1)) ^ (-α)) * (1 + (y / y0 - 1)) ^ (-β) -
      1 = 0 := by
  have e1 : 1 + (x / x0 - 1) = x / x0 := by ring
  have e1' : 1 + (y / y0 - 1) = y / y0 := by ring
  have hxx : x0 * (x / x0) = x := by field_simp
  have e2 : 1 - X0 * (x / x0 - 1) = (1 - x) / (1 - x0) := by
    rw [eq_div_iff h1x0]
    linear_combination (-(x / x0 - 1)) * hX0 - hxx
  have h1 : (1 - x0) ^ m ≠ 0 := pow_ne_zero _ h1x0
  have h2 : x0 ^ α ≠ 0 := zpow_ne_zero _ hx0
  have h3 : y0 ^ β ≠ 0 := zpow_ne_zero _ hy0
  have h4 : x ^ α ≠ 0 := zpow_ne_zero _ hx
  have h5 : y ^ β ≠ 0 := zpow_ne_zero _ hy
  rw [e1, e1', e2, hK, div_pow, E, div_zpow, div_zpow]
  simp only [zpow_neg]
  field_simp
  ring

theorem pu_pow {w : C7} (hw : ‖w - 1‖ < 1) : ∀ n : ℕ, ‖w ^ n - 1‖ < 1
  | 0 => by rw [pow_zero, sub_self, norm_zero]; norm_num
  | n + 1 => by rw [pow_succ]; exact pu_mul (pu_pow hw n) hw

theorem near_one_of {K u : C7} (hK : ‖K‖ ≤ 1) (hu : ‖u - 1‖ < 1) (h : K * u - 1 = 0) :
    ‖K - 1‖ < 1 := by
  have e : K - 1 = K * (1 - u) := by linear_combination h
  rw [e, norm_mul]
  have h1 : ‖1 - u‖ < 1 := by rw [norm_sub_rev]; exact hu
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hK) h1

/-- A solution forces `K₁ ≡ 1`. -/
theorem K_near_one_NF {K X0 : ℤ_[7]} {m : ℕ} {e1 e2 : ℤ_[7]} {s t : O7}
    (hs : ‖(s : C7)‖ < 1) (ht : ‖(t : C7)‖ < 1) (h : ev2 s t hs ht (NF K X0 m e1 e2) = 0) :
    ‖K - 1‖ < 1 := by
  have hc := congrArg (fun z : O7 => (z : C7)) h
  simp only [coe_ev2_NF, ZeroMemClass.coe_zero] at hc
  have hw : ‖(1 - ιC X0 * (s : C7)) - 1‖ < 1 := by
    rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_ιC]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one X0)) hs
  have hu := pu_mul (pu_mul (pu_pow hw m) (cbr_pu e1 hs)) (cbr_pu e2 ht)
  have hK : ‖ιC K‖ ≤ 1 := by rw [norm_ιC]; exact PadicInt.norm_le_one K
  have h1 := near_one_of hK hu (by linear_combination hc)
  rw [← norm_ιC, map_sub, map_one]
  exact h1

/-- A solution forces `K₂ ≡ 1`. -/
theorem K_near_one_NG {K Y0 : ℤ_[7]} {m : ℕ} {e1 e2 : ℤ_[7]} {s t : O7}
    (hs : ‖(s : C7)‖ < 1) (ht : ‖(t : C7)‖ < 1) (h : ev2 s t hs ht (NG K Y0 m e1 e2) = 0) :
    ‖K - 1‖ < 1 := by
  have hc := congrArg (fun z : O7 => (z : C7)) h
  simp only [coe_ev2_NG, ZeroMemClass.coe_zero] at hc
  have hw : ‖(1 - ιC Y0 * (t : C7)) - 1‖ < 1 := by
    rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_ιC]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one Y0)) ht
  have hu := pu_mul (pu_mul (pu_pow hw m) (cbr_pu e1 ht)) (cbr_pu e2 hs)
  have hK : ‖ιC K‖ ≤ 1 := by rw [norm_ιC]; exact PadicInt.norm_le_one K
  have h1 := near_one_of hK hu (by linear_combination hc)
  rw [← norm_ιC, map_sub, map_one]
  exact h1

/-- **A solution is a zero of both series.** -/
theorem point_facts {m : ℕ} {α β δ : ℤ} {x0 y0 X0 Y0 K1 K2 : ℤ_[7]}
    (nx0 : ‖x0‖ = 1) (ny0 : ‖y0‖ = 1) (n1x0 : ‖1 - x0‖ = 1) (n1y0 : ‖1 - y0‖ = 1)
    (hX0 : X0 * (1 - x0) = x0) (hY0 : Y0 * (1 - y0) = y0)
    (hK1 : ιC K1 = (1 - ιC x0) ^ m * ιC x0 ^ (-α) * ιC y0 ^ (-β))
    (hK2 : ιC K2 = (1 - ιC y0) ^ m * ιC y0 ^ (-δ) * ιC x0 ^ (-β))
    {x y : C7} (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (cx : ‖x - ιC x0‖ < 1) (cy : ‖y - ιC y0‖ < 1) :
    ∃ (hs : ‖((toO (x / ιC x0 - 1) : O7) : C7)‖ < 1)
      (ht : ‖((toO (y / ιC y0 - 1) : O7) : C7)‖ < 1),
      ev2 (toO (x / ιC x0 - 1)) (toO (y / ιC y0 - 1)) hs ht
          (NF K1 X0 m ((-α : ℤ) : ℤ_[7]) ((-β : ℤ) : ℤ_[7])) = 0 ∧
        ev2 (toO (x / ιC x0 - 1)) (toO (y / ιC y0 - 1)) hs ht
          (NG K2 Y0 m ((-δ : ℤ) : ℤ_[7]) ((-β : ℤ) : ℤ_[7])) = 0 := by
  have n2 : ‖ιC x0‖ = 1 := by rw [norm_ιC]; exact nx0
  have n3 : ‖ιC y0‖ = 1 := by rw [norm_ιC]; exact ny0
  have n1 : ‖1 - ιC x0‖ = 1 := by
    rw [← map_one ιC, ← map_sub, norm_ιC]
    exact n1x0
  have n1' : ‖1 - ιC y0‖ = 1 := by
    rw [← map_one ιC, ← map_sub, norm_ιC]
    exact n1y0
  have ne : ∀ {z : C7}, ‖z‖ = 1 → z ≠ 0 := fun {z} hz h => by
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  have sx := small_dev n2 cx
  have sy := small_dev n3 cy
  have es : ((toO (x / ιC x0 - 1) : O7) : C7) = x / ιC x0 - 1 := coe_toO sx.le
  have et : ((toO (y / ιC y0 - 1) : O7) : C7) = y / ιC y0 - 1 := coe_toO sy.le
  have hs : ‖((toO (x / ιC x0 - 1) : O7) : C7)‖ < 1 := by rw [es]; exact sx
  have ht : ‖((toO (y / ιC y0 - 1) : O7) : C7)‖ < 1 := by rw [et]; exact sy
  have hx : x ≠ 0 := ne (norm_of_close n2 cx)
  have hy : y ≠ 0 := ne (norm_of_close n3 cy)
  have hX0C : ιC X0 * (1 - ιC x0) = ιC x0 := by
    have h := congrArg ιC hX0
    rwa [map_mul, map_sub, map_one] at h
  have hY0C : ιC Y0 * (1 - ιC y0) = ιC y0 := by
    have h := congrArg ιC hY0
    rwa [map_mul, map_sub, map_one] at h
  refine ⟨hs, ht, ?_, ?_⟩
  · apply Subtype.ext
    rw [coe_ev2_NF, cbr_int, cbr_int, es, et, ZeroMemClass.coe_zero]
    exact nahm_zero (ne n2) (ne n3) (ne n1) hX0C hK1 hx hy E1
  · apply Subtype.ext
    rw [coe_ev2_NG, cbr_int, cbr_int, es, et, ZeroMemClass.coe_zero]
    exact nahm_zero (ne n3) (ne n2) (ne n1') hY0C hK2 hy hx (by rw [E2, mul_comm])

/-! ## The coefficients -/

theorem J_zero {K e : ℤ_[7]} (hK : ‖K - 1‖ < 1) (he : ‖e‖ < 1) {n : ℕ} (hn : n ≤ 7) :
    C K * binomialSeries ℤ_[7] e - 1 ∈ J n := by
  refine mem_J.mpr fun j hj => ?_
  rw [map_sub, coeff_C_mul, coeff_binom, coeff_one, mem_max_iff]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [Ring.choose_zero_right, mul_one, if_pos rfl]
    exact hK
  · rw [if_neg (show j ≠ 0 by omega), sub_zero, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _))
      (choose_small he hj0 (by omega))

theorem J_small {c e : ℤ_[7]} (hc : ‖c‖ < 1) (n : ℕ) : C c * binomialSeries ℤ_[7] e ∈ J n := by
  refine mem_J.mpr fun j hj => ?_
  rw [coeff_C_mul, coeff_binom, mem_max_iff, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) hc

theorem not_max_of {c e : ℤ_[7]} (hc : ‖c‖ = 1) :
    C c * binomialSeries ℤ_[7] e ∉ maximalIdeal A7 := by
  rw [PSAdic.mem_maximalIdeal_iff, ← coeff_zero_eq_constantCoeff_apply, coeff_C_mul, coeff_binom,
    Ring.choose_zero_right, mul_one, mem_max_iff, hc]
  exact lt_irrefl 1

theorem P1_c1_small {K X0 : ℤ_[7]} {m : ℕ} {α : ℤ} (hE : ‖(α : ℤ_[7]) + m * X0‖ < 1) :
    ‖coeff 1 (P1 K X0 m ((-α : ℤ) : ℤ_[7]))‖ < 1 := by
  rw [(coeff_P1 K X0 m _).2.1]
  have e : K * (((-α : ℤ) : ℤ_[7]) - m * X0) = -(K * ((α : ℤ_[7]) + m * X0)) := by
    push_cast
    ring
  rw [e, norm_neg, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one K)) hE

theorem P1_c1_unit {K X0 : ℤ_[7]} {m : ℕ} {α : ℤ} (hK : ‖K‖ = 1)
    (hE : ‖(α : ℤ_[7]) + m * X0‖ = 1) : ‖coeff 1 (P1 K X0 m ((-α : ℤ) : ℤ_[7]))‖ = 1 := by
  rw [(coeff_P1 K X0 m _).2.1]
  have e : K * (((-α : ℤ) : ℤ_[7]) - m * X0) = -(K * ((α : ℤ_[7]) + m * X0)) := by
    push_cast
    ring
  rw [e, norm_neg, norm_mul, hK, hE, one_mul]

theorem P1_c2_unit {K X0 : ℤ_[7]} {m : ℕ} {α : ℤ} (hK : ‖K‖ = 1) (hα : ‖(α : ℤ_[7])‖ = 1)
    (h1X : ‖1 + X0‖ = 1) (hE : ‖(α : ℤ_[7]) + m * X0‖ < 1) :
    ‖coeff 2 (P1 K X0 m ((-α : ℤ) : ℤ_[7]))‖ = 1 := by
  obtain ⟨-, -, h2⟩ := coeff_P1 K X0 m ((-α : ℤ) : ℤ_[7])
  have e : 2 * coeff 2 (P1 K X0 m ((-α : ℤ) : ℤ_[7])) =
      K * ((((α : ℤ_[7]) + m * X0) ^ 2 - X0 * ((α : ℤ_[7]) + m * X0)) +
        (α : ℤ_[7]) * (1 + X0)) := by
    rw [h2]
    push_cast
    ring
  have hsmall : ‖((α : ℤ_[7]) + m * X0) ^ 2 - X0 * ((α : ℤ_[7]) + m * X0)‖ < 1 := by
    have e' : ((α : ℤ_[7]) + m * X0) ^ 2 - X0 * ((α : ℤ_[7]) + m * X0) =
        ((α : ℤ_[7]) + m * X0) * (((α : ℤ_[7]) + m * X0) - X0) := by ring
    rw [e', norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) hE
  have hmain : ‖(α : ℤ_[7]) * (1 + X0)‖ = 1 := by rw [norm_mul, hα, h1X, one_mul]
  have hlt : ‖((α : ℤ_[7]) + m * X0) ^ 2 - X0 * ((α : ℤ_[7]) + m * X0)‖ <
      ‖(α : ℤ_[7]) * (1 + X0)‖ := by
    rw [hmain]
    exact hsmall
  have hsum : ‖(((α : ℤ_[7]) + m * X0) ^ 2 - X0 * ((α : ℤ_[7]) + m * X0)) +
      (α : ℤ_[7]) * (1 + X0)‖ = 1 := by
    rw [norm_add_of_lt hlt, hmain]
  have h := congrArg norm e
  rw [norm_mul, norm_mul, norm_two, one_mul, hK, one_mul, hsum] at h
  exact h

theorem one_add_unit {x0 X0 : ℤ_[7]} (n1x0 : ‖1 - x0‖ = 1) (hX0 : X0 * (1 - x0) = x0) :
    ‖1 + X0‖ = 1 := by
  have e : (1 + X0) * (1 - x0) = 1 := by linear_combination hX0
  have h := congrArg norm e
  rwa [norm_mul, n1x0, mul_one, norm_one] at h

/-! ## The counts -/

/-- **A rank-zero point has at most four solutions.** -/
theorem rank_zero_count {m : ℕ} {α β δ : ℤ}
    (hβ : ‖(β : ℤ_[7])‖ < 1) (hα : ‖(α : ℤ_[7])‖ = 1) (hδ : ‖(δ : ℤ_[7])‖ = 1)
    {x0 y0 X0 Y0 : ℤ_[7]} (nx0 : ‖x0‖ = 1) (ny0 : ‖y0‖ = 1) (n1x0 : ‖1 - x0‖ = 1)
    (n1y0 : ‖1 - y0‖ = 1) (hX0 : X0 * (1 - x0) = x0) (hY0 : Y0 * (1 - y0) = y0)
    (hh : ‖(α : ℤ_[7]) + m * X0‖ < 1) (hj : ‖(δ : ℤ_[7]) + m * Y0‖ < 1)
    (S : Finset (C7 × C7))
    (hS : ∀ p ∈ S, (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1 - ιC x0‖ < 1 ∧ ‖p.2 - ιC y0‖ < 1) :
    S.card ≤ 4 := by
  classical
  obtain ⟨K1, hK1, nK1⟩ := exists_K x0 y0 nx0 ny0 n1x0 m α β
  obtain ⟨K2, hK2, nK2⟩ := exists_K y0 x0 ny0 nx0 n1y0 m δ β
  have pts : ∀ p ∈ S, ∃ (hs : ‖((toO (p.1 / ιC x0 - 1) : O7) : C7)‖ < 1)
      (ht : ‖((toO (p.2 / ιC y0 - 1) : O7) : C7)‖ < 1),
      ev2 (toO (p.1 / ιC x0 - 1)) (toO (p.2 / ιC y0 - 1)) hs ht
          (NF K1 X0 m ((-α : ℤ) : ℤ_[7]) ((-β : ℤ) : ℤ_[7])) = 0 ∧
        ev2 (toO (p.1 / ιC x0 - 1)) (toO (p.2 / ιC y0 - 1)) hs ht
          (NG K2 Y0 m ((-δ : ℤ) : ℤ_[7]) ((-β : ℤ) : ℤ_[7])) = 0 := by
    intro p hp
    obtain ⟨E1, E2, cx, cy⟩ := hS p hp
    exact point_facts nx0 ny0 n1x0 n1y0 hX0 hY0 hK1 hK2 E1 E2 cx cy
  rcases S.eq_empty_or_nonempty with hS0 | ⟨p0, hp0⟩
  · rw [hS0, Finset.card_empty]
    norm_num
  obtain ⟨hs0, ht0, z1, z2⟩ := pts p0 hp0
  have hK1' : ‖K1 - 1‖ < 1 := K_near_one_NF hs0 ht0 z1
  have hK2' : ‖K2 - 1‖ < 1 := K_near_one_NG hs0 ht0 z2
  have he2 : ‖((-β : ℤ) : ℤ_[7])‖ < 1 := by rw [Int.cast_neg, norm_neg]; exact hβ
  -- the coefficient conditions
  have h0 : coeff 0 (NF K1 X0 m ((-α : ℤ) : ℤ_[7]) ((-β : ℤ) : ℤ_[7])) ∈ J 5 := by
    rw [coeff_NF, if_pos rfl, (coeff_P1 _ _ _ _).1]
    exact J_zero hK1' he2 (by norm_num)
  have h1 : coeff 1 (NF K1 X0 m ((-α : ℤ) : ℤ_[7]) ((-β : ℤ) : ℤ_[7])) ∈ J 5 := by
    rw [coeff_NF, if_neg Nat.one_ne_zero, sub_zero]
    exact J_small (P1_c1_small hh) 5
  have h2 : coeff 2 (NF K1 X0 m ((-α : ℤ) : ℤ_[7]) ((-β : ℤ) : ℤ_[7])) ∉ maximalIdeal A7 := by
    rw [coeff_NF, if_neg (show (2 : ℕ) ≠ 0 by norm_num), sub_zero]
    exact not_max_of (P1_c2_unit nK1 hα (one_add_unit n1x0 hX0) hh)
  have hg := coeff_NG_zero K2 Y0 m ((-δ : ℤ) : ℤ_[7]) ((-β : ℤ) : ℤ_[7])
  have g0 : coeff 0 (coeff 0 (NG K2 Y0 m ((-δ : ℤ) : ℤ_[7]) ((-β : ℤ) : ℤ_[7]))) ∈
      maximalIdeal ℤ_[7] := by
    rw [hg, map_sub, (coeff_P1 _ _ _ _).1, coeff_one, if_pos rfl, mem_max_iff]
    exact hK2'
  have g1 : coeff 1 (coeff 0 (NG K2 Y0 m ((-δ : ℤ) : ℤ_[7]) ((-β : ℤ) : ℤ_[7]))) ∈
      maximalIdeal ℤ_[7] := by
    rw [hg, map_sub, coeff_one, if_neg Nat.one_ne_zero, sub_zero, mem_max_iff]
    exact P1_c1_small hj
  have g2 : coeff 2 (coeff 0 (NG K2 Y0 m ((-δ : ℤ) : ℤ_[7]) ((-β : ℤ) : ℤ_[7]))) ∉
      maximalIdeal ℤ_[7] := by
    rw [hg, map_sub, coeff_one, if_neg (show (2 : ℕ) ≠ 0 by norm_num), sub_zero, mem_max_iff,
      P1_c2_unit nK2 hδ (one_add_unit n1y0 hY0) hj]
    exact lt_irrefl 1
  -- the deviations
  have hinj : Set.InjOn (fun p : C7 × C7 => (toO (p.1 / ιC x0 - 1), toO (p.2 / ιC y0 - 1)))
      (S : Set (C7 × C7)) := by
    intro p hp q hq hpq
    obtain ⟨-, -, cxp, cyp⟩ := hS p (Finset.mem_coe.mp hp)
    obtain ⟨-, -, cxq, cyq⟩ := hS q (Finset.mem_coe.mp hq)
    have n2 : ‖ιC x0‖ = 1 := by rw [norm_ιC]; exact nx0
    have n3 : ‖ιC y0‖ = 1 := by rw [norm_ιC]; exact ny0
    have h0x : ιC x0 ≠ 0 := fun h => by rw [h, norm_zero] at n2; exact zero_ne_one n2
    have h0y : ιC y0 ≠ 0 := fun h => by rw [h, norm_zero] at n3; exact zero_ne_one n3
    have e1 := congrArg (fun z : O7 × O7 => ((z.1 : O7) : C7)) hpq
    have e2 := congrArg (fun z : O7 × O7 => ((z.2 : O7) : C7)) hpq
    simp only at e1 e2
    rw [coe_toO (small_dev n2 cxp).le, coe_toO (small_dev n2 cxq).le] at e1
    rw [coe_toO (small_dev n3 cyp).le, coe_toO (small_dev n3 cyq).le] at e2
    have e1' : p.1 / ιC x0 = q.1 / ιC x0 := by linear_combination e1
    have e2' : p.2 / ιC y0 = q.2 / ιC y0 := by linear_combination e2
    exact Prod.ext ((div_left_inj' h0x).mp e1') ((div_left_inj' h0y).mp e2')
  have hcount := count_two h0 h1 h2 g0 g1 g2
    (S.image fun p : C7 × C7 => (toO (p.1 / ιC x0 - 1), toO (p.2 / ιC y0 - 1))) (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact pts p hp)
  rwa [Finset.card_image_of_injOn hinj] at hcount

/-- **A fold with `b ≡ 0` has at most two solutions.** -/
theorem fold_count {m : ℕ} {α β δ : ℤ}
    (hβ : ‖(β : ℤ_[7])‖ < 1) (hδ : ‖(δ : ℤ_[7])‖ = 1)
    {x0 y0 X0 Y0 : ℤ_[7]} (nx0 : ‖x0‖ = 1) (ny0 : ‖y0‖ = 1) (n1x0 : ‖1 - x0‖ = 1)
    (n1y0 : ‖1 - y0‖ = 1) (hX0 : X0 * (1 - x0) = x0) (hY0 : Y0 * (1 - y0) = y0)
    (hh : ‖(α : ℤ_[7]) + m * X0‖ = 1) (hj : ‖(δ : ℤ_[7]) + m * Y0‖ < 1)
    (S : Finset (C7 × C7))
    (hS : ∀ p ∈ S, (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1 - ιC x0‖ < 1 ∧ ‖p.2 - ιC y0‖ < 1) :
    S.card ≤ 2 := by
  classical
  obtain ⟨K1, hK1, nK1⟩ := exists_K x0 y0 nx0 ny0 n1x0 m α β
  obtain ⟨K2, hK2, nK2⟩ := exists_K y0 x0 ny0 nx0 n1y0 m δ β
  have pts : ∀ p ∈ S, ∃ (hs : ‖((toO (p.1 / ιC x0 - 1) : O7) : C7)‖ < 1)
      (ht : ‖((toO (p.2 / ιC y0 - 1) : O7) : C7)‖ < 1),
      ev2 (toO (p.1 / ιC x0 - 1)) (toO (p.2 / ιC y0 - 1)) hs ht
          (NF K1 X0 m ((-α : ℤ) : ℤ_[7]) ((-β : ℤ) : ℤ_[7])) = 0 ∧
        ev2 (toO (p.1 / ιC x0 - 1)) (toO (p.2 / ιC y0 - 1)) hs ht
          (NG K2 Y0 m ((-δ : ℤ) : ℤ_[7]) ((-β : ℤ) : ℤ_[7])) = 0 := by
    intro p hp
    obtain ⟨E1, E2, cx, cy⟩ := hS p hp
    exact point_facts nx0 ny0 n1x0 n1y0 hX0 hY0 hK1 hK2 E1 E2 cx cy
  rcases S.eq_empty_or_nonempty with hS0 | ⟨p0, hp0⟩
  · rw [hS0, Finset.card_empty]
    norm_num
  obtain ⟨hs0, ht0, z1, z2⟩ := pts p0 hp0
  have hK1' : ‖K1 - 1‖ < 1 := K_near_one_NF hs0 ht0 z1
  have hK2' : ‖K2 - 1‖ < 1 := K_near_one_NG hs0 ht0 z2
  have he2 : ‖((-β : ℤ) : ℤ_[7])‖ < 1 := by rw [Int.cast_neg, norm_neg]; exact hβ
  have h0 : coeff 0 (NF K1 X0 m ((-α : ℤ) : ℤ_[7]) ((-β : ℤ) : ℤ_[7])) ∈ J 3 := by
    rw [coeff_NF, if_pos rfl, (coeff_P1 _ _ _ _).1]
    exact J_zero hK1' he2 (by norm_num)
  have h1 : coeff 1 (NF K1 X0 m ((-α : ℤ) : ℤ_[7]) ((-β : ℤ) : ℤ_[7])) ∉ maximalIdeal A7 := by
    rw [coeff_NF, if_neg Nat.one_ne_zero, sub_zero]
    exact not_max_of (P1_c1_unit nK1 hh)
  have hg := coeff_NG_zero K2 Y0 m ((-δ : ℤ) : ℤ_[7]) ((-β : ℤ) : ℤ_[7])
  have g0 : coeff 0 (coeff 0 (NG K2 Y0 m ((-δ : ℤ) : ℤ_[7]) ((-β : ℤ) : ℤ_[7]))) ∈
      maximalIdeal ℤ_[7] := by
    rw [hg, map_sub, (coeff_P1 _ _ _ _).1, coeff_one, if_pos rfl, mem_max_iff]
    exact hK2'
  have g1 : coeff 1 (coeff 0 (NG K2 Y0 m ((-δ : ℤ) : ℤ_[7]) ((-β : ℤ) : ℤ_[7]))) ∈
      maximalIdeal ℤ_[7] := by
    rw [hg, map_sub, coeff_one, if_neg Nat.one_ne_zero, sub_zero, mem_max_iff]
    exact P1_c1_small hj
  have g2 : coeff 2 (coeff 0 (NG K2 Y0 m ((-δ : ℤ) : ℤ_[7]) ((-β : ℤ) : ℤ_[7]))) ∉
      maximalIdeal ℤ_[7] := by
    rw [hg, map_sub, coeff_one, if_neg (show (2 : ℕ) ≠ 0 by norm_num), sub_zero, mem_max_iff,
      P1_c2_unit nK2 hδ (one_add_unit n1y0 hY0) hj]
    exact lt_irrefl 1
  have hinj : Set.InjOn (fun p : C7 × C7 => (toO (p.1 / ιC x0 - 1), toO (p.2 / ιC y0 - 1)))
      (S : Set (C7 × C7)) := by
    intro p hp q hq hpq
    obtain ⟨-, -, cxp, cyp⟩ := hS p (Finset.mem_coe.mp hp)
    obtain ⟨-, -, cxq, cyq⟩ := hS q (Finset.mem_coe.mp hq)
    have n2 : ‖ιC x0‖ = 1 := by rw [norm_ιC]; exact nx0
    have n3 : ‖ιC y0‖ = 1 := by rw [norm_ιC]; exact ny0
    have h0x : ιC x0 ≠ 0 := fun h => by rw [h, norm_zero] at n2; exact zero_ne_one n2
    have h0y : ιC y0 ≠ 0 := fun h => by rw [h, norm_zero] at n3; exact zero_ne_one n3
    have e1 := congrArg (fun z : O7 × O7 => ((z.1 : O7) : C7)) hpq
    have e2 := congrArg (fun z : O7 × O7 => ((z.2 : O7) : C7)) hpq
    simp only at e1 e2
    rw [coe_toO (small_dev n2 cxp).le, coe_toO (small_dev n2 cxq).le] at e1
    rw [coe_toO (small_dev n3 cyp).le, coe_toO (small_dev n3 cyq).le] at e2
    have e1' : p.1 / ιC x0 = q.1 / ιC x0 := by linear_combination e1
    have e2' : p.2 / ιC y0 = q.2 / ιC y0 := by linear_combination e2
    exact Prod.ext ((div_left_inj' h0x).mp e1') ((div_left_inj' h0y).mp e2')
  have hcount := count_one h0 h1 g0 g1 g2
    (S.image fun p : C7 × C7 => (toO (p.1 / ιC x0 - 1), toO (p.2 / ιC y0 - 1))) (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact pts p hp)
  rwa [Finset.card_image_of_injOn hinj] at hcount

end NahmDR.B0Loc
