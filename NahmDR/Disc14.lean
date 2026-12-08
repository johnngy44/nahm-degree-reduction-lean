import NahmDR.Soft22

/-!
# The residue disc of an approximate centre (Section 14, the Nahm series at a centre)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
Let `A = (a b; b d)` have rational entries with common denominator `m` prime to `7`, `b` a unit,
and let `(x₀, y₀)` be a base point with `x₀, 1 - x₀, y₀, 1 - y₀` units, `X = x₀/(1 - x₀)`,
`Y = y₀/(1 - y₀)`, at which the Hessian determinant `D = (a + X)(d + Y) - b²` vanishes, `q(h)` is
small and `q'(h)` is a unit (`h = a + X`: an approximate simple centre; `D = 0` holds exactly for
`X = Ĥ - a`, `Y = b²/Ĥ - d`, whatever `Ĥ`). The base point need not be a solution: the Nahm
equations hold at it up to principal units,

  `x₀^α y₀^β = (1 + η₁)(1 - x₀)^m`,   `x₀^β y₀^δ = (1 + η₂)(1 - y₀)^m`,   `‖η₁‖, ‖η₂‖ ≤ 1/7`.

**Statement (`disc_core`).** Let `S` be a finite set of solutions in the residue disc of
`(x₀, y₀)`, and `ε₀ = bη₁ - hη₂`. If `‖ε₀‖ = 1/7` (an *Eisenstein* centre) then `|S| ≤ 3` and
every `p ∈ S` has `‖s‖³ = 1/7`, `s = (x - x₀)/x₀`; if `‖ε₀‖ ≤ 1/49` then every `p ∈ S` has
`‖s‖² ≤ 1/7`.

**Proof.** With `x = x₀(1 + s)`, `y = y₀(1 + t)` the equations read
`(1 - Xs)^m = (1 + η₁)(1 + s)^α (1 + t)^β`, `(1 - Yt)^m = (1 + η₂)(1 + t)^δ (1 + s)^β`, so with
principal branches (`disc_eq`)

  `1 + t = C₁ (1 - Xs)^{1/b} (1 + s)^{-a/b}`,  `1 - Yt = C₂ (1 - Xs)^{d/b} (1 + s)^{(b² - ad)/b}`,

`C₁ = (1 + η₁)^{-1/β}`, `C₂ = (1 + η₂)^{1/m} (1 + η₁)^{-δ/(mβ)}`, and `s` is a zero of
`G(s) = 1 - Y(C₁B₁B₂ - 1) - C₂B₃B₄` (`Gc`). Its coefficients: `m h G₀ = ε₀ + O(1/49)` (the
branches are `1 + cη + O(η²)`), `b G₁ = D + O(1/7)`, `2b²h G₂ = -q(h) + O(1/7)` and
`6b³h G₃ = -bX(1 + X)q'(h) + O(1/7)` (the identities `J2`, `J3` of `Soft22` plus the constants).
So `‖G₀‖ = 1/7` resp. `≤ 1/49`, `‖G₁‖, ‖G₂‖ ≤ 1/7`, `‖G₃‖ = 1`, and the Newton polygon gives the
norms of the zeros (`roots_E`, `roots_nonE`) and Strassmann their number (`count_E`).

These are the inputs `‖t‖³ = 1/7` resp. `‖t‖² ≤ 1/7` of `Val14.pole`/`Val14.integral` (in their
chart `t = X(x) - X = X(1 + X)s/(1 - Xs)` has `‖t‖ = ‖s‖`). No integrality of valuations is used.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Chart1 NahmDR.FlatExtra
  NahmDR.Cubic22 NahmDR.Soft22

namespace NahmDR.Disc14

/-! ## Branches near one -/

/-- `‖(1 + ξ)^c − 1 − cξ‖ ≤ ‖ξ‖²` (as in `Depth11.norm_br_sub_one_eq`). -/
theorem norm_br_sub_lin_le (c : ℤ_[7]) {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) :
    ‖((br c hξ : O7) : C7) - 1 - ιC c * (ξ : C7)‖ ≤ ‖(ξ : C7)‖ ^ 2 := by
  obtain ⟨Q, hQ⟩ : X ^ 2 ∣ binomialSeries ℤ_[7] c - 1 - C c * X := by
    rw [X_pow_dvd_iff]
    intro m hm
    interval_cases m
    · simp [binomialSeries_constantCoeff]
    · simp [binomialSeries_coeff, coeff_one]
  have hC : PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ) (C c) = ιZ c := by
    rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]
  have h1 : br c hξ - 1 - ιZ c * ξ =
      ξ ^ 2 * PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ) Q := by
    have := congrArg (PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ)) hQ
    rw [map_sub, map_sub, map_one, map_mul, map_mul, map_pow, eval₂Hom_X hξ, hC] at this
    exact this
  have h2 : ((br c hξ : O7) : C7) - 1 - ((ιZ c : O7) : C7) * ξ =
      (ξ : C7) ^ 2 * ((PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ) Q : O7) : C7) := by
    have := congrArg (fun z : O7 => (z : C7)) h1
    simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, OneMemClass.coe_one,
      SubmonoidClass.coe_pow] at this
    exact this
  have hιc : ((ιZ c : O7) : C7) = ιC c := rfl
  rw [← hιc, h2, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) 2)
    (mem_O7.mp (PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ) Q).2)

theorem cbr_sub_one_le (c : ℤ_[7]) {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) :
    ‖cbr c hξ - 1‖ ≤ ‖(ξ : C7)‖ :=
  norm_br_sub_one_le c hξ

theorem cbr_sub_lin_le (c : ℤ_[7]) {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) :
    ‖cbr c hξ - 1 - ιC c * (ξ : C7)‖ ≤ ‖(ξ : C7)‖ ^ 2 :=
  norm_br_sub_lin_le c hξ

/-! ## The equations with constants -/

/-- **The principal branches with constants.** From
`(1 + ξ)^m = (1 + η₁)(1 + s)^α (1 + t)^β` and `(1 - Yt)^m = (1 + η₂)(1 + t)^δ (1 + s)^β`
(`ξ = -Xs`): `1 + t = (1 + η₁)^{e₀}(1 + ξ)^{e₁}(1 + s)^{e₂}` and
`1 - Yt = (1 + η₂)^{f₀}(1 + η₁)^{e₅}(1 + ξ)^{e₃}(1 + s)^{e₄}`. -/
theorem disc_eq {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (hβ : ‖(β : C7)‖ = 1)
    {e0 e1 e2 e3 e4 f0 e5 : ℤ_[7]} (r0 : (β : ℤ_[7]) * e0 = ((-1 : ℤ) : ℤ_[7]))
    (r1 : (β : ℤ_[7]) * e1 = (m : ℤ_[7])) (r2 : (β : ℤ_[7]) * e2 = -(α : ℤ_[7]))
    (r3 : (m : ℤ_[7]) * e3 = (δ : ℤ_[7]) * e1)
    (r4 : (m : ℤ_[7]) * e4 = (β : ℤ_[7]) + (δ : ℤ_[7]) * e2)
    (r5 : (m : ℤ_[7]) * f0 = 1) (r6 : (m : ℤ_[7]) * e5 = (δ : ℤ_[7]) * e0)
    {ξ sO η1 η2 : O7} (hξ : ‖(ξ : C7)‖ < 1) (hs : ‖(sO : C7)‖ < 1)
    (h1 : ‖(η1 : C7)‖ < 1) (h2 : ‖(η2 : C7)‖ < 1) {Y t : C7} (hY : ‖Y‖ ≤ 1) (ht : ‖t‖ < 1)
    (k1 : (1 + (ξ : C7)) ^ m = (1 + (η1 : C7)) * ((1 + (sO : C7)) ^ α * (1 + t) ^ β))
    (k2 : (1 + -(Y * t)) ^ m = (1 + (η2 : C7)) * ((1 + t) ^ δ * (1 + (sO : C7)) ^ β)) :
    1 + t = cbr e0 h1 * (cbr e1 hξ * cbr e2 hs) ∧
      1 + -(Y * t) = cbr f0 h2 * cbr e5 h1 * (cbr e3 hξ * cbr e4 hs) := by
  have h1s : (1 : C7) + (sO : C7) ≠ 0 := by
    intro h0
    have e : (sO : C7) = -1 := by linear_combination h0
    rw [e, norm_neg, norm_one] at hs
    exact lt_irrefl _ hs
  have h1η : (1 : C7) + (η1 : C7) ≠ 0 := by
    intro h0
    have e : (η1 : C7) = -1 := by linear_combination h0
    rw [e, norm_neg, norm_one] at h1
    exact lt_irrefl _ h1
  -- the first relation
  have hu : ‖cbr e0 h1 * (cbr e1 hξ * cbr e2 hs) - 1‖ < 1 :=
    pu_mul (cbr_pu e0 h1) (pu_mul (cbr_pu e1 hξ) (cbr_pu e2 hs))
  have hv : ‖(1 + t) - 1‖ < 1 := by
    rw [add_sub_cancel_left]
    exact ht
  have p1 : (cbr e0 h1 * (cbr e1 hξ * cbr e2 hs)) ^ β = (1 + t) ^ β := by
    rw [mul_zpow, mul_zpow, cbr_zpow, cbr_zpow, cbr_zpow, r0, r1, r2, cbr_int, cbr_nat,
      ← Int.cast_neg α, cbr_int, k1, zpow_neg, zpow_neg, zpow_one]
    have hA : ((1 : C7) + (sO : C7)) ^ α ≠ 0 := zpow_ne_zero α h1s
    calc (1 + (η1 : C7))⁻¹ * ((1 + (η1 : C7)) * ((1 + (sO : C7)) ^ α * (1 + t) ^ β) *
          ((1 + (sO : C7)) ^ α)⁻¹)
        = ((1 + (η1 : C7))⁻¹ * (1 + (η1 : C7))) *
            ((1 + (sO : C7)) ^ α * ((1 + (sO : C7)) ^ α)⁻¹) * (1 + t) ^ β := by ring
      _ = (1 + t) ^ β := by rw [inv_mul_cancel₀ h1η, mul_inv_cancel₀ hA, one_mul, one_mul]
  have ht1 : cbr e0 h1 * (cbr e1 hξ * cbr e2 hs) = 1 + t := zroot_unique hβ hu hv p1
  -- the second relation
  have hw : ‖cbr f0 h2 * cbr e5 h1 * (cbr e3 hξ * cbr e4 hs) - 1‖ < 1 :=
    pu_mul (pu_mul (cbr_pu f0 h2) (cbr_pu e5 h1)) (pu_mul (cbr_pu e3 hξ) (cbr_pu e4 hs))
  have hYt : ‖(1 + -(Y * t)) - 1‖ < 1 := by
    rw [add_sub_cancel_left, norm_neg, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hY) ht
  have p2 : (1 + -(Y * t)) ^ m = (cbr f0 h2 * cbr e5 h1 * (cbr e3 hξ * cbr e4 hs)) ^ m := by
    rw [mul_pow, mul_pow, mul_pow, cbr_npow, cbr_npow, cbr_npow, cbr_npow, r5, r6, r3, r4,
      cbr_add, cbr_one, ← cbr_zpow, ← cbr_zpow, ← cbr_zpow, cbr_int, k2, ← ht1, mul_zpow,
      mul_zpow]
    ring
  exact ⟨ht1.symm, eq_of_pow_eq_pow (C7.norm_natCast_eq_one hm) hYt hw p2⟩

/-! ## The series -/

/-- `G(s) = 1 - Y(C₁B₁B₂ - 1) - C₂B₃B₄`, with `B₁ = (1 + κs)^{e₁}`, `B₂ = (1 + s)^{e₂}`,
`B₃ = (1 + κs)^{e₃}`, `B₄ = (1 + s)^{e₄}` (`κ = -X`). -/
def Gc (e1 e2 e3 e4 : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (YO C1 C2 : O7) : PowerSeries O7 :=
  1 - C YO * (C C1 * (Bs e1 hκ * Bs e2 i_one) - 1) - C C2 * (Bs e3 hκ * Bs e4 i_one)

/-- The value of `G`. -/
theorem coe_evO_Gc (e1 e2 e3 e4 : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (YO C1 C2 : O7) {t ξ : O7}
    (ht : ‖(t : C7)‖ < 1) (hξ : ‖(ξ : C7)‖ < 1) (e : (ξ : C7) = κ * (t : C7)) :
    ((evO t ht (Gc e1 e2 e3 e4 hκ YO C1 C2) : O7) : C7) =
      1 - (YO : C7) * ((C1 : C7) * (cbr e1 hξ * cbr e2 ht) - 1) -
        (C2 : C7) * (cbr e3 hξ * cbr e4 ht) := by
  have e' : (t : C7) = 1 * (t : C7) := (one_mul _).symm
  rw [← coe_evO_Bs e1 hκ ht hξ e, ← coe_evO_Bs e2 i_one ht ht e', ← coe_evO_Bs e3 hκ ht hξ e,
    ← coe_evO_Bs e4 i_one ht ht e']
  have h : evO t ht (Gc e1 e2 e3 e4 hκ YO C1 C2) =
      1 - YO * (C1 * (evO t ht (Bs e1 hκ) * evO t ht (Bs e2 i_one)) - 1) -
        C2 * (evO t ht (Bs e3 hκ) * evO t ht (Bs e4 i_one)) := by
    simp only [Gc, map_sub, map_mul, map_one, NahmDR.TCount.evO_C]
  exact congrArg (fun z : O7 => (z : C7)) h

/-- The constant coefficient of `G`. -/
theorem coe_coeff_Gc_zero (e1 e2 e3 e4 : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (YO C1 C2 : O7) :
    ((coeff 0 (Gc e1 e2 e3 e4 hκ YO C1 C2) : O7) : C7) =
      1 - (YO : C7) * ((C1 : C7) * ((coeff 0 (Bs e1 hκ * Bs e2 i_one) : O7) : C7) - 1) -
        (C2 : C7) * ((coeff 0 (Bs e3 hκ * Bs e4 i_one) : O7) : C7) := by
  have h : coeff 0 (Gc e1 e2 e3 e4 hκ YO C1 C2) =
      1 - YO * (C1 * coeff 0 (Bs e1 hκ * Bs e2 i_one) - 1) -
        C2 * coeff 0 (Bs e3 hκ * Bs e4 i_one) := by
    rw [Gc, map_sub, map_sub, coeff_C_mul, map_sub, coeff_C_mul, coeff_C_mul, coeff_one,
      if_pos rfl]
  exact congrArg (fun z : O7 => (z : C7)) h

/-- The higher coefficients of `G`. -/
theorem coe_coeff_Gc_pos (e1 e2 e3 e4 : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (YO C1 C2 : O7) {n : ℕ}
    (hn : n ≠ 0) :
    ((coeff n (Gc e1 e2 e3 e4 hκ YO C1 C2) : O7) : C7) =
      0 - (YO : C7) * ((C1 : C7) * ((coeff n (Bs e1 hκ * Bs e2 i_one) : O7) : C7) - 0) -
        (C2 : C7) * ((coeff n (Bs e3 hκ * Bs e4 i_one) : O7) : C7) := by
  have h : coeff n (Gc e1 e2 e3 e4 hκ YO C1 C2) =
      0 - YO * (C1 * coeff n (Bs e1 hκ * Bs e2 i_one) - 0) -
        C2 * coeff n (Bs e3 hκ * Bs e4 i_one) := by
    rw [Gc, map_sub, map_sub, coeff_C_mul, map_sub, coeff_C_mul, coeff_C_mul, coeff_one,
      if_neg hn]
  exact congrArg (fun z : O7 => (z : C7)) h

theorem cc_mul1 (f g : PowerSeries O7) :
    ((coeff 1 (f * g) : O7) : C7) =
      ((coeff 0 f : O7) : C7) * ((coeff 1 g : O7) : C7) +
        ((coeff 1 f : O7) : C7) * ((coeff 0 g : O7) : C7) :=
  congrArg (fun z : O7 => (z : C7)) (NahmDR.TCount.coeff_one_mul' f g)

/-- The linear coefficient of `(1 + κ s)^c (1 + s)^{c'}`. -/
theorem coeff_prod1 (c c' : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) :
    ((coeff 1 (Bs c hκ * Bs c' i_one) : O7) : C7) =
      ιC (Ring.choose c' 1) + ιC (Ring.choose c 1) * κ := by
  have z : ∀ e : ℤ_[7], ιC (Ring.choose e 0) = 1 := fun e => by
    rw [Ring.choose_zero_right, map_one]
  simp only [cc_mul1, coe_coeff_Bs, bs, z]
  ring

/-! ## The Newton polygon of a series with a unit cubic coefficient -/

/-- A sum `x + y` with `‖y‖ < ‖x‖` is not zero. -/
theorem add_ne_zero_of_lt {x y : C7} (h : ‖y‖ < ‖x‖) : x + y ≠ 0 := by
  intro h0
  have e := nadd_of_lt h
  rw [h0, norm_zero] at e
  rw [← e] at h
  exact absurd h (not_lt.mpr (norm_nonneg _))

/-- The first four terms and the tail. -/
theorem ev_split4 (a : ℕ → C7) {x : C7} (ha : StrassmannC.Null fun n => a n * x ^ n) :
    StrassmannC.ev a x =
      a 0 + a 1 * x + a 2 * x ^ 2 + a 3 * x ^ 3 + ∑' n, a (n + 4) * x ^ (n + 4) := by
  have s1 := ha.shift 1
  have s2 := s1.shift 1
  have s3 := s2.shift 1
  have htail : (∑' n, a (n + 1 + 1 + 1 + 1) * x ^ (n + 1 + 1 + 1 + 1)) =
      ∑' n, a (n + 4) * x ^ (n + 4) := rfl
  rw [StrassmannC.ev, ha.summable.tsum_eq_zero_add, s1.summable.tsum_eq_zero_add,
    s2.summable.tsum_eq_zero_add, s3.summable.tsum_eq_zero_add, htail]
  simp only [zero_add, pow_zero, mul_one, pow_one, Nat.reduceAdd]
  ring

theorem null_of_le_one (a : ℕ → C7) (ha1 : ∀ n, ‖a n‖ ≤ 1) {x : C7} (hx : ‖x‖ < 1) :
    StrassmannC.Null fun n => a n * x ^ n := by
  refine StrassmannC.Null.of_le (c := fun n => x ^ n) ?_ fun n => ?_
  · show Filter.Tendsto (fun n => ‖x ^ n‖) Filter.atTop (nhds 0)
    simp only [norm_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hx
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha1 n)

/-- The tail `∑ₙ a_{n+4} x^{n+4}` is at most `‖x‖⁴`. -/
theorem tail_le (a : ℕ → C7) (ha1 : ∀ n, ‖a n‖ ≤ 1) {x : C7} (hx : ‖x‖ < 1) :
    ‖∑' n, a (n + 4) * x ^ (n + 4)‖ ≤ ‖x‖ ^ 4 := by
  refine StrassmannC.norm_tsum_le (pow_nonneg (norm_nonneg _) 4) fun n => ?_
  rw [norm_mul, norm_pow]
  calc ‖a (n + 4)‖ * ‖x‖ ^ (n + 4) ≤ 1 * ‖x‖ ^ (n + 4) :=
        mul_le_mul_of_nonneg_right (ha1 _) (pow_nonneg (norm_nonneg _) _)
    _ = ‖x‖ ^ (n + 4) := one_mul _
    _ ≤ ‖x‖ ^ 4 := pow_le_pow_of_le_one (norm_nonneg _) hx.le (by omega)

/-- If the cubic term dominates, there is no zero. -/
theorem ne_zero_of_cubic (a : ℕ → C7) (ha1 : ∀ n, ‖a n‖ ≤ 1) (h3 : ‖a 3‖ = 1) {x : C7}
    (hx : ‖x‖ < 1) (hx0 : 0 < ‖x‖) (hlow : ‖a 0 + a 1 * x + a 2 * x ^ 2‖ < ‖x‖ ^ 3) :
    StrassmannC.ev a x ≠ 0 := by
  have hsplit := ev_split4 a (null_of_le_one a ha1 hx)
  have ht := tail_le a ha1 hx
  have h43 : ‖x‖ ^ 4 < ‖x‖ ^ 3 := pow_lt_pow_right_of_lt_one₀ hx0 hx (by norm_num)
  have hc : ‖a 3 * x ^ 3‖ = ‖x‖ ^ 3 := by rw [norm_mul, h3, one_mul, norm_pow]
  have hrest : ‖a 0 + a 1 * x + a 2 * x ^ 2 + ∑' n, a (n + 4) * x ^ (n + 4)‖ <
      ‖a 3 * x ^ 3‖ := by
    rw [hc]
    exact nlt_add hlow (lt_of_le_of_lt ht h43)
  have e : StrassmannC.ev a x = a 3 * x ^ 3 +
      (a 0 + a 1 * x + a 2 * x ^ 2 + ∑' n, a (n + 4) * x ^ (n + 4)) := by
    rw [hsplit]
    ring
  intro h0
  rw [e] at h0
  have := nadd_of_lt hrest
  rw [h0, norm_zero, hc] at this
  exact absurd this.symm (pow_pos hx0 3).ne'

/-- **Eisenstein.** If `‖a₀‖ = 1/7`, `‖a₁‖, ‖a₂‖ ≤ 1/7` and `‖a₃‖ = 1`, every zero in the open
disc has `‖x‖³ = 1/7`. -/
theorem roots_E (a : ℕ → C7) (ha1 : ∀ n, ‖a n‖ ≤ 1) (h0 : ‖a 0‖ = 7⁻¹) (h1 : ‖a 1‖ ≤ 7⁻¹)
    (h2 : ‖a 2‖ ≤ 7⁻¹) (h3 : ‖a 3‖ = 1) {x : C7} (hx : ‖x‖ < 1)
    (hev : StrassmannC.ev a x = 0) : ‖x‖ ^ 3 = 7⁻¹ := by
  have hT0 : 0 ≤ ‖x‖ := norm_nonneg _
  rcases lt_trichotomy (‖x‖ ^ 3) 7⁻¹ with hlt | heq | hgt
  · exfalso
    -- the constant term dominates
    have hsplit := ev_split4 a (null_of_le_one a ha1 hx)
    have ht := tail_le a ha1 hx
    have h43 : ‖x‖ ^ 4 ≤ ‖x‖ ^ 3 := pow_le_pow_of_le_one hT0 hx.le (by norm_num)
    have hrest : ‖a 1 * x + a 2 * x ^ 2 + a 3 * x ^ 3 + ∑' n, a (n + 4) * x ^ (n + 4)‖ <
        ‖a 0‖ := by
      rw [h0]
      refine nlt_add (nlt_add (nlt_add ?_ ?_) ?_) (lt_of_le_of_lt (ht.trans h43) hlt)
      · rw [norm_mul]
        calc ‖a 1‖ * ‖x‖ ≤ 7⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_right h1 hT0
          _ < 7⁻¹ * 1 := mul_lt_mul_of_pos_left hx (by norm_num)
          _ = 7⁻¹ := mul_one _
      · rw [norm_mul, norm_pow]
        calc ‖a 2‖ * ‖x‖ ^ 2 ≤ 7⁻¹ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hT0 2)
          _ < 7⁻¹ * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ hT0 hx (by norm_num)) (by norm_num)
          _ = 7⁻¹ := mul_one _
      · rw [norm_mul, h3, one_mul, norm_pow]
        exact hlt
    have e : StrassmannC.ev a x = a 0 +
        (a 1 * x + a 2 * x ^ 2 + a 3 * x ^ 3 + ∑' n, a (n + 4) * x ^ (n + 4)) := by
      rw [hsplit]
      ring
    exact add_ne_zero_of_lt hrest (e.symm.trans hev)
  · exact heq
  · exfalso
    -- the cubic term dominates
    have hx0 : 0 < ‖x‖ := by
      by_contra hc
      push_neg at hc
      have : ‖x‖ = 0 := le_antisymm hc hT0
      rw [this] at hgt
      norm_num at hgt
    have h32 : ‖x‖ ^ 3 < ‖x‖ ^ 2 := pow_lt_pow_right_of_lt_one₀ hx0 hx (by norm_num)
    have h31 : ‖x‖ ^ 3 < ‖x‖ := by
      have := pow_lt_pow_right_of_lt_one₀ hx0 hx (by norm_num : 1 < 3)
      rwa [pow_one] at this
    refine ne_zero_of_cubic a ha1 h3 hx hx0 ?_ hev
    refine nlt_add (nlt_add ?_ ?_) ?_
    · rw [h0]; exact hgt
    · rw [norm_mul]
      calc ‖a 1‖ * ‖x‖ ≤ 7⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_right h1 hT0
        _ < ‖x‖ ^ 2 * ‖x‖ := mul_lt_mul_of_pos_right (hgt.trans h32) hx0
        _ = ‖x‖ ^ 3 := by ring
    · rw [norm_mul, norm_pow]
      calc ‖a 2‖ * ‖x‖ ^ 2 ≤ 7⁻¹ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hT0 2)
        _ < ‖x‖ * ‖x‖ ^ 2 := mul_lt_mul_of_pos_right (hgt.trans h31) (pow_pos hx0 2)
        _ = ‖x‖ ^ 3 := by ring

/-- **Not Eisenstein.** If `‖a₀‖ ≤ 1/49`, `‖a₁‖, ‖a₂‖ ≤ 1/7` and `‖a₃‖ = 1`, every zero in the
open disc has `‖x‖² ≤ 1/7`. -/
theorem roots_nonE (a : ℕ → C7) (ha1 : ∀ n, ‖a n‖ ≤ 1) (h0 : ‖a 0‖ ≤ 7⁻¹ ^ 2)
    (h1 : ‖a 1‖ ≤ 7⁻¹) (h2 : ‖a 2‖ ≤ 7⁻¹) (h3 : ‖a 3‖ = 1) {x : C7} (hx : ‖x‖ < 1)
    (hev : StrassmannC.ev a x = 0) : ‖x‖ ^ 2 ≤ 7⁻¹ := by
  have hT0 : 0 ≤ ‖x‖ := norm_nonneg _
  by_contra hc
  push_neg at hc
  have hx0 : 0 < ‖x‖ := by
    by_contra hc'
    push_neg at hc'
    have : ‖x‖ = 0 := le_antisymm hc' hT0
    rw [this] at hc
    norm_num at hc
  have h21 : ‖x‖ ^ 2 < ‖x‖ := by
    have := pow_lt_pow_right_of_lt_one₀ hx0 hx (by norm_num : 1 < 2)
    rwa [pow_one] at this
  have hx7 : 7⁻¹ < ‖x‖ := hc.trans h21
  refine ne_zero_of_cubic a ha1 h3 hx hx0 ?_ hev
  refine nlt_add (nlt_add ?_ ?_) ?_
  · calc ‖a 0‖ ≤ 7⁻¹ * 7⁻¹ := by rw [← sq]; exact h0
      _ < 7⁻¹ * ‖x‖ := mul_lt_mul_of_pos_left hx7 (by norm_num)
      _ ≤ ‖x‖ ^ 2 * ‖x‖ := mul_le_mul_of_nonneg_right hc.le hT0
      _ = ‖x‖ ^ 3 := by ring
  · rw [norm_mul]
    calc ‖a 1‖ * ‖x‖ ≤ 7⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_right h1 hT0
      _ < ‖x‖ ^ 2 * ‖x‖ := mul_lt_mul_of_pos_right hc hx0
      _ = ‖x‖ ^ 3 := by ring
  · rw [norm_mul, norm_pow]
    calc ‖a 2‖ * ‖x‖ ^ 2 ≤ 7⁻¹ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hT0 2)
      _ < ‖x‖ * ‖x‖ ^ 2 := mul_lt_mul_of_pos_right hx7 (pow_pos hx0 2)
      _ = ‖x‖ ^ 3 := by ring

/-- `uⁿ = vⁿ` with `u, v ≥ 0`, `n ≠ 0` gives `u = v`. -/
theorem pow_eq_cancel {u v : ℝ} {n : ℕ} (hn : n ≠ 0) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u ^ n = v ^ n) : u = v := by
  rcases lt_trichotomy u v with huv | huv | huv
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ huv hu hn))
  · exact huv
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ huv hv hn))

/-- **At most three zeros** at an Eisenstein centre (Strassmann on the circle `‖x‖³ = 1/7`). -/
theorem count_E (a : ℕ → C7) (ha1 : ∀ n, ‖a n‖ ≤ 1) (h0 : ‖a 0‖ = 7⁻¹) (h1 : ‖a 1‖ ≤ 7⁻¹)
    (h2 : ‖a 2‖ ≤ 7⁻¹) (h3 : ‖a 3‖ = 1) (T : Finset C7)
    (hT : ∀ t ∈ T, ‖t‖ < 1 ∧ StrassmannC.ev a t = 0) : T.card ≤ 3 := by
  classical
  rcases T.eq_empty_or_nonempty with hTe | ⟨c, hcT⟩
  · rw [hTe, Finset.card_empty]
    norm_num
  have hc1 : ‖c‖ < 1 := (hT c hcT).1
  have hc3 : ‖c‖ ^ 3 = 7⁻¹ := roots_E a ha1 h0 h1 h2 h3 hc1 (hT c hcT).2
  have hcpos : 0 < ‖c‖ := by
    by_contra hcn
    push_neg at hcn
    have : ‖c‖ = 0 := le_antisymm hcn (norm_nonneg _)
    rw [this] at hc3
    norm_num at hc3
  have hc0 : c ≠ 0 := norm_pos_iff.mp hcpos
  refine card_zeros_C7_le a hc0 (null_of_le_one a ha1 hc1) 3 ?_ ?_ T ?_
  · intro n
    rw [h3, one_mul, hc3]
    match n with
    | 0 => exact le_of_eq (by rw [h0, pow_zero, mul_one])
    | 1 =>
      calc ‖a 1‖ * ‖c‖ ^ 1 ≤ 7⁻¹ * 1 :=
            mul_le_mul h1 (pow_le_one₀ hcpos.le hc1.le) (by positivity) (by norm_num)
        _ = 7⁻¹ := mul_one _
    | 2 =>
      calc ‖a 2‖ * ‖c‖ ^ 2 ≤ 7⁻¹ * 1 :=
            mul_le_mul h2 (pow_le_one₀ hcpos.le hc1.le) (by positivity) (by norm_num)
        _ = 7⁻¹ := mul_one _
    | 3 => exact le_of_eq (by rw [h3, one_mul, hc3])
    | n + 4 =>
      calc ‖a (n + 4)‖ * ‖c‖ ^ (n + 4) ≤ 1 * ‖c‖ ^ 3 :=
            mul_le_mul (ha1 _) (pow_le_pow_of_le_one hcpos.le hc1.le (by omega))
              (by positivity) zero_le_one
        _ = 7⁻¹ := by rw [one_mul, hc3]
  · intro n hn
    rw [h3, one_mul]
    calc ‖a n‖ * ‖c‖ ^ n ≤ 1 * ‖c‖ ^ n :=
          mul_le_mul_of_nonneg_right (ha1 n) (pow_nonneg hcpos.le n)
      _ = ‖c‖ ^ n := one_mul _
      _ < ‖c‖ ^ 3 := pow_lt_pow_right_of_lt_one₀ hcpos hc1 hn
  · intro x hx
    obtain ⟨hx1, hx0⟩ := hT x hx
    have hx3 : ‖x‖ ^ 3 = 7⁻¹ := roots_E a ha1 h0 h1 h2 h3 hx1 hx0
    refine ⟨le_of_eq ?_, hx0⟩
    exact pow_eq_cancel (by norm_num) (norm_nonneg _) (norm_nonneg _) (hx3.trans hc3.symm)

/-! ## The coefficients at an approximate centre -/

section Coeff

theorem nlt_sub {x y : C7} {B : ℝ} (hx : ‖x‖ < B) (hy : ‖y‖ < B) : ‖x - y‖ < B := by
  rw [sub_eq_add_neg]
  exact nlt_add hx (by rwa [norm_neg])

theorem nle_sub {x y : C7} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖x - y‖ ≤ B := by
  rw [sub_eq_add_neg]
  exact nle_add hx (by rwa [norm_neg])

/-- `m h G₀ = (bη₁ − hη₂) + ρ` on `D = 0`, where `ρ` collects the second-order terms of the
branches `C₁ = 1 + E₀η₁ + …`, `U = 1 + F₀η₂ + …`, `V = 1 + E₅η₁ + …` (`C₂ = UV`). -/
theorem G0_split {m a b d X Y c1 U V E0 F0 E5 η1 η2 β δ : C7}
    (hD : (a + X) * (d + Y) - b ^ 2 = 0) (hb : b * m = β) (R0 : β * E0 = -1)
    (R6 : m * E5 = δ * E0) (hd : d * m = δ) (R5 : m * F0 = 1) :
    m * (a + X) * (1 - Y * (c1 * 1 - 1) - U * V * 1) =
      (b * η1 - (a + X) * η2) + m * (a + X) * (-Y * (c1 - 1 - E0 * η1) - (U - 1 - F0 * η2) -
        (V - 1 - E5 * η1) - (U - 1) * (V - 1)) := by
  linear_combination (-(m * E0 * η1)) * hD + (-(b * η1 * E0)) * hb + (-(b * η1)) * R0 +
    (-((a + X) * η1)) * R6 + ((a + X) * η1 * E0) * hd + (-((a + X) * η2)) * R5

/-- The second-order remainder is at most `1/49`. -/
theorem G0_bound {m a X Y c1 U V E0 F0 E5 η1 η2 : C7} (nm : ‖m‖ = 1) (nh : ‖a + X‖ = 1)
    (nY : ‖Y‖ ≤ 1) (r1 : ‖c1 - 1 - E0 * η1‖ ≤ 7⁻¹ ^ 2) (r2 : ‖U - 1 - F0 * η2‖ ≤ 7⁻¹ ^ 2)
    (r3 : ‖V - 1 - E5 * η1‖ ≤ 7⁻¹ ^ 2) (nU : ‖U - 1‖ ≤ 7⁻¹) (nV : ‖V - 1‖ ≤ 7⁻¹) :
    ‖m * (a + X) * (-Y * (c1 - 1 - E0 * η1) - (U - 1 - F0 * η2) - (V - 1 - E5 * η1) -
      (U - 1) * (V - 1))‖ ≤ 7⁻¹ ^ 2 := by
  rw [norm_mul, norm_mul, nm, nh, one_mul, one_mul]
  refine nle_sub (nle_sub (nle_sub ?_ r2) r3) ?_
  · rw [norm_mul, norm_neg]
    calc ‖Y‖ * ‖c1 - 1 - E0 * η1‖ ≤ 1 * 7⁻¹ ^ 2 :=
          mul_le_mul nY r1 (norm_nonneg _) zero_le_one
      _ = 7⁻¹ ^ 2 := one_mul _
  · rw [norm_mul]
    calc ‖U - 1‖ * ‖V - 1‖ ≤ 7⁻¹ * 7⁻¹ := mul_le_mul nU nV (norm_nonneg _) (by norm_num)
      _ = 7⁻¹ ^ 2 := by ring

/-- `‖G₁‖ ≤ 1/7`: `bG₁ = D + O(1/7)`. -/
theorem G1_le {a b d X Y c1 c2 P1 Q1 A1 B1 Cc1 D1 : C7} (nb : ‖b‖ = 1) (nY : ‖Y‖ ≤ 1)
    (hP1 : P1 = B1 + A1 * -X) (hQ1 : Q1 = D1 + Cc1 * -X) (sA1 : b * A1 = 1)
    (sB1 : b * B1 = -a) (sC1 : b * Cc1 = d) (sD1 : b * D1 = b ^ 2 - a * d)
    (hD : (a + X) * (d + Y) - b ^ 2 = 0) (iP : ‖P1‖ ≤ 1) (iQ : ‖Q1‖ ≤ 1)
    (n1 : ‖c1 - 1‖ ≤ 7⁻¹) (n2 : ‖c2 - 1‖ ≤ 7⁻¹) :
    ‖0 - Y * (c1 * P1 - 0) - c2 * Q1‖ ≤ 7⁻¹ := by
  have j1 : b * (-Y * P1 - Q1) = 0 := by
    rw [hP1, hQ1]
    linear_combination (-Y) * sB1 + (Y * X) * sA1 - sD1 + X * sC1 + hD
  have e : b * (0 - Y * (c1 * P1 - 0) - c2 * Q1) =
      -(b * (Y * (c1 - 1) * P1)) - b * ((c2 - 1) * Q1) := by
    linear_combination j1
  have hle : ‖b * (0 - Y * (c1 * P1 - 0) - c2 * Q1)‖ ≤ 7⁻¹ := by
    rw [e]
    refine nle_sub ?_ ?_
    · rw [norm_neg, norm_mul, nb, one_mul, norm_mul, norm_mul]
      calc ‖Y‖ * ‖c1 - 1‖ * ‖P1‖ ≤ 1 * 7⁻¹ * 1 :=
            mul_le_mul (mul_le_mul nY n1 (norm_nonneg _) zero_le_one) iP (norm_nonneg _)
              (by norm_num)
        _ = 7⁻¹ := by norm_num
    · rw [norm_mul, nb, one_mul, norm_mul]
      calc ‖c2 - 1‖ * ‖Q1‖ ≤ 7⁻¹ * 1 := mul_le_mul n2 iQ (norm_nonneg _) (by norm_num)
        _ = 7⁻¹ := mul_one _
  rwa [norm_mul, nb, one_mul] at hle

/-- `‖G₂‖ ≤ 1/7`: `2b²hG₂ = -q(h) + O(1/7)` on `D = 0`. -/
theorem G2_le {a b X Y c1 c2 P2 Q2 q D : C7} (nb : ‖b‖ = 1) (nh : ‖a + X‖ = 1)
    (u2 : ‖(2 : C7)‖ = 1) (nY : ‖Y‖ ≤ 1) (iP : ‖P2‖ ≤ 1) (iQ : ‖Q2‖ ≤ 1)
    (key2 : 2 * b ^ 2 * (a + X) * (0 - Y * (P2 - 0) - Q2) = -q - 2 * b ^ 2 * D * P2)
    (hD : D = 0) (hq : ‖q‖ ≤ 7⁻¹) (n1 : ‖c1 - 1‖ ≤ 7⁻¹) (n2 : ‖c2 - 1‖ ≤ 7⁻¹) :
    ‖0 - Y * (c1 * P2 - 0) - c2 * Q2‖ ≤ 7⁻¹ := by
  have k := key2
  rw [hD] at k
  have e : 2 * b ^ 2 * (a + X) * (0 - Y * (c1 * P2 - 0) - c2 * Q2) =
      -q + 2 * b ^ 2 * (a + X) * (-(Y * (c1 - 1) * P2) - (c2 - 1) * Q2) := by
    linear_combination k
  have hu : ‖2 * b ^ 2 * (a + X)‖ = 1 := by
    rw [norm_mul, norm_mul, norm_pow, u2, nb, nh, one_pow, one_mul, one_mul]
  have hle : ‖2 * b ^ 2 * (a + X) * (0 - Y * (c1 * P2 - 0) - c2 * Q2)‖ ≤ 7⁻¹ := by
    rw [e]
    refine nle_add (by rwa [norm_neg]) ?_
    rw [norm_mul, hu, one_mul]
    refine nle_sub ?_ ?_
    · rw [norm_neg, norm_mul, norm_mul]
      calc ‖Y‖ * ‖c1 - 1‖ * ‖P2‖ ≤ 1 * 7⁻¹ * 1 :=
            mul_le_mul (mul_le_mul nY n1 (norm_nonneg _) zero_le_one) iP (norm_nonneg _)
              (by norm_num)
        _ = 7⁻¹ := by norm_num
    · rw [norm_mul]
      calc ‖c2 - 1‖ * ‖Q2‖ ≤ 7⁻¹ * 1 := mul_le_mul n2 iQ (norm_nonneg _) (by norm_num)
        _ = 7⁻¹ := mul_one _
  rwa [norm_mul, hu, one_mul] at hle

/-- `‖G₃‖ = 1`: `6b³hG₃ = -bX(1 + X)q'(h) + O(<1)` on `D = 0` with `q(h)` small. -/
theorem G3_eq {a b d X Y c1 c2 P3 Q3 q q' D : C7} (nb : ‖b‖ = 1) (nh : ‖a + X‖ = 1)
    (nX : ‖X‖ = 1) (n1X : ‖1 + X‖ = 1) (u6 : ‖(6 : C7)‖ = 1) (nY : ‖Y‖ ≤ 1) (nd : ‖d‖ ≤ 1)
    (iP : ‖P3‖ ≤ 1) (iQ : ‖Q3‖ ≤ 1)
    (key3 : 6 * b ^ 3 * (a + X) * (0 - Y * (P3 - 0) - Q3) =
      -(b * X * (1 + X) * q') + ((-b ^ 2 + 3 * b + (d + 1) * (a + X)) * q - 6 * b ^ 3 * D * P3))
    (hD : D = 0) (hq : ‖q‖ < 1) (hdq : ‖q'‖ = 1) (n1 : ‖c1 - 1‖ < 1) (n2 : ‖c2 - 1‖ < 1) :
    ‖0 - Y * (c1 * P3 - 0) - c2 * Q3‖ = 1 := by
  have k := key3
  rw [hD] at k
  have e : 6 * b ^ 3 * (a + X) * (0 - Y * (c1 * P3 - 0) - c2 * Q3) =
      -(b * X * (1 + X) * q') + ((-b ^ 2 + 3 * b + (d + 1) * (a + X)) * q +
        6 * b ^ 3 * (a + X) * (-(Y * (c1 - 1) * P3) - (c2 - 1) * Q3)) := by
    linear_combination k
  have hu : ‖6 * b ^ 3 * (a + X)‖ = 1 := by
    rw [norm_mul, norm_mul, norm_pow, u6, nb, nh, one_pow, one_mul, one_mul]
  have hmain : ‖-(b * X * (1 + X) * q')‖ = 1 := by
    rw [norm_neg, norm_mul, norm_mul, norm_mul, nb, nX, n1X, hdq, one_mul, one_mul, one_mul]
  have ik : ‖-b ^ 2 + 3 * b + (d + 1) * (a + X)‖ ≤ 1 :=
    i_add (i_add (i_neg (i_pow nb.le 2)) (i_mul n3 nb.le)) (i_mul (i_add nd i_one) (le_of_eq nh))
  have hrest : ‖(-b ^ 2 + 3 * b + (d + 1) * (a + X)) * q +
      6 * b ^ 3 * (a + X) * (-(Y * (c1 - 1) * P3) - (c2 - 1) * Q3)‖ <
      ‖-(b * X * (1 + X) * q')‖ := by
    rw [hmain]
    refine nlt_add ?_ ?_
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ik) hq
    · rw [norm_mul, hu, one_mul]
      refine nlt_sub ?_ ?_
      · rw [norm_neg, norm_mul, norm_mul]
        calc ‖Y‖ * ‖c1 - 1‖ * ‖P3‖ ≤ 1 * ‖c1 - 1‖ * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right nY (norm_nonneg _)) iP (norm_nonneg _)
                (by positivity)
          _ = ‖c1 - 1‖ := by ring
          _ < 1 := n1
      · rw [norm_mul]
        calc ‖c2 - 1‖ * ‖Q3‖ ≤ ‖c2 - 1‖ * 1 := mul_le_mul_of_nonneg_left iQ (norm_nonneg _)
          _ = ‖c2 - 1‖ := mul_one _
          _ < 1 := n2
  have hn : ‖6 * b ^ 3 * (a + X) * (0 - Y * (c1 * P3 - 0) - c2 * Q3)‖ = 1 := by
    rw [e, nadd_of_lt hrest, hmain]
  rwa [norm_mul, hu, one_mul] at hn

end Coeff

/-! ## The residue disc of an approximate centre -/

/-- **The residue disc of an approximate simple centre** (module docstring). -/
theorem disc_core {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (hβ : ‖(β : C7)‖ = 1)
    {a b d : C7} (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    {x0 y0 X Y η1 η2 : C7} (nx0 : ‖x0‖ = 1) (n1x0 : ‖1 - x0‖ = 1) (ny0 : ‖y0‖ = 1)
    (n1y0 : ‖1 - y0‖ = 1) (hXx : X * (1 - x0) = x0) (hYy : Y * (1 - y0) = y0)
    (hη1 : ‖η1‖ ≤ 7⁻¹) (hη2 : ‖η2‖ ≤ 7⁻¹)
    (E10 : x0 ^ α * y0 ^ β = (1 + η1) * (1 - x0) ^ m)
    (E20 : x0 ^ β * y0 ^ δ = (1 + η2) * (1 - y0) ^ m)
    (hD : hessDet a b d X Y = 0) (hq : ‖qcub a b d (a + X)‖ ≤ 7⁻¹)
    (hdq : ‖dqcub a b d (a + X)‖ = 1) (S : Finset (C7 × C7))
    (hS : ∀ p ∈ S, (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1 - x0‖ < 1 ∧ ‖p.2 - y0‖ < 1) :
    (‖b * η1 - (a + X) * η2‖ = 7⁻¹ →
        S.card ≤ 3 ∧ ∀ p ∈ S, ‖(p.1 - x0) / x0‖ ^ 3 = 7⁻¹) ∧
      (‖b * η1 - (a + X) * η2‖ ≤ 7⁻¹ ^ 2 → ∀ p ∈ S, ‖(p.1 - x0) / x0‖ ^ 2 ≤ 7⁻¹) := by
  classical
  have hx00 : x0 ≠ 0 := fun h => by rw [h, norm_zero] at nx0; exact zero_ne_one nx0
  have hy00 : y0 ≠ 0 := fun h => by rw [h, norm_zero] at ny0; exact zero_ne_one ny0
  have h1x00 : 1 - x0 ≠ 0 := fun h => by rw [h, norm_zero] at n1x0; exact zero_ne_one n1x0
  have h1y00 : 1 - y0 ≠ 0 := fun h => by rw [h, norm_zero] at n1y0; exact zero_ne_one n1y0
  -- norms
  have nm : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one hm
  have hm0 : (m : C7) ≠ 0 := fun h => by rw [h, norm_zero] at nm; exact zero_ne_one nm
  have na : ‖a‖ ≤ 1 := by
    have e := congrArg norm ha
    rw [norm_mul, nm, mul_one] at e
    rw [e]
    exact norm_int_le α
  have nb : ‖b‖ = 1 := by
    have e := congrArg norm hb
    rw [norm_mul, nm, mul_one] at e
    rw [e]
    exact hβ
  have nd : ‖d‖ ≤ 1 := by
    have e := congrArg norm hd
    rw [norm_mul, nm, mul_one] at e
    rw [e]
    exact norm_int_le δ
  have nX : ‖X‖ = 1 := by
    have e := congrArg norm hXx
    rwa [norm_mul, n1x0, mul_one, nx0] at e
  have nY : ‖Y‖ = 1 := by
    have e := congrArg norm hYy
    rwa [norm_mul, n1y0, mul_one, ny0] at e
  have n1X : ‖1 + X‖ = 1 := by
    have e1 : (1 + X) * (1 - x0) = 1 := by linear_combination hXx
    have e := congrArg norm e1
    rwa [norm_mul, n1x0, mul_one, norm_one] at e
  have ih : ‖a + X‖ ≤ 1 := i_add na nX.le
  have idY : ‖d + Y‖ ≤ 1 := i_add nd nY.le
  have eD : hessDet a b d X Y = (a + X) * (d + Y) - b ^ 2 := rfl
  have hD' : (a + X) * (d + Y) - b ^ 2 = 0 := by rw [← eD]; exact hD
  have nh : ‖a + X‖ = 1 := by
    have hprod : ‖(a + X) * (d + Y)‖ = 1 := by
      have e : (a + X) * (d + Y) = b ^ 2 := by linear_combination hD'
      rw [e, norm_pow, nb, one_pow]
    rw [norm_mul] at hprod
    by_contra hne
    have hlt : ‖a + X‖ < 1 := lt_of_le_of_ne ih hne
    have h1 : ‖a + X‖ * ‖d + Y‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) idY) hlt
    rw [hprod] at h1
    exact lt_irrefl _ h1
  have u2 : ‖(2 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 2) (by decide)
  have u6 : ‖(6 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 6) (by decide)
  -- the exponents in `ℤ₇`
  have hmZ : ‖(m : ℤ_[7])‖ = 1 := by
    rw [← norm_ιC, map_natCast]
    exact nm
  have hβZ : ‖(β : ℤ_[7])‖ = 1 := by
    rw [← norm_ιC, map_intCast]
    exact hβ
  obtain ⟨mi, hmi⟩ := (PadicInt.isUnit_iff.mpr hmZ).exists_right_inv
  obtain ⟨βi, hβi⟩ := (PadicInt.isUnit_iff.mpr hβZ).exists_right_inv
  obtain ⟨e0, e1, e2, e3, e4, f0, e5, r0, r1, r2, r3, r4, r5, r6⟩ :
      ∃ e0 e1 e2 e3 e4 f0 e5 : ℤ_[7],
        (β : ℤ_[7]) * e0 = ((-1 : ℤ) : ℤ_[7]) ∧
        (β : ℤ_[7]) * e1 = (m : ℤ_[7]) ∧ (β : ℤ_[7]) * e2 = -(α : ℤ_[7]) ∧
        (m : ℤ_[7]) * e3 = (δ : ℤ_[7]) * e1 ∧
        (m : ℤ_[7]) * e4 = (β : ℤ_[7]) + (δ : ℤ_[7]) * e2 ∧
        (m : ℤ_[7]) * f0 = 1 ∧ (m : ℤ_[7]) * e5 = (δ : ℤ_[7]) * e0 := by
    refine ⟨-βi, (m : ℤ_[7]) * βi, -(α : ℤ_[7]) * βi, (δ : ℤ_[7]) * βi,
      ((β : ℤ_[7]) * β - α * δ) * βi * mi, mi, (δ : ℤ_[7]) * -βi * mi,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · push_cast
      linear_combination (-1 : ℤ_[7]) * hβi
    · linear_combination (m : ℤ_[7]) * hβi
    · linear_combination (-(α : ℤ_[7])) * hβi
    · ring
    · linear_combination (((β : ℤ_[7]) * β - α * δ) * βi) * hmi + (β : ℤ_[7]) * hβi
    · exact hmi
    · linear_combination ((δ : ℤ_[7]) * -βi) * hmi
  -- the exponents in `ℂ₇`
  have R0 : (β : C7) * ιC e0 = -1 := by
    have h := congrArg ιC r0
    simpa only [map_mul, map_neg, map_one, map_intCast, Int.cast_neg, Int.cast_one] using h
  have R1 : (β : C7) * ιC e1 = (m : C7) := by
    have h := congrArg ιC r1
    simpa only [map_mul, map_intCast, map_natCast] using h
  have R2 : (β : C7) * ιC e2 = -(α : C7) := by
    have h := congrArg ιC r2
    simpa only [map_mul, map_neg, map_intCast] using h
  have R3 : (m : C7) * ιC e3 = (δ : C7) * ιC e1 := by
    have h := congrArg ιC r3
    simpa only [map_mul, map_intCast, map_natCast] using h
  have R4 : (m : C7) * ιC e4 = (β : C7) + (δ : C7) * ιC e2 := by
    have h := congrArg ιC r4
    simpa only [map_mul, map_add, map_intCast, map_natCast] using h
  have R5 : (m : C7) * ιC f0 = 1 := by
    have h := congrArg ιC r5
    simpa only [map_mul, map_natCast, map_one] using h
  have R6 : (m : C7) * ιC e5 = (δ : C7) * ιC e0 := by
    have h := congrArg ιC r6
    simpa only [map_mul, map_intCast, map_natCast] using h
  have hE1 : b * ιC e1 = 1 := by
    have h : (b * ιC e1 - 1) * (m : C7) = 0 := by linear_combination ιC e1 * hb + R1
    have h' := (mul_eq_zero.mp h).resolve_right hm0
    linear_combination h'
  have hE2 : b * ιC e2 = -a := by
    have h : (b * ιC e2 + a) * (m : C7) = 0 := by linear_combination ιC e2 * hb + R2 + ha
    have h' := (mul_eq_zero.mp h).resolve_right hm0
    linear_combination h'
  have hE3 : b * ιC e3 = d := by
    have h : (b * ιC e3 - d) * (m : C7) = 0 := by
      linear_combination b * R3 + (-(b * ιC e1)) * hd + (d * (m : C7)) * hE1
    have h' := (mul_eq_zero.mp h).resolve_right hm0
    linear_combination h'
  have hE4 : b * ιC e4 = b ^ 2 - a * d := by
    have h : (b * ιC e4 - (b ^ 2 - a * d)) * (m : C7) = 0 := by
      linear_combination b * R4 + (-b) * hb + (δ : C7) * hE2 + a * hd
    have h' := (mul_eq_zero.mp h).resolve_right hm0
    linear_combination h'
  obtain ⟨cA1, cA2, cA3⟩ := choose_vals e1
  obtain ⟨cB1, cB2, cB3⟩ := choose_vals e2
  obtain ⟨cC1, cC2, cC3⟩ := choose_vals e3
  obtain ⟨cD1, cD2, cD3⟩ := choose_vals e4
  obtain ⟨sA1, sA2, sA3⟩ := scaled_choose hE1 cA1 cA2 cA3
  obtain ⟨sB1, sB2, sB3⟩ := scaled_choose hE2 cB1 cB2 cB3
  obtain ⟨sC1, sC2, sC3⟩ := scaled_choose hE3 cC1 cC2 cC3
  obtain ⟨sD1, sD2, sD3⟩ := scaled_choose hE4 cD1 cD2 cD3
  -- the constants
  obtain ⟨η1O, hη1O⟩ : ∃ z : O7, (z : C7) = η1 :=
    ⟨⟨η1, mem_O7.mpr (hη1.trans (by norm_num))⟩, rfl⟩
  obtain ⟨η2O, hη2O⟩ : ∃ z : O7, (z : C7) = η2 :=
    ⟨⟨η2, mem_O7.mpr (hη2.trans (by norm_num))⟩, rfl⟩
  subst hη1O hη2O
  have h1 : ‖(η1O : C7)‖ < 1 := lt_of_le_of_lt hη1 (by norm_num)
  have h2 : ‖(η2O : C7)‖ < 1 := lt_of_le_of_lt hη2 (by norm_num)
  have nC1 : ‖cbr e0 h1 - 1‖ ≤ 7⁻¹ := (cbr_sub_one_le e0 h1).trans hη1
  have nU : ‖cbr f0 h2 - 1‖ ≤ 7⁻¹ := (cbr_sub_one_le f0 h2).trans hη2
  have nV : ‖cbr e5 h1 - 1‖ ≤ 7⁻¹ := (cbr_sub_one_le e5 h1).trans hη1
  have nC2 : ‖cbr f0 h2 * cbr e5 h1 - 1‖ ≤ 7⁻¹ := by
    have e : cbr f0 h2 * cbr e5 h1 - 1 =
        (cbr f0 h2 - 1) * (cbr e5 h1 - 1) + (cbr f0 h2 - 1) + (cbr e5 h1 - 1) := by ring
    rw [e]
    refine nle_add (nle_add ?_ nU) nV
    rw [norm_mul]
    calc ‖cbr f0 h2 - 1‖ * ‖cbr e5 h1 - 1‖ ≤ 7⁻¹ * 1 :=
          mul_le_mul nU (nV.trans (by norm_num)) (norm_nonneg _) (by norm_num)
      _ = 7⁻¹ := mul_one _
  have h49 : ∀ {z : C7}, ‖z‖ ≤ 7⁻¹ → ‖z‖ ^ 2 ≤ 7⁻¹ ^ 2 := fun hz =>
    pow_le_pow_left₀ (norm_nonneg _) hz 2
  have l1 : ‖cbr e0 h1 - 1 - ιC e0 * (η1O : C7)‖ ≤ 7⁻¹ ^ 2 :=
    (cbr_sub_lin_le e0 h1).trans (h49 hη1)
  have l2 : ‖cbr f0 h2 - 1 - ιC f0 * (η2O : C7)‖ ≤ 7⁻¹ ^ 2 :=
    (cbr_sub_lin_le f0 h2).trans (h49 hη2)
  have l3 : ‖cbr e5 h1 - 1 - ιC e5 * (η1O : C7)‖ ≤ 7⁻¹ ^ 2 :=
    (cbr_sub_lin_le e5 h1).trans (h49 hη1)
  -- the series
  have hκ : ‖-X‖ ≤ 1 := by
    rw [norm_neg]
    exact nX.le
  obtain ⟨YO, hYO⟩ : ∃ YO : O7, (YO : C7) = Y := ⟨⟨Y, mem_O7.mpr nY.le⟩, rfl⟩
  obtain ⟨C1O, hC1O⟩ : ∃ z : O7, (z : C7) = cbr e0 h1 := ⟨br e0 h1, rfl⟩
  obtain ⟨C2O, hC2O⟩ : ∃ z : O7, (z : C7) = cbr f0 h2 * cbr e5 h1 :=
    ⟨br f0 h2 * br e5 h1, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : PowerSeries O7, G = Gc e1 e2 e3 e4 hκ YO C1O C2O := ⟨_, rfl⟩
  obtain ⟨p0, p2, p3⟩ := coeff_prod e1 e2 hκ
  obtain ⟨q0, q2, q3⟩ := coeff_prod e3 e4 hκ
  have p1 := coeff_prod1 e1 e2 hκ
  have q1 := coeff_prod1 e3 e4 hκ
  have iP : ∀ n, ‖((coeff n (Bs e1 hκ * Bs e2 i_one) : O7) : C7)‖ ≤ 1 := fun n =>
    mem_O7.mp (coeff n (Bs e1 hκ * Bs e2 i_one)).2
  have iQ : ∀ n, ‖((coeff n (Bs e3 hκ * Bs e4 i_one) : O7) : C7)‖ ≤ 1 := fun n =>
    mem_O7.mp (coeff n (Bs e3 hκ * Bs e4 i_one)).2
  have ha1 : ∀ n, ‖((coeff n G : O7) : C7)‖ ≤ 1 := fun n => mem_O7.mp (coeff n G).2
  -- the coefficients
  have g0 : ((coeff 0 G : O7) : C7) =
      1 - Y * (cbr e0 h1 * 1 - 1) - cbr f0 h2 * cbr e5 h1 * 1 := by
    rw [hG, coe_coeff_Gc_zero, hYO, hC1O, hC2O, p0, q0]
  have gpos : ∀ n, n ≠ 0 → ((coeff n G : O7) : C7) =
      0 - Y * (cbr e0 h1 * ((coeff n (Bs e1 hκ * Bs e2 i_one) : O7) : C7) - 0) -
        cbr f0 h2 * cbr e5 h1 * ((coeff n (Bs e3 hκ * Bs e4 i_one) : O7) : C7) := by
    intro n hn
    rw [hG, coe_coeff_Gc_pos e1 e2 e3 e4 hκ YO C1O C2O hn, hYO, hC1O, hC2O]
  obtain ⟨ρ, hρeq, hρle⟩ : ∃ ρ : C7, (m : C7) * (a + X) * ((coeff 0 G : O7) : C7) =
      (b * (η1O : C7) - (a + X) * (η2O : C7)) + ρ ∧ ‖ρ‖ ≤ 7⁻¹ ^ 2 := by
    refine ⟨_, ?_, G0_bound nm nh nY.le l1 l2 l3 nU nV⟩
    rw [g0]
    exact G0_split hD' hb R0 R6 hd R5
  have hG1 : ‖((coeff 1 G : O7) : C7)‖ ≤ 7⁻¹ := by
    rw [gpos 1 (by norm_num)]
    exact G1_le nb nY.le p1 q1 sA1 sB1 sC1 sD1 hD' (iP 1) (iQ 1) nC1 nC2
  have j2 := J2 (X := X) sA1 sA2 sB1 sB2 sC1 sC2 sD1 sD2
  have key2 : 2 * b ^ 2 * (a + X) * (0 - Y * (((coeff 2 (Bs e1 hκ * Bs e2 i_one) : O7) : C7) - 0) -
      ((coeff 2 (Bs e3 hκ * Bs e4 i_one) : O7) : C7)) =
      -qcub a b d (a + X) - 2 * b ^ 2 * hessDet a b d X Y *
        ((coeff 2 (Bs e1 hκ * Bs e2 i_one) : O7) : C7) := by
    rw [eD, p2, q2]
    linear_combination j2
  have hG2 : ‖((coeff 2 G : O7) : C7)‖ ≤ 7⁻¹ := by
    rw [gpos 2 (by norm_num)]
    exact G2_le nb nh u2 nY.le (iP 2) (iQ 2) key2 hD hq nC1 nC2
  have j3 := J3 (X := X) sA1 sA2 sA3 sB1 sB2 sB3 sC1 sC2 sC3 sD1 sD2 sD3
  have key3 : 6 * b ^ 3 * (a + X) * (0 - Y * (((coeff 3 (Bs e1 hκ * Bs e2 i_one) : O7) : C7) - 0) -
      ((coeff 3 (Bs e3 hκ * Bs e4 i_one) : O7) : C7)) =
      -(b * X * (1 + X) * dqcub a b d (a + X)) +
        ((-b ^ 2 + 3 * b + (d + 1) * (a + X)) * qcub a b d (a + X) -
          6 * b ^ 3 * hessDet a b d X Y * ((coeff 3 (Bs e1 hκ * Bs e2 i_one) : O7) : C7)) := by
    rw [eD, p3, q3]
    linear_combination j3
  have hG3 : ‖((coeff 3 G : O7) : C7)‖ = 1 := by
    rw [gpos 3 (by norm_num)]
    exact G3_eq nb nh nX n1X u6 nY.le nd (iP 3) (iQ 3) key3 hD (lt_of_le_of_lt hq (by norm_num))
      hdq (lt_of_le_of_lt nC1 (by norm_num)) (lt_of_le_of_lt nC2 (by norm_num))
  -- a point gives a zero of the series, and is determined by it
  have key : ∀ (sO ξ : O7) (hs : ‖(sO : C7)‖ < 1) (hξ : ‖(ξ : C7)‖ < 1),
      (ξ : C7) = -(X * (sO : C7)) → ∀ p ∈ S, (sO : C7) = (p.1 - x0) / x0 →
        ((evO sO hs G : O7) : C7) = 0 ∧ p.2 = y0 * (cbr e0 h1 * (cbr e1 hξ * cbr e2 hs)) := by
    intro sO ξ hs hξ eξ p hp es
    obtain ⟨E1, E2, cx, cy⟩ := hS p hp
    obtain ⟨t, ht⟩ : ∃ t : C7, t = (p.2 - y0) / y0 := ⟨_, rfl⟩
    have hsx : (sO : C7) * x0 = p.1 - x0 := by
      rw [es]
      exact div_mul_cancel₀ _ hx00
    have hty : t * y0 = p.2 - y0 := by
      rw [ht]
      exact div_mul_cancel₀ _ hy00
    have nt : ‖t‖ < 1 := by
      rw [ht, norm_div, ny0, div_one]
      exact cy
    have ex' : p.1 = x0 * (1 + (sO : C7)) := by linear_combination (-1 : C7) * hsx
    have ey' : p.2 = y0 * (1 + t) := by linear_combination (-1 : C7) * hty
    have e1x : 1 - p.1 = (1 - x0) * (1 + -(X * (sO : C7))) := by
      linear_combination hsx + (sO : C7) * hXx
    have e1y : 1 - p.2 = (1 - y0) * (1 + -(Y * t)) := by linear_combination hty + t * hYy
    have k1 : (1 + -(X * (sO : C7))) ^ m =
        (1 + (η1O : C7)) * ((1 + (sO : C7)) ^ α * (1 + t) ^ β) := by
      have h : (1 - x0) ^ m * (1 + -(X * (sO : C7))) ^ m =
          (1 - x0) ^ m * ((1 + (η1O : C7)) * ((1 + (sO : C7)) ^ α * (1 + t) ^ β)) := by
        calc (1 - x0) ^ m * (1 + -(X * (sO : C7))) ^ m = (1 - p.1) ^ m := by rw [e1x, mul_pow]
          _ = (x0 * (1 + (sO : C7))) ^ α * (y0 * (1 + t)) ^ β := by rw [E1, ← ex', ← ey']
          _ = x0 ^ α * (1 + (sO : C7)) ^ α * (y0 ^ β * (1 + t) ^ β) := by
            rw [mul_zpow, mul_zpow]
          _ = x0 ^ α * y0 ^ β * ((1 + (sO : C7)) ^ α * (1 + t) ^ β) :=
            mul_mul_mul_comm _ _ _ _
          _ = (1 + (η1O : C7)) * (1 - x0) ^ m * ((1 + (sO : C7)) ^ α * (1 + t) ^ β) := by
            rw [E10]
          _ = (1 - x0) ^ m * ((1 + (η1O : C7)) * ((1 + (sO : C7)) ^ α * (1 + t) ^ β)) := by
            ring
      exact mul_left_cancel₀ (pow_ne_zero m h1x00) h
    have k2 : (1 + -(Y * t)) ^ m =
        (1 + (η2O : C7)) * ((1 + t) ^ δ * (1 + (sO : C7)) ^ β) := by
      have h : (1 - y0) ^ m * (1 + -(Y * t)) ^ m =
          (1 - y0) ^ m * ((1 + (η2O : C7)) * ((1 + t) ^ δ * (1 + (sO : C7)) ^ β)) := by
        calc (1 - y0) ^ m * (1 + -(Y * t)) ^ m = (1 - p.2) ^ m := by rw [e1y, mul_pow]
          _ = (x0 * (1 + (sO : C7))) ^ β * (y0 * (1 + t)) ^ δ := by rw [E2, ← ex', ← ey']
          _ = x0 ^ β * (1 + (sO : C7)) ^ β * (y0 ^ δ * (1 + t) ^ δ) := by
            rw [mul_zpow, mul_zpow]
          _ = x0 ^ β * y0 ^ δ * ((1 + (sO : C7)) ^ β * (1 + t) ^ δ) :=
            mul_mul_mul_comm _ _ _ _
          _ = (1 + (η2O : C7)) * (1 - y0) ^ m * ((1 + (sO : C7)) ^ β * (1 + t) ^ δ) := by
            rw [E20]
          _ = (1 - y0) ^ m * ((1 + (η2O : C7)) * ((1 + t) ^ δ * (1 + (sO : C7)) ^ β)) := by
            ring
      exact mul_left_cancel₀ (pow_ne_zero m h1y00) h
    rw [← eξ] at k1
    obtain ⟨q1', q2'⟩ := disc_eq hm hβ r0 r1 r2 r3 r4 r5 r6 hξ hs h1 h2 nY.le nt k1 k2
    have eκ : (ξ : C7) = -X * (sO : C7) := by rw [eξ, neg_mul]
    have hv := coe_evO_Gc e1 e2 e3 e4 hκ YO C1O C2O hs hξ eκ
    rw [← hG, hYO, hC1O, hC2O, ← q1', ← q2'] at hv
    refine ⟨?_, ?_⟩
    · rw [hv]
      ring
    · rw [← q1']
      exact ey'
  -- the zeros
  have small_of : ∀ p ∈ S, ‖(p.1 - x0) / x0‖ < 1 := by
    intro p hp
    rw [norm_div, nx0, div_one]
    exact (hS p hp).2.2.1
  have zero_of : ∀ p ∈ S,
      StrassmannC.ev (fun n => ((coeff n G : O7) : C7)) ((p.1 - x0) / x0) = 0 := by
    intro p hp
    have hlt := small_of p hp
    obtain ⟨sO, hsO⟩ : ∃ sO : O7, (sO : C7) = (p.1 - x0) / x0 :=
      ⟨⟨(p.1 - x0) / x0, mem_O7.mpr hlt.le⟩, rfl⟩
    have hs : ‖(sO : C7)‖ < 1 := by
      rw [hsO]
      exact hlt
    have hξlt : ‖-(X * (sO : C7))‖ < 1 := by
      rw [norm_neg, norm_mul, nX, one_mul]
      exact hs
    obtain ⟨ξ, hξe⟩ : ∃ ξ : O7, (ξ : C7) = -(X * (sO : C7)) :=
      ⟨⟨-(X * (sO : C7)), mem_O7.mpr hξlt.le⟩, rfl⟩
    have hξ : ‖(ξ : C7)‖ < 1 := by
      rw [hξe]
      exact hξlt
    obtain ⟨h0, -⟩ := key sO ξ hs hξ hξe p hp hsO
    rw [← hsO, ← coe_evO_eq_ev G hs]
    exact h0
  obtain ⟨T, hTdef⟩ : ∃ T : Finset C7, T = S.image fun p : C7 × C7 => (p.1 - x0) / x0 :=
    ⟨_, rfl⟩
  have hT : ∀ u ∈ T, ‖u‖ < 1 ∧ StrassmannC.ev (fun n => ((coeff n G : O7) : C7)) u = 0 := by
    intro u hu
    rw [hTdef] at hu
    obtain ⟨p, hp, hpu0⟩ := Finset.mem_image.mp hu
    have hpu : (p.1 - x0) / x0 = u := hpu0
    rw [← hpu]
    exact ⟨small_of p hp, zero_of p hp⟩
  have hinj : Set.InjOn (fun p : C7 × C7 => (p.1 - x0) / x0) (S : Set (C7 × C7)) := by
    intro p hp p' hp' hpp
    have hpS : p ∈ S := Finset.mem_coe.mp hp
    have hpS' : p' ∈ S := Finset.mem_coe.mp hp'
    have hpp' : (p.1 - x0) / x0 = (p'.1 - x0) / x0 := hpp
    have hlt : ‖(p.1 - x0) / x0‖ < 1 := small_of p hpS
    obtain ⟨sO, hsO⟩ : ∃ sO : O7, (sO : C7) = (p.1 - x0) / x0 :=
      ⟨⟨(p.1 - x0) / x0, mem_O7.mpr hlt.le⟩, rfl⟩
    have hs : ‖(sO : C7)‖ < 1 := by
      rw [hsO]
      exact hlt
    have hξlt : ‖-(X * (sO : C7))‖ < 1 := by
      rw [norm_neg, norm_mul, nX, one_mul]
      exact hs
    obtain ⟨ξ, hξe⟩ : ∃ ξ : O7, (ξ : C7) = -(X * (sO : C7)) :=
      ⟨⟨-(X * (sO : C7)), mem_O7.mpr hξlt.le⟩, rfl⟩
    have hξ : ‖(ξ : C7)‖ < 1 := by
      rw [hξe]
      exact hξlt
    obtain ⟨-, k2⟩ := key sO ξ hs hξ hξe p hpS hsO
    obtain ⟨-, k2'⟩ := key sO ξ hs hξ hξe p' hpS' (hsO.trans hpp')
    have ep1 : p.1 = p'.1 := by
      have h := (div_left_inj' hx00).mp hpp'
      exact sub_left_inj.mp h
    exact Prod.ext ep1 (k2.trans k2'.symm)
  have hcard : T.card = S.card := by
    rw [hTdef]
    exact Finset.card_image_of_injOn hinj
  -- the two cases
  refine ⟨fun hE => ?_, fun hN => ?_⟩
  · have hG0 : ‖((coeff 0 G : O7) : C7)‖ = 7⁻¹ := by
      have hlt : ‖ρ‖ < ‖b * (η1O : C7) - (a + X) * (η2O : C7)‖ := by
        rw [hE]
        exact lt_of_le_of_lt hρle (by norm_num)
      have e := nadd_of_lt hlt
      rw [← hρeq, norm_mul, norm_mul, nm, nh, one_mul, one_mul, hE] at e
      exact e
    refine ⟨?_, fun p hp => roots_E (fun n => ((coeff n G : O7) : C7)) ha1 hG0 hG1 hG2 hG3
      (small_of p hp) (zero_of p hp)⟩
    rw [← hcard]
    exact count_E (fun n => ((coeff n G : O7) : C7)) ha1 hG0 hG1 hG2 hG3 T hT
  · have hG0 : ‖((coeff 0 G : O7) : C7)‖ ≤ 7⁻¹ ^ 2 := by
      have e : ‖(m : C7) * (a + X) * ((coeff 0 G : O7) : C7)‖ ≤ 7⁻¹ ^ 2 := by
        rw [hρeq]
        exact nle_add hN hρle
      rwa [norm_mul, norm_mul, nm, nh, one_mul, one_mul] at e
    exact fun p hp => roots_nonE (fun n => ((coeff n G : O7) : C7)) ha1 hG0 hG1 hG2 hG3
      (small_of p hp) (zero_of p hp)

/-- **The chart coordinate.** In the `(t, D)` chart of `Val14` the coordinate is
`t = X(x) − X₀`, `X(x) = x/(1 − x)`, `X₀ = x₀/(1 − x₀)`; on the residue disc of `x₀` it has the
norm of `s = (x − x₀)/x₀`, so the bounds of `disc_core` are bounds on `‖t‖`. -/
theorem norm_chart_t {x0 x : C7} (nx0 : ‖x0‖ = 1) (n1x0 : ‖1 - x0‖ = 1) (hx : ‖x - x0‖ < 1) :
    ‖x / (1 - x) - x0 / (1 - x0)‖ = ‖(x - x0) / x0‖ := by
  have h1x00 : 1 - x0 ≠ 0 := fun h => by rw [h, norm_zero] at n1x0; exact zero_ne_one n1x0
  have n1x : ‖1 - x‖ = 1 := by
    have e : 1 - x = (1 - x0) + -(x - x0) := by ring
    have hlt : ‖-(x - x0)‖ < ‖1 - x0‖ := by
      rw [norm_neg, n1x0]
      exact hx
    rw [e, nadd_of_lt hlt, n1x0]
  have h1x0 : 1 - x ≠ 0 := fun h => by rw [h, norm_zero] at n1x; exact zero_ne_one n1x
  have e : x / (1 - x) - x0 / (1 - x0) = (x - x0) / ((1 - x) * (1 - x0)) := by
    rw [div_sub_div _ _ h1x0 h1x00]
    congr 1
    ring
  rw [e, norm_div, norm_div, norm_mul, n1x, n1x0, nx0, mul_one]

end NahmDR.Disc14
