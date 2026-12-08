import NahmDR.TCount
import NahmDR.Cubic22

/-!
# The local length of the Nahm equations at a determinant-nonunit point

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 22.2 and
23.9: "The actual Nahm-algebra bounds are local length one for `D ≠ 0`, two for `D = 0`,
`q ≠ 0`, and three for `D = q = 0`."

Let `A = (a b; b d)` have rational entries with common denominator `m` prime to `7`,
`a = α/m`, `b = β/m`, `d = δ/m`, with `b` a unit at `7`. The Nahm equations are

  `(1 - x)^m = x^α y^β`,  `(1 - y)^m = x^β y^δ`.

**Statement (`soft_core`).** Let `S` be a finite set of solutions in `ℂ₇²` with
`x, 1 - x, y, 1 - y` units, all in the residue disc of one of them, `(x₀, y₀)`, at which
`D = (a + X)(d + Y) - b²` is small (`X = x₀/(1 - x₀)`, `Y = y₀/(1 - y₀)`, `h = a + X`). Then
`|S| ≤ 2` if `q(h)` is a unit, and `|S| ≤ 3` if `q(h)` is small and `q'(h)` is a unit.

**Proof.** Write `x = x₀(1 + s)`, `y = y₀(1 + t)`. Dividing the equations by their values at
the base point gives

  `(1 - Xs)^m = (1 + s)^α (1 + t)^β`,  `(1 - Yt)^m = (1 + s)^β (1 + t)^δ`.

Roots of principal units of order prime to `7` are unique, so with the principal branches

  `1 + t = (1 - Xs)^{1/b} (1 + s)^{-a/b}`,  `1 - Yt = (1 - Xs)^{d/b} (1 + s)^{(b² - ad)/b}`

(`soft_eq`). Hence `s` is a zero in the open unit disc of

  `G(s) = 1 - Y((1 - Xs)^{1/b}(1 + s)^{-a/b} - 1) - (1 - Xs)^{d/b}(1 + s)^{(b² - ad)/b}`,

a power series over the integers of `ℂ₇` (`Gser`), and `s` determines the point. Its
coefficients are (`J2`, `J3`, generic identities in `a, b, d, X`)

  `G₀ = 0`,  `2b²h G₂ = -q(h) - 2b² D P₂`,
  `6b³h G₃ = (-b² + 3b + (d + 1)h) q(h) - b X(1 + X) q'(h) - 6b³ D P₃`

with `P₂, P₃` integral. So `G₂` is a unit if `q(h)` is, and `G₃` is a unit if `q(h)` is small
and `q'(h)` is a unit. Strassmann's theorem on the disc of the largest `‖s‖` bounds the number
of zeros (`TCount.card_le_two`, `card_le_three`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Chart1 NahmDR.FlatExtra
  NahmDR.Cubic22

namespace NahmDR.Soft22

/-! ## Strassmann with a unit cubic coefficient -/

theorem card_le_three (a : ℕ → C7) (ha1 : ∀ n, ‖a n‖ ≤ 1) (ha0 : a 0 = 0) (ha3 : ‖a 3‖ = 1)
    (T : Finset C7) (hT : ∀ t ∈ T, ‖t‖ < 1 ∧ StrassmannC.ev a t = 0) : T.card ≤ 3 := by
  classical
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · rw [hTe, Finset.card_empty]
    norm_num
  obtain ⟨c, hcT, hcmax⟩ := Finset.exists_max_image T (fun t => ‖t‖) hTne
  by_cases hc0 : c = 0
  · have hsub : ∀ t ∈ T, t = 0 := fun t ht => by
      have := hcmax t ht
      rw [hc0, norm_zero] at this
      exact norm_le_zero_iff.mp this
    have : T.card ≤ 1 := Finset.card_le_one.mpr fun s hs t ht => by rw [hsub s hs, hsub t ht]
    omega
  have hc1 : ‖c‖ < 1 := (hT c hcT).1
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hnull : StrassmannC.Null fun n => a n * c ^ n := by
    refine StrassmannC.Null.of_le (c := fun n => c ^ n) ?_ fun n => ?_
    · show Filter.Tendsto (fun n => ‖c ^ n‖) Filter.atTop (nhds 0)
      simp only [norm_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hc1
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha1 n)
  have hS : ∀ x ∈ T, ‖x‖ ≤ ‖c‖ ∧ StrassmannC.ev a x = 0 := fun x hx => ⟨hcmax x hx, (hT x hx).2⟩
  have hbig : ∀ n, 4 ≤ n → ‖a n‖ * ‖c‖ ^ n < ‖c‖ ^ 3 := fun n hn =>
    (mul_le_of_le_one_left (by positivity) (ha1 n)).trans_lt
      (pow_lt_pow_right_of_lt_one₀ hcpos hc1 (by omega))
  by_cases h3 : ‖a 1‖ * ‖c‖ ≤ ‖c‖ ^ 3 ∧ ‖a 2‖ * ‖c‖ ^ 2 ≤ ‖c‖ ^ 3
  · -- the cubic term is the last largest one
    refine card_zeros_C7_le a hc0 hnull 3 (fun n => ?_) (fun n hn => ?_) T hS
    · rw [ha3, one_mul]
      match n with
      | 0 => rw [ha0, norm_zero, zero_mul]; positivity
      | 1 => rw [pow_one]; exact h3.1
      | 2 => exact h3.2
      | 3 => rw [ha3, one_mul]
      | n + 4 => exact (hbig (n + 4) (by omega)).le
    · rw [ha3, one_mul]
      exact hbig n (by omega)
  · by_cases h2 : ‖a 1‖ * ‖c‖ ≤ ‖a 2‖ * ‖c‖ ^ 2
    · -- the quadratic term
      have h32 : ‖c‖ ^ 3 < ‖a 2‖ * ‖c‖ ^ 2 := by
        by_contra hge
        have hge' := not_lt.mp hge
        exact h3 ⟨h2.trans hge', hge'⟩
      refine (card_zeros_C7_le a hc0 hnull 2 (fun n => ?_) (fun n hn => ?_) T hS).trans
        (by norm_num)
      · match n with
        | 0 => rw [ha0, norm_zero, zero_mul]; positivity
        | 1 => rw [pow_one]; exact h2
        | 2 => exact le_rfl
        | 3 => rw [ha3, one_mul]; exact h32.le
        | n + 4 => exact ((hbig (n + 4) (by omega)).trans h32).le
      · match n, hn with
        | 0, h => exact absurd h (by norm_num)
        | 1, h => exact absurd h (by norm_num)
        | 2, h => exact absurd h (by norm_num)
        | 3, _ => rw [ha3, one_mul]; exact h32
        | n + 4, _ => exact (hbig (n + 4) (by omega)).trans h32
    · -- the linear term
      have h2' : ‖a 2‖ * ‖c‖ ^ 2 < ‖a 1‖ * ‖c‖ := not_le.mp h2
      have h31 : ‖c‖ ^ 3 < ‖a 1‖ * ‖c‖ := by
        by_contra hge
        have hge' := not_lt.mp hge
        exact h3 ⟨hge', (h2'.trans_le hge').le⟩
      have hc1' : ‖a 1‖ * ‖c‖ ^ 1 = ‖a 1‖ * ‖c‖ := by rw [pow_one]
      refine (card_zeros_C7_le a hc0 hnull 1 (fun n => ?_) (fun n hn => ?_) T hS).trans
        (by norm_num)
      · rw [hc1']
        match n with
        | 0 => rw [ha0, norm_zero, zero_mul]; positivity
        | 1 => rw [pow_one]
        | 2 => exact h2'.le
        | 3 => rw [ha3, one_mul]; exact h31.le
        | n + 4 => exact ((hbig (n + 4) (by omega)).trans h31).le
      · rw [hc1']
        match n, hn with
        | 0, h => exact absurd h (by norm_num)
        | 1, h => exact absurd h (by norm_num)
        | 2, _ => exact h2'
        | 3, _ => rw [ha3, one_mul]; exact h31
        | n + 4, _ => exact (hbig (n + 4) (by omega)).trans h31

/-! ## Principal branches in `ℂ₇` -/

/-- The branch value `(1 + ξ)^c` as an element of `ℂ₇`. -/
def cbr (c : ℤ_[7]) {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) : C7 := ((br c hξ : O7) : C7)

theorem cbr_add (c c' : ℤ_[7]) {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) :
    cbr (c + c') hξ = cbr c hξ * cbr c' hξ := by
  have h : br (c + c') hξ = br c hξ * br c' hξ := by
    unfold br
    rw [binomialSeries_add, map_mul]
  exact congrArg (fun z : O7 => (z : C7)) h

theorem cbr_zero {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) : cbr 0 hξ = 1 := by
  have h : br 0 hξ ^ 1 = (1 + ξ) ^ 0 := br_pow (N := 1) (M := 0) 0 hξ (by simp)
  rw [pow_one, pow_zero] at h
  exact congrArg (fun z : O7 => (z : C7)) h

theorem cbr_one {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) : cbr 1 hξ = 1 + (ξ : C7) := by
  have h : br 1 hξ ^ 1 = (1 + ξ) ^ 1 := br_pow (N := 1) (M := 1) 1 hξ (by simp)
  rw [pow_one, pow_one] at h
  exact congrArg (fun z : O7 => (z : C7)) h

theorem cbr_npow (c : ℤ_[7]) {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) (N : ℕ) :
    cbr c hξ ^ N = cbr ((N : ℤ_[7]) * c) hξ := by
  have h : br c hξ ^ N = br ((N : ℤ_[7]) * c) hξ := by
    unfold br
    rw [← map_pow, binomialSeries_pow]
  exact congrArg (fun z : O7 => (z : C7)) h

theorem cbr_neg (c : ℤ_[7]) {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) : cbr (-c) hξ = (cbr c hξ)⁻¹ := by
  have h : cbr (-c) hξ * cbr c hξ = 1 := by
    rw [← cbr_add, neg_add_cancel, cbr_zero]
  exact eq_inv_of_mul_eq_one_left h

theorem cbr_zpow (c : ℤ_[7]) {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) (k : ℤ) :
    cbr c hξ ^ k = cbr ((k : ℤ_[7]) * c) hξ := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, Int.cast_natCast, cbr_npow]
  · rw [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast, neg_mul, cbr_neg, cbr_npow]

/-- An integer exponent: the branch is the power. -/
theorem cbr_int {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) (k : ℤ) :
    cbr (k : ℤ_[7]) hξ = (1 + (ξ : C7)) ^ k := by
  rw [← cbr_one hξ, cbr_zpow, mul_one]

theorem cbr_nat {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) (n : ℕ) :
    cbr (n : ℤ_[7]) hξ = (1 + (ξ : C7)) ^ n := by
  have h := cbr_int hξ (n : ℤ)
  rwa [Int.cast_natCast, zpow_natCast] at h

/-- The branch value is a principal unit. -/
theorem cbr_pu (c : ℤ_[7]) {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) : ‖cbr c hξ - 1‖ < 1 :=
  norm_br_sub_one_lt c hξ

/-- Products of principal units. -/
theorem pu_mul {u v : C7} (hu : ‖u - 1‖ < 1) (hv : ‖v - 1‖ < 1) : ‖u * v - 1‖ < 1 := by
  have nu : ‖u‖ = 1 := norm_eq_one_of_norm_sub_one_lt hu
  have e : u * v - 1 = u * (v - 1) + (u - 1) := by ring
  rw [e]
  refine nlt_add ?_ hu
  rw [norm_mul, nu, one_mul]
  exact hv

/-- Principal units have unique roots of an integer order that is a unit. -/
theorem zroot_unique {k : ℤ} (hk : ‖(k : C7)‖ = 1) {u v : C7} (hu : ‖u - 1‖ < 1)
    (hv : ‖v - 1‖ < 1) (h : u ^ k = v ^ k) : u = v := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, zpow_natCast] at h
    rw [Int.cast_natCast] at hk
    exact eq_of_pow_eq_pow hk hu hv h
  · rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast] at h
    rw [Int.cast_neg, norm_neg, Int.cast_natCast] at hk
    exact eq_of_pow_eq_pow hk hu hv (inv_injective h)

/-! ## The equations between two nearby solutions -/

/-- **The principal branches.** From the two equations between the deviations `s, t`:
`1 + t = (1 + ξ)^{e₁} (1 + s)^{e₂}` and `1 - Yt = (1 + ξ)^{e₃} (1 + s)^{e₄}`, where
`ξ = -Xs`, `β e₁ = m`, `β e₂ = -α`, `m e₃ = δ e₁`, `m e₄ = β + δ e₂`. -/
theorem soft_eq {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (hβ : ‖(β : C7)‖ = 1)
    {e1 e2 e3 e4 : ℤ_[7]} (r1 : (β : ℤ_[7]) * e1 = (m : ℤ_[7]))
    (r2 : (β : ℤ_[7]) * e2 = -(α : ℤ_[7]))
    (r3 : (m : ℤ_[7]) * e3 = (δ : ℤ_[7]) * e1)
    (r4 : (m : ℤ_[7]) * e4 = (β : ℤ_[7]) + (δ : ℤ_[7]) * e2)
    {ξ sO : O7} (hξ : ‖(ξ : C7)‖ < 1) (hs : ‖(sO : C7)‖ < 1) {Y t : C7} (hY : ‖Y‖ ≤ 1)
    (ht : ‖t‖ < 1)
    (k1 : (1 + (ξ : C7)) ^ m = (1 + (sO : C7)) ^ α * (1 + t) ^ β)
    (k2 : (1 + -(Y * t)) ^ m = (1 + t) ^ δ * (1 + (sO : C7)) ^ β) :
    1 + t = cbr e1 hξ * cbr e2 hs ∧ 1 + -(Y * t) = cbr e3 hξ * cbr e4 hs := by
  have h1s : (1 : C7) + (sO : C7) ≠ 0 := by
    intro h0
    have e : (sO : C7) = -1 := by linear_combination h0
    rw [e, norm_neg, norm_one] at hs
    exact lt_irrefl _ hs
  -- the first relation
  have hu : ‖cbr e1 hξ * cbr e2 hs - 1‖ < 1 := pu_mul (cbr_pu e1 hξ) (cbr_pu e2 hs)
  have hv : ‖(1 + t) - 1‖ < 1 := by
    rw [add_sub_cancel_left]
    exact ht
  have p1 : (cbr e1 hξ * cbr e2 hs) ^ β = (1 + t) ^ β := by
    rw [mul_zpow, cbr_zpow, cbr_zpow, r1, r2, cbr_nat, ← Int.cast_neg, cbr_int, k1, zpow_neg]
    rw [mul_comm ((1 + (sO : C7)) ^ α) ((1 + t) ^ β), mul_assoc,
      mul_inv_cancel₀ (zpow_ne_zero α h1s), mul_one]
  have ht1 : cbr e1 hξ * cbr e2 hs = 1 + t := zroot_unique hβ hu hv p1
  -- the second relation
  have hw : ‖cbr e3 hξ * cbr e4 hs - 1‖ < 1 := pu_mul (cbr_pu e3 hξ) (cbr_pu e4 hs)
  have hYt : ‖(1 + -(Y * t)) - 1‖ < 1 := by
    rw [add_sub_cancel_left, norm_neg, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hY) ht
  have p2 : (1 + -(Y * t)) ^ m = (cbr e3 hξ * cbr e4 hs) ^ m := by
    rw [mul_pow, cbr_npow, cbr_npow, r3, r4, cbr_add, ← cbr_zpow, ← cbr_zpow, cbr_int, k2,
      ← ht1, mul_zpow]
    rw [mul_assoc, mul_comm (cbr e2 hs ^ δ)]
  exact ⟨ht1.symm, eq_of_pow_eq_pow (C7.norm_natCast_eq_one hm) hYt hw p2⟩

/-! ## The series -/

/-- The coefficients of `(1 + κ s)^c`. -/
def bs (c : ℤ_[7]) (κ : C7) (n : ℕ) : C7 := ιC (Ring.choose c n) * κ ^ n

theorem norm_bs (c : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (n : ℕ) : ‖bs c κ n‖ ≤ 1 := by
  unfold bs
  rw [norm_mul, norm_ιC, norm_pow]
  exact mul_le_one₀ (PadicInt.norm_le_one _) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) hκ)

/-- `(1 + κ X)^c` as a series over the integers of `ℂ₇`. -/
def Bs (c : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) : PowerSeries O7 :=
  PowerSeries.mk fun n => ⟨bs c κ n, mem_O7.mpr (norm_bs c hκ n)⟩

theorem coe_coeff_Bs (c : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (n : ℕ) :
    ((coeff n (Bs c hκ) : O7) : C7) = bs c κ n := by
  have h : coeff n (Bs c hκ) = ⟨bs c κ n, mem_O7.mpr (norm_bs c hκ n)⟩ := by
    rw [Bs, coeff_mk]
  exact congrArg (fun z : O7 => (z : C7)) h

/-- The value of `Bs` at a point of the open disc is the branch value. -/
theorem coe_evO_Bs (c : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) {t ξ : O7} (ht : ‖(t : C7)‖ < 1)
    (hξ : ‖(ξ : C7)‖ < 1) (e : (ξ : C7) = κ * (t : C7)) :
    ((evO t ht (Bs c hκ) : O7) : C7) = cbr c hξ := by
  unfold cbr
  rw [coe_evO_eq_ev _ ht, br, coe_eval₂Hom_eq_ev _ hξ, StrassmannC.ev, StrassmannC.ev, e]
  refine tsum_congr fun n => ?_
  rw [coe_coeff_Bs, binomialSeries_coeff, smul_eq_mul, mul_one, bs, mul_pow]
  ring

/-- The series `G` of the module docstring, with `κ = -X`. -/
def Gser (e1 e2 e3 e4 : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (YO : O7) : PowerSeries O7 :=
  1 - C YO * (Bs e1 hκ * Bs e2 i_one - 1) - Bs e3 hκ * Bs e4 i_one

/-- The value of `G`. -/
theorem coe_evO_Gser (e1 e2 e3 e4 : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (YO : O7) {t ξ : O7}
    (ht : ‖(t : C7)‖ < 1) (hξ : ‖(ξ : C7)‖ < 1) (e : (ξ : C7) = κ * (t : C7)) :
    ((evO t ht (Gser e1 e2 e3 e4 hκ YO) : O7) : C7) =
      1 - (YO : C7) * (cbr e1 hξ * cbr e2 ht - 1) - cbr e3 hξ * cbr e4 ht := by
  have e' : (t : C7) = 1 * (t : C7) := (one_mul _).symm
  rw [← coe_evO_Bs e1 hκ ht hξ e, ← coe_evO_Bs e2 i_one ht ht e', ← coe_evO_Bs e3 hκ ht hξ e,
    ← coe_evO_Bs e4 i_one ht ht e']
  have h : evO t ht (Gser e1 e2 e3 e4 hκ YO) =
      1 - YO * (evO t ht (Bs e1 hκ) * evO t ht (Bs e2 i_one) - 1) -
        evO t ht (Bs e3 hκ) * evO t ht (Bs e4 i_one) := by
    simp only [Gser, map_sub, map_mul, map_one, NahmDR.TCount.evO_C]
  exact congrArg (fun z : O7 => (z : C7)) h

/-! ## Coefficients -/

theorem coeff_three_mul' {R : Type*} [CommRing R] (f g : PowerSeries R) :
    coeff 3 (f * g) = coeff 0 f * coeff 3 g + coeff 1 f * coeff 2 g + coeff 2 f * coeff 1 g +
      coeff 3 f * coeff 0 g := by
  have h3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by exact rfl
  rw [coeff_mul, h3, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton, add_assoc, add_assoc]
  all_goals decide

theorem cc_mul0 (f g : PowerSeries O7) :
    ((coeff 0 (f * g) : O7) : C7) = ((coeff 0 f : O7) : C7) * ((coeff 0 g : O7) : C7) :=
  congrArg (fun z : O7 => (z : C7)) (NahmDR.TCount.coeff_zero_mul' f g)

theorem cc_mul2 (f g : PowerSeries O7) :
    ((coeff 2 (f * g) : O7) : C7) =
      ((coeff 0 f : O7) : C7) * ((coeff 2 g : O7) : C7) +
          ((coeff 1 f : O7) : C7) * ((coeff 1 g : O7) : C7) +
        ((coeff 2 f : O7) : C7) * ((coeff 0 g : O7) : C7) :=
  congrArg (fun z : O7 => (z : C7)) (NahmDR.TCount.coeff_two_mul' f g)

theorem cc_mul3 (f g : PowerSeries O7) :
    ((coeff 3 (f * g) : O7) : C7) =
      ((coeff 0 f : O7) : C7) * ((coeff 3 g : O7) : C7) +
            ((coeff 1 f : O7) : C7) * ((coeff 2 g : O7) : C7) +
          ((coeff 2 f : O7) : C7) * ((coeff 1 g : O7) : C7) +
        ((coeff 3 f : O7) : C7) * ((coeff 0 g : O7) : C7) :=
  congrArg (fun z : O7 => (z : C7)) (coeff_three_mul' f g)

/-- The low coefficients of `(1 + κ s)^c (1 + s)^{c'}`. -/
theorem coeff_prod (c c' : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) :
    ((coeff 0 (Bs c hκ * Bs c' i_one) : O7) : C7) = 1 ∧
      ((coeff 2 (Bs c hκ * Bs c' i_one) : O7) : C7) =
          ιC (Ring.choose c' 2) + ιC (Ring.choose c 1) * κ * ιC (Ring.choose c' 1) +
            ιC (Ring.choose c 2) * κ ^ 2 ∧
        ((coeff 3 (Bs c hκ * Bs c' i_one) : O7) : C7) =
          ιC (Ring.choose c' 3) + ιC (Ring.choose c 1) * κ * ιC (Ring.choose c' 2) +
              ιC (Ring.choose c 2) * κ ^ 2 * ιC (Ring.choose c' 1) +
            ιC (Ring.choose c 3) * κ ^ 3 := by
  have z : ∀ e : ℤ_[7], ιC (Ring.choose e 0) = 1 := fun e => by
    rw [Ring.choose_zero_right, map_one]
  refine ⟨?_, ?_, ?_⟩
  · simp only [cc_mul0, coe_coeff_Bs, bs, z]
    ring
  · simp only [cc_mul2, coe_coeff_Bs, bs, z]
    ring
  · simp only [cc_mul3, coe_coeff_Bs, bs, z]
    ring

/-- The constant coefficient of `G`. -/
theorem coe_coeff_G_zero (e1 e2 e3 e4 : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (YO : O7) :
    ((coeff 0 (Gser e1 e2 e3 e4 hκ YO) : O7) : C7) =
      1 - (YO : C7) * (((coeff 0 (Bs e1 hκ * Bs e2 i_one) : O7) : C7) - 1) -
        ((coeff 0 (Bs e3 hκ * Bs e4 i_one) : O7) : C7) := by
  have h : coeff 0 (Gser e1 e2 e3 e4 hκ YO) =
      1 - YO * (coeff 0 (Bs e1 hκ * Bs e2 i_one) - 1) - coeff 0 (Bs e3 hκ * Bs e4 i_one) := by
    rw [Gser, map_sub, map_sub, coeff_C_mul, map_sub, coeff_one, if_pos rfl]
  exact congrArg (fun z : O7 => (z : C7)) h

/-- The higher coefficients of `G`. -/
theorem coe_coeff_G_pos (e1 e2 e3 e4 : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (YO : O7) {n : ℕ}
    (hn : n ≠ 0) :
    ((coeff n (Gser e1 e2 e3 e4 hκ YO) : O7) : C7) =
      0 - (YO : C7) * (((coeff n (Bs e1 hκ * Bs e2 i_one) : O7) : C7) - 0) -
        ((coeff n (Bs e3 hκ * Bs e4 i_one) : O7) : C7) := by
  have h : coeff n (Gser e1 e2 e3 e4 hκ YO) =
      0 - YO * (coeff n (Bs e1 hκ * Bs e2 i_one) - 0) - coeff n (Bs e3 hκ * Bs e4 i_one) := by
    rw [Gser, map_sub, map_sub, coeff_C_mul, map_sub, coeff_one, if_neg hn]
  exact congrArg (fun z : O7 => (z : C7)) h

/-! ## Binomial coefficients -/

/-- The first binomial coefficients of an exponent in `ℤ₇`, in `ℂ₇`. -/
theorem choose_vals (e : ℤ_[7]) :
    ιC (Ring.choose e 1) = ιC e ∧ 2 * ιC (Ring.choose e 2) = ιC e * (ιC e - 1) ∧
      6 * ιC (Ring.choose e 3) = ιC e * (ιC e - 1) * (ιC e - 2) := by
  have h1 : ∀ r : ℤ_[7], Ring.choose r 1 = r := by
    intro r
    have h := choose_absorb r 0
    rw [Nat.cast_zero, zero_add, one_mul, Ring.choose_zero_right, mul_one] at h
    exact h
  have e2 : (1 : ℤ_[7]) + 1 = 2 := by norm_num
  have h2 : ∀ r : ℤ_[7], 2 * Ring.choose r 2 = r * (r - 1) := by
    intro r
    have h := choose_absorb r 1
    rw [h1 (r - 1), Nat.cast_one, e2] at h
    exact h
  have e3 : ((2 : ℕ) : ℤ_[7]) + 1 = 3 := by norm_num
  have h30 : (3 : ℤ_[7]) * Ring.choose e 3 = e * Ring.choose (e - 1) 2 := by
    have h := choose_absorb e 2
    rw [e3] at h
    exact h
  have h3 : 6 * Ring.choose e 3 = e * (e - 1) * (e - 2) := by
    have h' := h2 (e - 1)
    linear_combination 2 * h30 + e * h'
  refine ⟨?_, ?_, ?_⟩
  · rw [h1 e]
  · have h := congrArg ιC (h2 e)
    simpa only [map_mul, map_sub, map_one, map_ofNat] using h
  · have h := congrArg ιC h3
    simpa only [map_mul, map_sub, map_one, map_ofNat] using h

/-- The binomial coefficients scaled by powers of `b`, for the exponent `F/b`. -/
theorem scaled_choose {b E F A1 A2 A3 : C7} (hF : b * E = F) (h1 : A1 = E)
    (h2 : 2 * A2 = E * (E - 1)) (h3 : 6 * A3 = E * (E - 1) * (E - 2)) :
    b * A1 = F ∧ 2 * b ^ 2 * A2 = F * (F - b) ∧ 6 * b ^ 3 * A3 = F * (F - b) * (F - 2 * b) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, hF]
  · linear_combination b ^ 2 * h2 + (b * E + F - b) * hF
  · linear_combination b ^ 3 * h3 +
      ((b * E) ^ 2 + b * E * F + F ^ 2 - 3 * b * (b * E + F) + 2 * b ^ 2) * hF

/-! ## The quadratic and cubic coefficients -/

section Alg

variable {R : Type*} [CommRing R]

/-- **The quadratic coefficient on `D = 0`** is `-q(h)/(2b²h)`. -/
theorem J2 {a b d X A1 A2 B1 B2 C1 C2 D1 D2 : R}
    (hA1 : b * A1 = 1) (hA2 : 2 * b ^ 2 * A2 = 1 * (1 - b))
    (hB1 : b * B1 = -a) (hB2 : 2 * b ^ 2 * B2 = -a * (-a - b))
    (hC1 : b * C1 = d) (hC2 : 2 * b ^ 2 * C2 = d * (d - b))
    (hD1 : b * D1 = b ^ 2 - a * d)
    (hD2 : 2 * b ^ 2 * D2 = (b ^ 2 - a * d) * (b ^ 2 - a * d - b)) :
    2 * b ^ 2 * (-(b ^ 2 - d * (a + X)) * (B2 + A1 * -X * B1 + A2 * (-X) ^ 2) +
        -(a + X) * (D2 + C1 * -X * D1 + C2 * (-X) ^ 2)) = -qcub a b d (a + X) := by
  unfold qcub
  linear_combination
    (-(b ^ 2 - d * (a + X))) * hB2 + (-(b ^ 2 - d * (a + X)) * (-X) * 2 * (b * B1)) * hA1 +
      (-(b ^ 2 - d * (a + X)) * (-X) * 2 * 1) * hB1 + (-(b ^ 2 - d * (a + X)) * X ^ 2) * hA2 +
      (-(a + X)) * hD2 + (-(a + X) * (-X) * 2 * (b * D1)) * hC1 +
      (-(a + X) * (-X) * 2 * d) * hD1 + (-(a + X) * X ^ 2) * hC2

/-- **The cubic coefficient on `D = 0`** is
`((-b² + 3b + (d + 1)h) q(h) - b X(1 + X) q'(h))/(6b³h)`. -/
theorem J3 {a b d X A1 A2 A3 B1 B2 B3 C1 C2 C3 D1 D2 D3 : R}
    (hA1 : b * A1 = 1) (hA2 : 2 * b ^ 2 * A2 = 1 * (1 - b))
    (hA3 : 6 * b ^ 3 * A3 = 1 * (1 - b) * (1 - 2 * b))
    (hB1 : b * B1 = -a) (hB2 : 2 * b ^ 2 * B2 = -a * (-a - b))
    (hB3 : 6 * b ^ 3 * B3 = -a * (-a - b) * (-a - 2 * b))
    (hC1 : b * C1 = d) (hC2 : 2 * b ^ 2 * C2 = d * (d - b))
    (hC3 : 6 * b ^ 3 * C3 = d * (d - b) * (d - 2 * b))
    (hD1 : b * D1 = b ^ 2 - a * d)
    (hD2 : 2 * b ^ 2 * D2 = (b ^ 2 - a * d) * (b ^ 2 - a * d - b))
    (hD3 : 6 * b ^ 3 * D3 = (b ^ 2 - a * d) * (b ^ 2 - a * d - b) * (b ^ 2 - a * d - 2 * b)) :
    6 * b ^ 3 * (-(b ^ 2 - d * (a + X)) *
          (B3 + A1 * -X * B2 + A2 * (-X) ^ 2 * B1 + A3 * (-X) ^ 3) +
        -(a + X) * (D3 + C1 * -X * D2 + C2 * (-X) ^ 2 * D1 + C3 * (-X) ^ 3)) =
      (-b ^ 2 + 3 * b + (d + 1) * (a + X)) * qcub a b d (a + X) -
        b * X * (1 + X) * dqcub a b d (a + X) := by
  unfold qcub dqcub
  linear_combination
    (-(b ^ 2 - d * (a + X))) * hB3 +
      (-(b ^ 2 - d * (a + X)) * (-X) * 3 * (2 * b ^ 2 * B2)) * hA1 +
      (-(b ^ 2 - d * (a + X)) * (-X) * 3 * 1) * hB2 +
      (-(b ^ 2 - d * (a + X)) * X ^ 2 * 3 * (b * B1)) * hA2 +
      (-(b ^ 2 - d * (a + X)) * X ^ 2 * 3 * (1 * (1 - b))) * hB1 +
      (-(b ^ 2 - d * (a + X)) * (-X ^ 3)) * hA3 +
      (-(a + X)) * hD3 + (-(a + X) * (-X) * 3 * (2 * b ^ 2 * D2)) * hC1 +
      (-(a + X) * (-X) * 3 * d) * hD2 + (-(a + X) * X ^ 2 * 3 * (b * D1)) * hC2 +
      (-(a + X) * X ^ 2 * 3 * (d * (d - b))) * hD1 + (-(a + X) * (-X ^ 3)) * hC3

end Alg

/-! ## The count -/

/-- **The local length at a determinant-nonunit point**: at most two solutions in the residue
disc if `q(h)` is a unit, at most three if `q(h)` is small and `q'(h)` is a unit. -/
theorem soft_core {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (hβ : ‖(β : C7)‖ = 1)
    {a b d : C7} (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    (S : Finset (C7 × C7)) (x0 y0 : C7) (hp0 : (x0, y0) ∈ S)
    (hS : ∀ p ∈ S, ‖p.1‖ = 1 ∧ ‖1 - p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
      (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1 - x0‖ < 1 ∧ ‖p.2 - y0‖ < 1)
    {X Y : C7} (hXx : X * (1 - x0) = x0) (hYy : Y * (1 - y0) = y0)
    (hD : ‖hessDet a b d X Y‖ < 1) :
    (‖qcub a b d (a + X)‖ = 1 → S.card ≤ 2) ∧
      (‖dqcub a b d (a + X)‖ = 1 → ‖qcub a b d (a + X)‖ < 1 → S.card ≤ 3) := by
  classical
  obtain ⟨nx0, n1x0, ny0, n1y0, E10, E20, -, -⟩ := hS (x0, y0) hp0
  simp only at nx0 n1x0 ny0 n1y0 E10 E20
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
  have nh : ‖a + X‖ = 1 := by
    have hprod : ‖(a + X) * (d + Y)‖ = 1 := by
      have e : (a + X) * (d + Y) = b ^ 2 + hessDet a b d X Y := by
        unfold hessDet
        ring
      have hlt : ‖hessDet a b d X Y‖ < ‖b ^ 2‖ := by
        rw [norm_pow, nb, one_pow]
        exact hD
      rw [e, ultra_norm_add_of_lt hlt, norm_pow, nb, one_pow]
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
  obtain ⟨e1, e2, e3, e4, r1, r2, r3, r4⟩ : ∃ e1 e2 e3 e4 : ℤ_[7],
      (β : ℤ_[7]) * e1 = (m : ℤ_[7]) ∧ (β : ℤ_[7]) * e2 = -(α : ℤ_[7]) ∧
        (m : ℤ_[7]) * e3 = (δ : ℤ_[7]) * e1 ∧
          (m : ℤ_[7]) * e4 = (β : ℤ_[7]) + (δ : ℤ_[7]) * e2 := by
    refine ⟨(m : ℤ_[7]) * βi, -(α : ℤ_[7]) * βi, (δ : ℤ_[7]) * βi,
      ((β : ℤ_[7]) * β - α * δ) * βi * mi, ?_, ?_, ?_, ?_⟩
    · linear_combination (m : ℤ_[7]) * hβi
    · linear_combination (-(α : ℤ_[7])) * hβi
    · ring
    · linear_combination (((β : ℤ_[7]) * β - α * δ) * βi) * hmi + (β : ℤ_[7]) * hβi
  -- the exponents in `ℂ₇`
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
  -- the series
  have hκ : ‖-X‖ ≤ 1 := by
    rw [norm_neg]
    exact nX.le
  obtain ⟨YO, hYO⟩ : ∃ YO : O7, (YO : C7) = Y := ⟨⟨Y, mem_O7.mpr nY.le⟩, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : PowerSeries O7, G = Gser e1 e2 e3 e4 hκ YO := ⟨_, rfl⟩
  obtain ⟨p0, p2, p3⟩ := coeff_prod e1 e2 hκ
  obtain ⟨q0, q2, q3⟩ := coeff_prod e3 e4 hκ
  have iP : ∀ n, ‖((coeff n (Bs e1 hκ * Bs e2 i_one) : O7) : C7)‖ ≤ 1 := fun n =>
    mem_O7.mp (coeff n (Bs e1 hκ * Bs e2 i_one)).2
  have ha1 : ∀ n, ‖((coeff n G : O7) : C7)‖ ≤ 1 := fun n => mem_O7.mp (coeff n G).2
  have g0 : ((coeff 0 G : O7) : C7) = 0 := by
    rw [hG, coe_coeff_G_zero, p0, q0]
    ring
  -- a point gives a zero of the series, and is determined by it
  have key : ∀ (sO ξ : O7) (hs : ‖(sO : C7)‖ < 1) (hξ : ‖(ξ : C7)‖ < 1),
      (ξ : C7) = -(X * (sO : C7)) → ∀ p ∈ S, (sO : C7) = (p.1 - x0) / x0 →
        ((evO sO hs G : O7) : C7) = 0 ∧ p.2 = y0 * (cbr e1 hξ * cbr e2 hs) := by
    intro sO ξ hs hξ eξ p hp es
    obtain ⟨nx, n1x, ny, n1y, E1, E2, cx, cy⟩ := hS p hp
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
    have k1 : (1 + -(X * (sO : C7))) ^ m = (1 + (sO : C7)) ^ α * (1 + t) ^ β := by
      have h : (1 - x0) ^ m * (1 + -(X * (sO : C7))) ^ m =
          (1 - x0) ^ m * ((1 + (sO : C7)) ^ α * (1 + t) ^ β) := by
        calc (1 - x0) ^ m * (1 + -(X * (sO : C7))) ^ m = (1 - p.1) ^ m := by rw [e1x, mul_pow]
          _ = (x0 * (1 + (sO : C7))) ^ α * (y0 * (1 + t)) ^ β := by rw [E1, ← ex', ← ey']
          _ = x0 ^ α * (1 + (sO : C7)) ^ α * (y0 ^ β * (1 + t) ^ β) := by
            rw [mul_zpow, mul_zpow]
          _ = x0 ^ α * y0 ^ β * ((1 + (sO : C7)) ^ α * (1 + t) ^ β) := mul_mul_mul_comm _ _ _ _
          _ = (1 - x0) ^ m * ((1 + (sO : C7)) ^ α * (1 + t) ^ β) := by rw [E10]
      exact mul_left_cancel₀ (pow_ne_zero m h1x00) h
    have k2 : (1 + -(Y * t)) ^ m = (1 + t) ^ δ * (1 + (sO : C7)) ^ β := by
      have h : (1 - y0) ^ m * (1 + -(Y * t)) ^ m =
          (1 - y0) ^ m * ((1 + t) ^ δ * (1 + (sO : C7)) ^ β) := by
        calc (1 - y0) ^ m * (1 + -(Y * t)) ^ m = (1 - p.2) ^ m := by rw [e1y, mul_pow]
          _ = (x0 * (1 + (sO : C7))) ^ β * (y0 * (1 + t)) ^ δ := by rw [E2, ← ex', ← ey']
          _ = x0 ^ β * (1 + (sO : C7)) ^ β * (y0 ^ δ * (1 + t) ^ δ) := by
            rw [mul_zpow, mul_zpow]
          _ = x0 ^ β * y0 ^ δ * ((1 + (sO : C7)) ^ β * (1 + t) ^ δ) := mul_mul_mul_comm _ _ _ _
          _ = x0 ^ β * y0 ^ δ * ((1 + t) ^ δ * (1 + (sO : C7)) ^ β) := by
            rw [mul_comm ((1 + (sO : C7)) ^ β) ((1 + t) ^ δ)]
          _ = (1 - y0) ^ m * ((1 + t) ^ δ * (1 + (sO : C7)) ^ β) := by rw [E20]
      exact mul_left_cancel₀ (pow_ne_zero m h1y00) h
    rw [← eξ] at k1
    obtain ⟨q1, q2'⟩ := soft_eq hm hβ r1 r2 r3 r4 hξ hs nY.le nt k1 k2
    have eκ : (ξ : C7) = -X * (sO : C7) := by rw [eξ, neg_mul]
    have hv := coe_evO_Gser e1 e2 e3 e4 hκ YO hs hξ eκ
    rw [← hG, ← q1, ← q2', hYO] at hv
    refine ⟨?_, ?_⟩
    · rw [hv]
      ring
    · rw [← q1]
      exact ey'
  -- the zeros
  obtain ⟨T, hTdef⟩ : ∃ T : Finset C7, T = S.image fun p : C7 × C7 => (p.1 - x0) / x0 :=
    ⟨_, rfl⟩
  have small_of : ∀ p ∈ S, ‖(p.1 - x0) / x0‖ < 1 := by
    intro p hp
    rw [norm_div, nx0, div_one]
    exact (hS p hp).2.2.2.2.2.2.1
  have hT : ∀ u ∈ T, ‖u‖ < 1 ∧ StrassmannC.ev (fun n => ((coeff n G : O7) : C7)) u = 0 := by
    intro u hu
    rw [hTdef] at hu
    obtain ⟨p, hp, hpu0⟩ := Finset.mem_image.mp hu
    have hpu : (p.1 - x0) / x0 = u := hpu0
    have hlt : ‖u‖ < 1 := by
      rw [← hpu]
      exact small_of p hp
    obtain ⟨sO, hsO⟩ : ∃ sO : O7, (sO : C7) = u := ⟨⟨u, mem_O7.mpr hlt.le⟩, rfl⟩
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
    obtain ⟨h0, -⟩ := key sO ξ hs hξ hξe p hp (hsO.trans hpu.symm)
    refine ⟨hlt, ?_⟩
    rw [← hsO, ← coe_evO_eq_ev G hs]
    exact h0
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
    obtain ⟨-, h2⟩ := key sO ξ hs hξ hξe p hpS hsO
    obtain ⟨-, h2'⟩ := key sO ξ hs hξ hξe p' hpS' (hsO.trans hpp')
    have h1 : p.1 = p'.1 := by
      have h := (div_left_inj' hx00).mp hpp'
      exact sub_left_inj.mp h
    exact Prod.ext h1 (h2.trans h2'.symm)
  have hcard : T.card = S.card := by
    rw [hTdef]
    exact Finset.card_image_of_injOn hinj
  -- the coefficients on `D = 0`
  have eD : hessDet a b d X Y = (a + X) * (d + Y) - b ^ 2 := rfl
  refine ⟨fun hq1 => ?_, fun hdq hq => ?_⟩
  · -- `q(h)` is a unit: the quadratic coefficient is a unit
    have g2 : ((coeff 2 G : O7) : C7) =
        0 - Y * (((coeff 2 (Bs e1 hκ * Bs e2 i_one) : O7) : C7) - 0) -
          ((coeff 2 (Bs e3 hκ * Bs e4 i_one) : O7) : C7) := by
      rw [hG, coe_coeff_G_pos e1 e2 e3 e4 hκ YO (by norm_num : (2 : ℕ) ≠ 0), hYO]
    have j2 := J2 (X := X) sA1 sA2 sB1 sB2 sC1 sC2 sD1 sD2
    have key2 : 2 * b ^ 2 * (a + X) * ((coeff 2 G : O7) : C7) =
        -qcub a b d (a + X) -
          2 * b ^ 2 * hessDet a b d X Y * ((coeff 2 (Bs e1 hκ * Bs e2 i_one) : O7) : C7) := by
      rw [g2, eD, p2, q2]
      linear_combination j2
    have hsm : ‖2 * b ^ 2 * hessDet a b d X Y *
        ((coeff 2 (Bs e1 hκ * Bs e2 i_one) : O7) : C7)‖ < ‖-qcub a b d (a + X)‖ := by
      rw [norm_neg, hq1, norm_mul, norm_mul, norm_mul, norm_pow, u2, nb, one_pow, one_mul,
        one_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (iP 2)) hD
    have hsm' : ‖-(2 * b ^ 2 * hessDet a b d X Y *
        ((coeff 2 (Bs e1 hκ * Bs e2 i_one) : O7) : C7))‖ < ‖-qcub a b d (a + X)‖ := by
      rw [norm_neg]
      exact hsm
    have hn : ‖2 * b ^ 2 * (a + X) * ((coeff 2 G : O7) : C7)‖ = 1 := by
      rw [key2, sub_eq_add_neg, ultra_norm_add_of_lt hsm', norm_neg, hq1]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, u2, nb, nh, one_pow, one_mul, one_mul,
      one_mul] at hn
    rw [← hcard]
    exact NahmDR.TCount.card_le_two (fun n => ((coeff n G : O7) : C7)) ha1 g0 hn T hT
  · -- `q(h)` is small and `q'(h)` is a unit: the cubic coefficient is a unit
    have g3 : ((coeff 3 G : O7) : C7) =
        0 - Y * (((coeff 3 (Bs e1 hκ * Bs e2 i_one) : O7) : C7) - 0) -
          ((coeff 3 (Bs e3 hκ * Bs e4 i_one) : O7) : C7) := by
      rw [hG, coe_coeff_G_pos e1 e2 e3 e4 hκ YO (by norm_num : (3 : ℕ) ≠ 0), hYO]
    have j3 := J3 (X := X) sA1 sA2 sA3 sB1 sB2 sB3 sC1 sC2 sC3 sD1 sD2 sD3
    have key3 : 6 * b ^ 3 * (a + X) * ((coeff 3 G : O7) : C7) =
        -(b * X * (1 + X) * dqcub a b d (a + X)) +
          ((-b ^ 2 + 3 * b + (d + 1) * (a + X)) * qcub a b d (a + X) -
            6 * b ^ 3 * hessDet a b d X Y *
              ((coeff 3 (Bs e1 hκ * Bs e2 i_one) : O7) : C7)) := by
      rw [g3, eD, p3, q3]
      linear_combination j3
    have hmain : ‖-(b * X * (1 + X) * dqcub a b d (a + X))‖ = 1 := by
      rw [norm_neg, norm_mul, norm_mul, norm_mul, nb, nX, n1X, hdq, one_mul, one_mul, one_mul]
    have ik : ‖-b ^ 2 + 3 * b + (d + 1) * (a + X)‖ ≤ 1 :=
      i_add (i_add (i_neg (i_pow nb.le 2)) (i_mul n3 nb.le)) (i_mul (i_add nd i_one) ih)
    have hs1 : ‖(-b ^ 2 + 3 * b + (d + 1) * (a + X)) * qcub a b d (a + X)‖ < 1 := by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ik) hq
    have hs2 : ‖6 * b ^ 3 * hessDet a b d X Y *
        ((coeff 3 (Bs e1 hκ * Bs e2 i_one) : O7) : C7)‖ < 1 := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, u6, nb, one_pow, one_mul, one_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (iP 3)) hD
    have hsm : ‖(-b ^ 2 + 3 * b + (d + 1) * (a + X)) * qcub a b d (a + X) -
        6 * b ^ 3 * hessDet a b d X Y * ((coeff 3 (Bs e1 hκ * Bs e2 i_one) : O7) : C7)‖ <
        ‖-(b * X * (1 + X) * dqcub a b d (a + X))‖ := by
      have hs2' : ‖-(6 * b ^ 3 * hessDet a b d X Y *
          ((coeff 3 (Bs e1 hκ * Bs e2 i_one) : O7) : C7))‖ < 1 := by
        rw [norm_neg]
        exact hs2
      rw [hmain, sub_eq_add_neg]
      exact nlt_add hs1 hs2'
    have hn : ‖6 * b ^ 3 * (a + X) * ((coeff 3 G : O7) : C7)‖ = 1 := by
      rw [key3, ultra_norm_add_of_lt hsm, hmain]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, u6, nb, nh, one_pow, one_mul, one_mul,
      one_mul] at hn
    rw [← hcard]
    exact card_le_three (fun n => ((coeff n G : O7) : C7)) ha1 g0 hn T hT

end NahmDR.Soft22
