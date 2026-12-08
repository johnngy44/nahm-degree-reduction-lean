import NahmDR.R2Tay

/-!
# Row R2: Theorem 23.4, the local norm–depth comparison

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Theorem 23.4, in a
pointwise form, in the coordinate `u = x/ξ - 1`.

Let `(a, b; b, d)` be a matrix of the normalized residue class (`MatData`, with
`ε = max ‖αᵢ‖ ≤ 1/7`), let `u₀, …, u₃` be four distinct nonzero critical points (`x = ξ(1 + u)`) and
`u_f` a nonzero fold point (`x = ξ_f(1 + u_f)`, `ξ_f` the opposite cyclotomic point), all solving
the Nahm equations, and suppose the five values of `x` have product `-1`. Then some critical
determinant is at least as large as the fold determinant: `µ ≤ δ_f` (`norm_depth`).

The proof needs no case distinction on `γ = v(ε)`:

* **the fold** (`fold_facts`): `‖u_f‖ = ‖r'₀‖ = ‖D_f‖` and `u_f = σ' + O(ε²)` with
  `σ' = αₐ + 2α_b + α_d`;
* **the trace**: `T = ∑ Dᵢ = -16 b r₀ + O(ε²)`;
* **the norm**: `∏ (1 + uᵢ)(1 + u_f) = 1` gives `‖6σ'‖ ≤ max(ε², 7ε‖ℓ₀‖)` with
  `ℓ₀ = αₐ - 2α_b + α_d`, through the linear forms of the critical quartic;
* together (`combine`): `‖σ'‖, ‖ℓ₀‖, ‖D_f‖ ≤ ε²`, so `‖αₐ‖ = ε`, `‖c₁‖ = ε`, `‖c₀‖ ≤ ε²`;
* **the Newton polygon** (`root_cube`): a critical root with `‖u‖³ = ε` and `‖D‖ = ε^{4/3} > ε²`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 Filter Topology

noncomputable section

namespace NahmDR.R2

/-! ## Series on the open disc -/

theorem null_bdd {g : ℕ → C7} (hg : ∀ n, ‖g n‖ ≤ 1) {z : C7} (hz : ‖z‖ < 1) :
    StrassmannC.Null fun n => g n * z ^ n := by
  show Tendsto (fun n => ‖g n * z ^ n‖) atTop (𝓝 0)
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz)
  rw [norm_mul, norm_pow]
  calc ‖g n‖ * ‖z‖ ^ n ≤ 1 * ‖z‖ ^ n := mul_le_mul_of_nonneg_right (hg n) (by positivity)
    _ = ‖z‖ ^ n := one_mul _

/-- `g(z) = g₀ + z · (g shifted)(z)`. -/
theorem ev_succ {g : ℕ → C7} (hg : ∀ n, ‖g n‖ ≤ 1) {z : C7} (hz : ‖z‖ < 1) :
    StrassmannC.ev g z = g 0 + z * StrassmannC.ev (fun n => g (n + 1)) z := by
  have hs : Summable fun n => g n * z ^ n := (null_bdd hg hz).summable
  rw [StrassmannC.ev, StrassmannC.ev, hs.tsum_eq_zero_add, pow_zero, mul_one, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n => ?_
  rw [pow_succ]
  ring

theorem norm_ev_le_one {g : ℕ → C7} (hg : ∀ n, ‖g n‖ ≤ 1) {z : C7} (hz : ‖z‖ < 1) :
    ‖StrassmannC.ev g z‖ ≤ 1 := by
  rw [StrassmannC.ev]
  refine StrassmannC.norm_tsum_le zero_le_one fun n => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (hg n) (by positivity) (pow_le_one₀ (norm_nonneg _) hz.le)

/-- `‖g(z) - g₀‖ ≤ ‖z‖`. -/
theorem norm_ev_sub_le {g : ℕ → C7} (hg : ∀ n, ‖g n‖ ≤ 1) {z : C7} (hz : ‖z‖ < 1) :
    ‖StrassmannC.ev g z - g 0‖ ≤ ‖z‖ := by
  rw [ev_succ hg hz, add_sub_cancel_left, norm_mul]
  calc ‖z‖ * ‖StrassmannC.ev (fun n => g (n + 1)) z‖ ≤ ‖z‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_ev_le_one (fun n => hg (n + 1)) hz) (norm_nonneg _)
    _ = ‖z‖ := mul_one _

/-- Power sums against bounded coefficients are summable. -/
theorem summable_psum {u : Fin 4 → C7} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hu : ∀ i, ‖u i‖ ≤ ρ) {g : ℕ → C7} (hg : ∀ n, ‖g n‖ ≤ 1) :
    Summable fun n => g n * psum u n := by
  have hn : StrassmannC.Null fun n => g n * psum u n := by
    show Tendsto (fun n => ‖g n * psum u n‖) atTop (𝓝 0)
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)
    rw [norm_mul]
    have hp : ‖psum u n‖ ≤ ρ ^ n := by
      rw [psum]
      refine norm_sum_le_C7 _ _ (by positivity) fun i _ => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hu i) n
    calc ‖g n‖ * ‖psum u n‖ ≤ 1 * ρ ^ n := mul_le_mul (hg n) hp (norm_nonneg _) zero_le_one
      _ = ρ ^ n := one_mul _
  exact hn.summable

/-- A unit of `ℂ₇` with an integral inverse. -/
theorem norm_eq_one_of_mul {x y : C7} (h : x * y = 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x‖ = 1 := by
  have h1 : ‖x‖ * ‖y‖ = 1 := by rw [← norm_mul, h, norm_one]
  nlinarith [norm_nonneg x, norm_nonneg y]

/-! ## The coefficients of `b(1 + X)Φ'` -/

theorem coeff_Psi_zero (ω b e1 e2 e3 e4 : ℤ_[7]) :
    coeff 0 (C b * ((1 + X) * d⁄dX ℤ_[7] (Phi ω e1 e2 e3 e4))) =
      b * coeff 0 (Rser ω e1 e2 e3 e4) := by
  rw [coeff_C_mul, add_mul, one_mul, map_add, coeff_zero_X_mul, add_zero, coeff_derivative,
    ← coeff_Rser]
  simp

theorem coeff_Psi_succ (ω b e1 e2 e3 e4 : ℤ_[7]) (n : ℕ) :
    coeff (n + 1) (C b * ((1 + X) * d⁄dX ℤ_[7] (Phi ω e1 e2 e3 e4))) =
      b * (coeff (n + 1) (Rser ω e1 e2 e3 e4) * ((n : ℤ_[7]) + 2) +
        coeff n (Rser ω e1 e2 e3 e4) * ((n : ℤ_[7]) + 1)) := by
  rw [coeff_C_mul, add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_derivative, coeff_derivative,
    ← coeff_Rser, ← coeff_Rser]
  push_cast
  ring

/-! ## The points -/

/-- At a point of the chart, `R(u) = 0` and `D = b (1 + u) Φ'(u)`. -/
theorem crit_point {ω e1 e2 e3 e4 a b d : ℤ_[7]} (hω : ω ^ 2 + ω + 1 = 0)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (hβ : ‖(β : C7)‖ = 1)
    (q1 : (β : ℤ_[7]) * e1 = (m : ℤ_[7])) (q2 : (β : ℤ_[7]) * e2 = -(α : ℤ_[7]))
    (q3 : (m : ℤ_[7]) * e3 = (δ : ℤ_[7]) * e1)
    (q4 : (m : ℤ_[7]) * e4 = (β : ℤ_[7]) + (δ : ℤ_[7]) * e2)
    (r1 : b * e1 = 1) (r2 : b * e2 = -a) (r3 : b * e3 = d) (r4 : b * e4 = b ^ 2 - a * d)
    {u : O7} (hu : ‖(u : C7)‖ < 1) (hu0 : (u : C7) ≠ 0) {x y v : C7} (hv : ‖v‖ < 1)
    (hx : x = xiC ω * (1 + (u : C7))) (hy : y = xiC ω * (1 + v))
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ) :
    evU hu (Rser ω e1 e2 e3 e4) = 0 ∧
      hessDet (ιC a) (ιC b) (ιC d) (x / (1 - x)) (y / (1 - y)) =
        ιC b * (1 + (u : C7)) * ((evU hu (d⁄dX ℤ_[7] (Phi ω e1 e2 e3 e4)) : O7) : C7) := by
  obtain ⟨hZ, hS, hP⟩ := point_eqs hω hm hβ q1 q2 q3 q4 hu hv hx hy E1 E2
  refine ⟨?_, point_det hω r1 r2 r3 r4 hu hv hx hy hZ hS⟩
  rw [Phi_eq_X_mul, map_mul, evU_X] at hP
  have h := congrArg (fun t : O7 => (t : C7)) hP
  simp only [MulMemClass.coe_mul, ZeroMemClass.coe_zero] at h
  exact Subtype.ext ((mul_eq_zero.mp h).resolve_left hu0)

/-! ## The inverse series and the linear forms -/

/-- The deviations of the inverse series `κ` from `κ*`. -/
theorem kappa_dev {R4 R5 R6 R7 K0 K1 K2 K3 r4 r5 r6 r7 k0 k1 k2 k3 : C7} {ε η : ℝ}
    (hε : 0 ≤ ε) (hη : ε ≤ η) (hη7 : η ≤ 7 * ε)
    (hK0 : R4 * K0 = 1) (hK1 : R4 * K1 + R5 * K0 = 0) (hK2 : R4 * K2 + R5 * K1 + R6 * K0 = 0)
    (hK3 : R4 * K3 + R5 * K2 + R6 * K1 + R7 * K0 = 0)
    (hk0 : r4 * k0 = 1) (hk1 : r4 * k1 + r5 * k0 = 0) (hk2 : r4 * k2 + r5 * k1 + r6 * k0 = 0)
    (hk3 : r4 * k3 + r5 * k2 + r6 * k1 + r7 * k0 = 0)
    (nK0 : ‖K0‖ ≤ 1) (nK1 : ‖K1‖ ≤ 1) (nK2 : ‖K2‖ ≤ 1)
    (nk0 : ‖k0‖ ≤ 1) (nk1 : ‖k1‖ ≤ 1) (nk2 : ‖k2‖ ≤ 1) (nk3 : ‖k3‖ ≤ 1)
    (nr5 : ‖r5‖ ≤ 1) (nr6 : ‖r6‖ ≤ 1) (nr7 : ‖r7‖ ≤ 1) (hR4 : ‖R4‖ = 1)
    (t4 : ‖R4 - r4‖ ≤ ε) (t5 : ‖R5 - r5‖ ≤ ε) (t6 : ‖R6 - r6‖ ≤ η) (t7 : ‖R7 - r7‖ ≤ 7 * ε) :
    ‖K0 - k0‖ ≤ ε ∧ ‖K1 - k1‖ ≤ ε ∧ ‖K2 - k2‖ ≤ η ∧ ‖K3 - k3‖ ≤ 7 * ε := by
  have pm : ∀ {x y : C7} {B : ℝ}, ‖x‖ ≤ B → ‖y‖ ≤ 1 → ‖x * y‖ ≤ B := by
    intro x y B hx hy
    rw [norm_mul]
    calc ‖x‖ * ‖y‖ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
      _ = ‖x‖ := mul_one _
      _ ≤ B := hx
  have pm' : ∀ {x y : C7} {B : ℝ}, ‖x‖ ≤ 1 → ‖y‖ ≤ B → ‖x * y‖ ≤ B := by
    intro x y B hx hy
    rw [mul_comm]
    exact pm hy hx
  have cancel : ∀ {z : C7} {B : ℝ}, ‖R4 * z‖ ≤ B → ‖z‖ ≤ B := by
    intro z B h
    rwa [norm_mul, hR4, one_mul] at h
  have hε7 : ε ≤ 7 * ε := le_mul_of_one_le_left hε (by norm_num)
  have d0 : ‖K0 - k0‖ ≤ ε := by
    have e : R4 * (K0 - k0) = (r4 - R4) * k0 := by linear_combination hK0 - hk0
    refine cancel ?_
    rw [e]
    refine pm ?_ nk0
    rw [norm_sub_rev]
    exact t4
  have d1 : ‖K1 - k1‖ ≤ ε := by
    have e : R4 * (K1 - k1) = -((R5 - r5) * K0) - r5 * (K0 - k0) - (R4 - r4) * k1 := by
      linear_combination hK1 - hk1
    refine cancel ?_
    rw [e]
    refine nle_sub2 (nle_sub2 ?_ (pm' nr5 d0)) (pm t4 nk1)
    rw [norm_neg]
    exact pm t5 nK0
  have d2 : ‖K2 - k2‖ ≤ η := by
    have e : R4 * (K2 - k2) = -((R5 - r5) * K1) - r5 * (K1 - k1) - (R6 - r6) * K0 -
        r6 * (K0 - k0) - (R4 - r4) * k2 := by
      linear_combination hK2 - hk2
    refine cancel ?_
    rw [e]
    refine nle_sub2 (nle_sub2 (nle_sub2 (nle_sub2 ?_ ?_) ?_) ?_) ?_
    · rw [norm_neg]
      exact (pm t5 nK1).trans hη
    · exact (pm' nr5 d1).trans hη
    · exact pm t6 nK0
    · exact (pm' nr6 d0).trans hη
    · exact (pm t4 nk2).trans hη
  have d3 : ‖K3 - k3‖ ≤ 7 * ε := by
    have e : R4 * (K3 - k3) = -((R5 - r5) * K2) - r5 * (K2 - k2) - (R6 - r6) * K1 -
        r6 * (K1 - k1) - (R7 - r7) * K0 - r7 * (K0 - k0) - (R4 - r4) * k3 := by
      linear_combination hK3 - hk3
    refine cancel ?_
    rw [e]
    refine nle_sub2 (nle_sub2 (nle_sub2 (nle_sub2 (nle_sub2 (nle_sub2 ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · rw [norm_neg]
      exact (pm t5 nK2).trans hε7
    · exact (pm' nr5 d2).trans hη7
    · exact (pm t6 nK1).trans hη7
    · exact (pm' nr6 d1).trans hε7
    · exact pm t7 nK0
    · exact (pm' nr7 d0).trans hε7
    · exact (pm t4 nk3).trans hε7
  exact ⟨d0, d1, d2, d3⟩

/-- The errors of the linear forms `Lₖ = ∑ⱼ rⱼ κ_{k-j}`. -/
theorem L_dev {R0 R1 R2 R3 K0 K1 K2 K3 l0 l1 l2 l3 k0 k1 k2 k3 : C7} {ε lm0 E : ℝ}
    (hε : 0 ≤ ε) (hlmε : lm0 ≤ ε) (hE : E = max (ε ^ 2) (7 * ε * lm0))
    (t0 : ‖R0 - l0‖ ≤ ε ^ 2) (t1 : ‖R1 - l1‖ ≤ ε ^ 2) (t2 : ‖R2 - l2‖ ≤ ε ^ 2)
    (t3 : ‖R3 - l3‖ ≤ ε ^ 2) (n0 : ‖l0‖ = lm0) (n1 : ‖l1‖ ≤ ε) (n2 : ‖l2‖ ≤ ε) (n3 : ‖l3‖ ≤ ε)
    (nK0 : ‖K0‖ ≤ 1) (nK1 : ‖K1‖ ≤ 1) (nK2 : ‖K2‖ ≤ 1) (nK3 : ‖K3‖ ≤ 1)
    (d0 : ‖K0 - k0‖ ≤ ε) (d1 : ‖K1 - k1‖ ≤ ε) (d2 : ‖K2 - k2‖ ≤ max ε (7 * lm0))
    (d3 : ‖K3 - k3‖ ≤ 7 * ε) :
    ‖R0 * K0 - k0 * l0‖ ≤ E ∧ ‖R0 * K1 + R1 * K0 - (k1 * l0 + k0 * l1)‖ ≤ E ∧
      ‖R0 * K2 + R1 * K1 + R2 * K0 - (k2 * l0 + k1 * l1 + k0 * l2)‖ ≤ E ∧
      ‖R0 * K3 + R1 * K2 + R2 * K1 + R3 * K0 - (k3 * l0 + k2 * l1 + k1 * l2 + k0 * l3)‖ ≤ E := by
  have hlm0 : 0 ≤ lm0 := by rw [← n0]; exact norm_nonneg _
  have b2 : ε ^ 2 ≤ E := by rw [hE]; exact le_max_left _ _
  have b7 : 7 * ε * lm0 ≤ E := by rw [hE]; exact le_max_right _ _
  -- `(Rⱼ - ℓⱼ) Kₘ`
  have tK : ∀ {x y : C7}, ‖x‖ ≤ ε ^ 2 → ‖y‖ ≤ 1 → ‖x * y‖ ≤ E := by
    intro x y hx hy
    rw [norm_mul]
    calc ‖x‖ * ‖y‖ ≤ ε ^ 2 * 1 := mul_le_mul hx hy (norm_nonneg _) (sq_nonneg ε)
      _ = ε ^ 2 := mul_one _
      _ ≤ E := b2
  -- a linear form against a deviation
  have lK : ∀ {x y : C7} {p q : ℝ}, ‖x‖ ≤ p → ‖y‖ ≤ q → p * q ≤ E → ‖x * y‖ ≤ E := by
    intro x y p q hx hy hpq
    rw [norm_mul]
    exact (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)).trans hpq
  have n0' : ‖l0‖ ≤ lm0 := n0.le
  have e1e : ε * ε ≤ E := (sq ε).symm.le.trans b2
  have e00 : lm0 * ε ≤ E := (mul_le_mul_of_nonneg_right hlmε hε).trans e1e
  have q1 : lm0 * (7 * lm0) ≤ 7 * ε * lm0 :=
    calc lm0 * (7 * lm0) = 7 * lm0 * lm0 := by ring
      _ ≤ 7 * ε * lm0 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlmε (by norm_num)) hlm0
  have q2 : ε * (7 * lm0) ≤ 7 * ε * lm0 := le_of_eq (by ring)
  have q3 : lm0 * (7 * ε) ≤ 7 * ε * lm0 := le_of_eq (by ring)
  have e02 : lm0 * max ε (7 * lm0) ≤ E := by
    rw [mul_max_of_nonneg _ _ hlm0]
    exact max_le e00 (q1.trans b7)
  have e12 : ε * max ε (7 * lm0) ≤ E := by
    rw [mul_max_of_nonneg _ _ hε]
    exact max_le e1e (q2.trans b7)
  have e03 : lm0 * (7 * ε) ≤ E := q3.trans b7
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : R0 * K0 - k0 * l0 = (R0 - l0) * K0 + l0 * (K0 - k0) := by ring
    rw [e]
    exact nle_add2 (tK t0 nK0) (lK n0' d0 e00)
  · have e : R0 * K1 + R1 * K0 - (k1 * l0 + k0 * l1) =
        ((R0 - l0) * K1 + l0 * (K1 - k1)) + ((R1 - l1) * K0 + l1 * (K0 - k0)) := by ring
    rw [e]
    exact nle_add2 (nle_add2 (tK t0 nK1) (lK n0' d1 e00)) (nle_add2 (tK t1 nK0) (lK n1 d0 e1e))
  · have e : R0 * K2 + R1 * K1 + R2 * K0 - (k2 * l0 + k1 * l1 + k0 * l2) =
        ((R0 - l0) * K2 + l0 * (K2 - k2)) + ((R1 - l1) * K1 + l1 * (K1 - k1)) +
          ((R2 - l2) * K0 + l2 * (K0 - k0)) := by ring
    rw [e]
    exact nle_add2 (nle_add2 (nle_add2 (tK t0 nK2) (lK n0' d2 e02))
      (nle_add2 (tK t1 nK1) (lK n1 d1 e1e))) (nle_add2 (tK t2 nK0) (lK n2 d0 e1e))
  · have e : R0 * K3 + R1 * K2 + R2 * K1 + R3 * K0 - (k3 * l0 + k2 * l1 + k1 * l2 + k0 * l3) =
        ((R0 - l0) * K3 + l0 * (K3 - k3)) + ((R1 - l1) * K2 + l1 * (K2 - k2)) +
          ((R2 - l2) * K1 + l2 * (K1 - k1)) + (R3 - l3) * K0 + l3 * (K0 - k0) := by ring
    rw [e]
    exact nle_add2 (nle_add2 (nle_add2 (nle_add2 (nle_add2 (tK t0 nK3) (lK n0' d3 e03))
      (nle_add2 (tK t1 nK2) (lK n1 d2 e12))) (nle_add2 (tK t2 nK1) (lK n2 d1 e1e)))
      (tK t3 nK0)) (lK n3 d0 e1e)

/-- **The real-number step.** -/
theorem combine {ε A lm0 F T : ℝ} (hε0 : 0 ≤ ε) (hε7 : ε ≤ 7⁻¹) (hlm0 : 0 ≤ lm0)
    (hA : A ≤ max (ε ^ 2) (7 * ε * lm0)) (hlm : lm0 ≤ max (ε ^ 2) T) (hT : T < F)
    (hF : F ≤ max A (ε ^ 2)) : A ≤ ε ^ 2 ∧ F ≤ ε ^ 2 ∧ lm0 ≤ ε ^ 2 := by
  have h7 : 7 * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hε7 (by norm_num : (0 : ℝ) ≤ 7)
    rwa [mul_inv_cancel₀ (by norm_num : (7 : ℝ) ≠ 0)] at this
  have hA2 : A ≤ ε ^ 2 := by
    by_contra hlt
    push_neg at hlt
    have hA' : A ≤ 7 * ε * lm0 := by
      rcases le_max_iff.mp hA with h | h
      · linarith
      · exact h
    have hAlm : A ≤ lm0 := hA'.trans (by nlinarith)
    have hFA : F ≤ A := by
      rcases le_max_iff.mp hF with h | h
      · exact h
      · linarith
    rcases le_max_iff.mp hlm with h | h
    · linarith
    · linarith
  have hF2 : F ≤ ε ^ 2 := by
    rcases le_max_iff.mp hF with h | h
    · linarith
    · exact h
  refine ⟨hA2, hF2, ?_⟩
  rcases le_max_iff.mp hlm with h | h
  · exact h
  · linarith

/-! ## Theorem 23.4 -/

/-- Four approximations with an exact relation among the approximants. -/
theorem four_dev {c0 c1 c2 c3 x0 x1 x2 x3 s : C7} {E : ℝ} (h : x0 - x1 + (x2 - x3) = s)
    (h0 : ‖c0 - x0‖ ≤ E) (h1 : ‖c1 - x1‖ ≤ E) (h2 : ‖c2 - x2‖ ≤ E) (h3 : ‖c3 - x3‖ ≤ E) :
    ‖(c0 - c1 + c2 - c3) - s‖ ≤ E := by
  have e : (c0 - c1 + c2 - c3) - s = (c0 - x0) - (c1 - x1) + (c2 - x2) - (c3 - x3) := by
    rw [← h]
    ring
  rw [e]
  exact nle_sub2 (nle_add2 (nle_sub2 h0 h1) h2) h3

theorem norm_six_C7 : ‖(6 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 6) (by decide)

theorem norm_sixteen_C7 : ‖(16 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 16) (by decide)

theorem norm_ninety_C7 : ‖(90 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 90) (by decide)

/-! Small real inequalities, kept out of the main proof's large context. -/

theorem real_sq_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : ε ^ 2 ≤ ε :=
  calc ε ^ 2 = ε * ε := sq ε
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 h0
    _ = ε := mul_one ε

theorem real_sq_lt {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : ε ^ 2 < ε :=
  calc ε ^ 2 = ε * ε := sq ε
    _ < ε * 1 := mul_lt_mul_of_pos_left h1 h0
    _ = ε := mul_one ε

theorem real_six_lt_four {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : (ε ^ 2) ^ 3 < ε ^ 4 := by
  have h2 : ε ^ 2 < 1 := (real_sq_lt h0 h1).trans h1
  have e : (ε ^ 2) ^ 3 = ε ^ 4 * ε ^ 2 := by ring
  rw [e]
  calc ε ^ 4 * ε ^ 2 < ε ^ 4 * 1 := mul_lt_mul_of_pos_left h2 (pow_pos h0 4)
    _ = ε ^ 4 := mul_one _

theorem real_E2 {ε l : ℝ} (h0 : 0 ≤ ε) (h7 : 7 * ε ≤ 1) (hl : l ≤ ε ^ 2) :
    7 * ε * l ≤ ε ^ 2 :=
  calc 7 * ε * l ≤ 7 * ε * ε ^ 2 := mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num) h0)
    _ ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right h7 (sq_nonneg ε)
    _ = ε ^ 2 := one_mul _

/-- The critical points as a vector of `ℂ₇`. -/
abbrev uCof (u : Fin 4 → O7) : Fin 4 → C7 := fun i => (u i : C7)

set_option maxHeartbeats 4000000 in
/-- **Theorem 23.4 (local norm–depth comparison).** For a matrix of the normalized residue
class, four distinct nonzero critical points and a nonzero fold point, all solving the Nahm
equations, whose five values of `x` have product `-1`, the fold determinant is at most one of the
critical determinants. -/
theorem norm_depth {ω a b d e1 e2 e3 e4 : ℤ_[7]} {aa ab ad : C7}
    (M0 : MatData ω a b d e1 e2 e3 e4 aa ab ad (max (max ‖aa‖ ‖ab‖) ‖ad‖))
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (hβ : ‖(β : C7)‖ = 1)
    (q1 : (β : ℤ_[7]) * e1 = (m : ℤ_[7])) (q2 : (β : ℤ_[7]) * e2 = -(α : ℤ_[7]))
    (q3 : (m : ℤ_[7]) * e3 = (δ : ℤ_[7]) * e1)
    (q4 : (m : ℤ_[7]) * e4 = (β : ℤ_[7]) + (δ : ℤ_[7]) * e2)
    {u : Fin 4 → O7} (hu : ∀ i, ‖(u i : C7)‖ < 1) (hinj : Function.Injective u)
    (hu0 : ∀ i, (u i : C7) ≠ 0) {v x y : Fin 4 → C7} (hv : ∀ i, ‖v i‖ < 1)
    (hx : ∀ i, x i = xiC ω * (1 + (u i : C7))) (hy : ∀ i, y i = xiC ω * (1 + v i))
    (E1 : ∀ i, (1 - x i) ^ m = x i ^ α * y i ^ β) (E2 : ∀ i, (1 - y i) ^ m = x i ^ β * y i ^ δ)
    {uf : O7} (huf : ‖(uf : C7)‖ < 1) (huf0 : (uf : C7) ≠ 0) {vf xf yf : C7} (hvf : ‖vf‖ < 1)
    (hxf : xf = xiC (-1 - ω) * (1 + (uf : C7))) (hyf : yf = xiC (-1 - ω) * (1 + vf))
    (E1f : (1 - xf) ^ m = xf ^ α * yf ^ β) (E2f : (1 - yf) ^ m = xf ^ β * yf ^ δ)
    (hN : (∏ i, x i) * xf = -1) :
    ∃ i, ‖hessDet (ιC a) (ιC b) (ιC d) (xf / (1 - xf)) (yf / (1 - yf))‖ ≤
      ‖hessDet (ιC a) (ιC b) (ιC d) (x i / (1 - x i)) (y i / (1 - y i))‖ := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = max (max ‖aa‖ ‖ab‖) ‖ad‖ := ⟨_, rfl⟩
  have M : MatData ω a b d e1 e2 e3 e4 aa ab ad ε := by rw [hεdef]; exact M0
  obtain ⟨Df, hDfdef⟩ : ∃ Df : C7,
      Df = hessDet (ιC a) (ιC b) (ιC d) (xf / (1 - xf)) (yf / (1 - yf)) := ⟨_, rfl⟩
  rw [← hDfdef] at hcon
  -- constants
  have hω := M.hω
  have hw : ιC ω ^ 2 + ιC ω + 1 = 0 := w_rel hω
  have hω2 : (-1 - ω) ^ 2 + (-1 - ω) + 1 = 0 := by linear_combination hω
  have hε0 : 0 ≤ ε := M.hε0
  have hε7 : ε ≤ 7⁻¹ := M.hε7
  have hε1 : ε ≤ 1 := M.hε1
  have hεlt : ε < 1 := lt_of_le_of_lt hε7 (by norm_num)
  have h7 : 7 * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hε7 (by norm_num : (0 : ℝ) ≤ 7)
    rwa [mul_inv_cancel₀ (by norm_num : (7 : ℝ) ≠ 0)] at this
  have haa : ‖aa‖ ≤ ε := M.haa
  have hab : ‖ab‖ ≤ ε := M.hab
  have had : ‖ad‖ ≤ ε := M.had
  have hεε : ε ^ 2 ≤ ε := real_sq_le hε0 hε1
  have JC := M.ctx
  have nZ : ∀ t : ℤ_[7], ‖ιC t‖ ≤ 1 := fun t => by
    rw [norm_ιC]
    exact PadicInt.norm_le_one t
  have hB1 : ιC b * ιC e1 = 1 := by rw [← map_mul, M.r1, map_one]
  have nb : ‖ιC b‖ = 1 := norm_eq_one_of_mul hB1 (nZ b) (nZ e1)
  have n2 : ∀ {z : C7}, ‖z‖ ≤ ε → ‖2 * z‖ ≤ ε := by
    intro z hz
    rw [norm_mul, norm_two_C7, one_mul]
    exact hz
  have nl0 : ‖aa - 2 * ab + ad‖ ≤ ε := nle_add2 (nle_sub2 haa (n2 hab)) had
  have ns0 : ‖aa + 2 * ab + ad‖ ≤ ε := nle_add2 (nle_add2 haa (n2 hab)) had
  have small : ∀ {r l : C7}, ‖r - l‖ ≤ ε ^ 2 → ‖l‖ ≤ ε → ‖r‖ ≤ ε := by
    intro r l h hl
    have e : r = (r - l) + l := by ring
    rw [e]
    exact nle_add2 (h.trans hεε) hl
  have pm1 : ∀ {z t : C7} {B : ℝ}, ‖z‖ ≤ 1 → ‖t‖ ≤ B → ‖z * t‖ ≤ B := by
    intro z t B hz ht
    rw [norm_mul]
    calc ‖z‖ * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      _ = ‖t‖ := one_mul _
      _ ≤ B := ht
  -- the points
  have hP : ∀ i, evU (hu i) (Rser ω e1 e2 e3 e4) = 0 ∧
      hessDet (ιC a) (ιC b) (ιC d) (x i / (1 - x i)) (y i / (1 - y i)) =
        ιC b * (1 + (u i : C7)) * ((evU (hu i) (d⁄dX ℤ_[7] (Phi ω e1 e2 e3 e4)) : O7) : C7) :=
    fun i => crit_point hω hm hβ q1 q2 q3 q4 M.r1 M.r2 M.r3 M.r4 (hu i) (hu0 i) (hv i) (hx i)
      (hy i) (E1 i) (E2 i)
  obtain ⟨hRf, hDf⟩ := crit_point hω2 hm hβ q1 q2 q3 q4 M.r1 M.r2 M.r3 M.r4 huf huf0 hvf hxf
    hyf E1f E2f
  rw [← hDfdef] at hDf
  -- the Taylor data
  have T0 := M.tay_zero
  have T1 := M.tay_lin (n := 1) (by norm_num) crit_low.2.1
  have T2 := M.tay_lin (n := 2) (by norm_num) crit_low.2.2.1
  have T3 := M.tay_lin (n := 3) (by norm_num) crit_low.2.2.2.1
  have T4 := M.tay_const (n := 4) (by norm_num)
  have T5 := M.tay_const (n := 5) (by norm_num)
  have T6 := M.tay_six
  have T7 := M.tay_seven
  have F0 := M.fold_zero
  have F1 := M.fold_one
  /- ### The fold -/
  have nRf : ∀ n, ‖rC (-1 - ω) e1 e2 e3 e4 n‖ ≤ 1 := fun n => norm_rC_le _ _ _ _ _ n
  have evf : StrassmannC.ev (rC (-1 - ω) e1 e2 e3 e4) (uf : C7) = 0 := by
    have h := congrArg (fun t : O7 => (t : C7)) hRf
    simp only [coe_evU, ZeroMemClass.coe_zero] at h
    exact h
  obtain ⟨Q, hQ⟩ : ∃ Q : C7,
      Q = StrassmannC.ev (fun n => rC (-1 - ω) e1 e2 e3 e4 (n + 1)) (uf : C7) := ⟨_, rfl⟩
  have eQ : rC (-1 - ω) e1 e2 e3 e4 0 + (uf : C7) * Q = 0 := by
    rw [hQ, ← ev_succ nRf huf]
    exact evf
  have hQ1 : ‖Q - rC (-1 - ω) e1 e2 e3 e4 1‖ ≤ ‖(uf : C7)‖ := by
    rw [hQ]
    exact norm_ev_sub_le (fun n => nRf (n + 1)) huf
  have nQ1 : ‖Q - 1‖ < 1 := by
    have e : Q - 1 = (Q - rC (-1 - ω) e1 e2 e3 e4 1) + (rC (-1 - ω) e1 e2 e3 e4 1 - 1) := by ring
    rw [e]
    exact nlt_add2 (hQ1.trans_lt huf) (F1.trans_lt hεlt)
  have nQ : ‖Q‖ = 1 := by
    have e : Q = 1 + (Q - 1) := by ring
    rw [e, norm_add_dom (by rw [norm_one]; exact nQ1), norm_one]
  have nuf : ‖(uf : C7)‖ = ‖rC (-1 - ω) e1 e2 e3 e4 0‖ := by
    have e : (uf : C7) * Q = -rC (-1 - ω) e1 e2 e3 e4 0 := by linear_combination eQ
    have h := congrArg norm e
    rw [norm_mul, nQ, mul_one, norm_neg] at h
    exact h
  have nRf0 : ‖rC (-1 - ω) e1 e2 e3 e4 0‖ ≤ ε := by
    have e : rC (-1 - ω) e1 e2 e3 e4 0 =
        (rC (-1 - ω) e1 e2 e3 e4 0 + (aa + 2 * ab + ad)) - (aa + 2 * ab + ad) := by ring
    rw [e]
    exact nle_sub2 (F0.trans hεε) ns0
  have hus : ‖(uf : C7) - (aa + 2 * ab + ad)‖ ≤ ε ^ 2 := by
    have e : (uf : C7) - (aa + 2 * ab + ad) = (uf : C7) * (1 - Q) -
        (rC (-1 - ω) e1 e2 e3 e4 0 + (aa + 2 * ab + ad)) := by
      linear_combination eQ
    rw [e]
    refine nle_sub2 ?_ F0
    have h1Q : ‖1 - Q‖ ≤ ε := by
      have e' : 1 - Q = -(rC (-1 - ω) e1 e2 e3 e4 1 - 1) - (Q - rC (-1 - ω) e1 e2 e3 e4 1) := by
        ring
      rw [e']
      refine nle_sub2 (by rw [norm_neg]; exact F1) (hQ1.trans ?_)
      rw [nuf]
      exact nRf0
    rw [norm_mul, nuf]
    calc ‖rC (-1 - ω) e1 e2 e3 e4 0‖ * ‖1 - Q‖ ≤ ε * ε :=
          mul_le_mul nRf0 h1Q (norm_nonneg _) hε0
      _ = ε ^ 2 := by ring
  have hDfv : ‖Df‖ = ‖rC (-1 - ω) e1 e2 e3 e4 0‖ := by
    rw [hDf]
    have hd : d⁄dX ℤ_[7] (Phi (-1 - ω) e1 e2 e3 e4) = Rser (-1 - ω) e1 e2 e3 e4 +
        X * d⁄dX ℤ_[7] (Rser (-1 - ω) e1 e2 e3 e4) := by
      rw [Phi_eq_X_mul, Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one]
      ring
    have ng : ∀ n, ‖ιC (coeff n (d⁄dX ℤ_[7] (Rser (-1 - ω) e1 e2 e3 e4)))‖ ≤ 1 := fun n => nZ _
    have hg0 : ιC (coeff 0 (d⁄dX ℤ_[7] (Rser (-1 - ω) e1 e2 e3 e4))) =
        rC (-1 - ω) e1 e2 e3 e4 1 := by
      rw [coeff_derivative, rC]
      simp
    have hdv : ‖StrassmannC.ev (fun n => ιC (coeff n (d⁄dX ℤ_[7] (Rser (-1 - ω) e1 e2 e3 e4))))
        (uf : C7) - rC (-1 - ω) e1 e2 e3 e4 1‖ ≤ ‖(uf : C7)‖ := by
      rw [← hg0]
      exact norm_ev_sub_le ng huf
    have nG : ‖StrassmannC.ev (fun n => ιC (coeff n (d⁄dX ℤ_[7] (Rser (-1 - ω) e1 e2 e3 e4))))
        (uf : C7)‖ = 1 := by
      have e : StrassmannC.ev (fun n => ιC (coeff n (d⁄dX ℤ_[7] (Rser (-1 - ω) e1 e2 e3 e4))))
          (uf : C7) = 1 + ((StrassmannC.ev (fun n => ιC (coeff n (d⁄dX ℤ_[7]
            (Rser (-1 - ω) e1 e2 e3 e4)))) (uf : C7) - rC (-1 - ω) e1 e2 e3 e4 1) +
              (rC (-1 - ω) e1 e2 e3 e4 1 - 1)) := by ring
      have hlt1 : ‖(StrassmannC.ev (fun n => ιC (coeff n (d⁄dX ℤ_[7] (Rser (-1 - ω) e1 e2 e3 e4))))
          (uf : C7) - rC (-1 - ω) e1 e2 e3 e4 1) + (rC (-1 - ω) e1 e2 e3 e4 1 - 1)‖ < 1 :=
        nlt_add2 (hdv.trans_lt huf) (F1.trans_lt hεlt)
      rw [e, norm_add_dom (by rw [norm_one]; exact hlt1), norm_one]
    have ev : ((evU huf (d⁄dX ℤ_[7] (Phi (-1 - ω) e1 e2 e3 e4)) : O7) : C7) =
        (uf : C7) * StrassmannC.ev (fun n => ιC (coeff n (d⁄dX ℤ_[7]
          (Rser (-1 - ω) e1 e2 e3 e4)))) (uf : C7) := by
      rw [hd, map_add, hRf, zero_add, map_mul, evU_X, MulMemClass.coe_mul, coe_evU]
    have n1u : ‖1 + (uf : C7)‖ = 1 := by
      rw [norm_add_dom (by rw [norm_one]; exact huf), norm_one]
    rw [ev, norm_mul, norm_mul, norm_mul, nb, nG, n1u, nuf]
    ring
  have hεpos : 0 < ε := by
    rcases hε0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : ‖(uf : C7)‖ ≤ 0 := by
        rw [nuf]
        exact nRf0.trans h.symm.le
      exact huf0 (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))
  have εε : ε ^ 2 < ε := real_sq_lt hεpos hεlt
  /- ### The critical quartic -/
  have nlj : ∀ n, (lj n).c = QW.ofQ 0 → (lj n).ok → ‖(lj n).ev (ιC ω) aa ab ad‖ ≤ ε := by
    intro n hc hok
    rw [Jet.ev_eq, hc, QW.ev_ofQ, Rat.cast_zero, zero_add]
    exact Jet.norm_lin_le JC hok
  have nl1 := nlj 1 lj_c.1 lj_ok.2.1
  have nl2 := nlj 2 lj_c.2.1 lj_ok.2.2.1
  have nl3 := nlj 3 lj_c.2.2 lj_ok.2.2.2.1
  have nR0 : ‖rC ω e1 e2 e3 e4 0‖ ≤ ε := small T0 nl0
  have nR1 : ‖rC ω e1 e2 e3 e4 1‖ ≤ ε := small T1 nl1
  have nR2 : ‖rC ω e1 e2 e3 e4 2‖ ≤ ε := small T2 nl2
  have nR3 : ‖rC ω e1 e2 e3 e4 3‖ ≤ ε := small T3 nl3
  obtain ⟨ok0, ok1, ok2, ok3, okr4, okr5, okr6, okr7⟩ := kst_ok
  have nk : ∀ {z : QW}, z.ok → ‖z.ev (ιC ω)‖ ≤ 1 := by
    intro z hz
    exact QW.norm_ev_le _ JC.hw1 hz
  have hk0 : (rst 4).ev (ιC ω) * kst0.ev (ιC ω) = 1 := by
    have h := congrArg (QW.ev (ιC ω)) kst_rel.1
    simp only [QW.ev_mul _ hw, QW.ev_ofQ, Rat.cast_one] at h
    exact h
  have hk1 : (rst 4).ev (ιC ω) * kst1.ev (ιC ω) + (rst 5).ev (ιC ω) * kst0.ev (ιC ω) = 0 := by
    have h := congrArg (QW.ev (ιC ω)) kst_rel.2.1
    simp only [QW.ev_add, QW.ev_mul _ hw, QW.ev_ofQ, Rat.cast_zero] at h
    exact h
  have hk2 : (rst 4).ev (ιC ω) * kst2.ev (ιC ω) + (rst 5).ev (ιC ω) * kst1.ev (ιC ω) +
      (rst 6).ev (ιC ω) * kst0.ev (ιC ω) = 0 := by
    have h := congrArg (QW.ev (ιC ω)) kst_rel.2.2.1
    simp only [QW.ev_add, QW.ev_mul _ hw, QW.ev_ofQ, Rat.cast_zero] at h
    exact h
  have hk3 : (rst 4).ev (ιC ω) * kst3.ev (ιC ω) + (rst 5).ev (ιC ω) * kst2.ev (ιC ω) +
      (rst 6).ev (ιC ω) * kst1.ev (ιC ω) + (rst 7).ev (ιC ω) * kst0.ev (ιC ω) = 0 := by
    have h := congrArg (QW.ev (ιC ω)) kst_rel.2.2.2
    simp only [QW.ev_add, QW.ev_mul _ hw, QW.ev_ofQ, Rat.cast_zero] at h
    exact h
  have nr4s : ‖(rst 4).ev (ιC ω)‖ = 1 := norm_eq_one_of_mul hk0 (nk okr4) (nk ok0)
  have nR4 : ‖rC ω e1 e2 e3 e4 4‖ = 1 := by
    have e : rC ω e1 e2 e3 e4 4 = (rst 4).ev (ιC ω) + (rC ω e1 e2 e3 e4 4 - (rst 4).ev (ιC ω)) := by
      ring
    rw [e, norm_add_dom (by rw [nr4s]; exact T4.trans_lt hεlt), nr4s]
  have hlow : ∀ n, n < 4 → ‖coeff n (Rser ω e1 e2 e3 e4)‖ ≤ ε := by
    intro n hn
    rw [← norm_ιC]
    interval_cases n
    · exact nR0
    · exact nR1
    · exact nR2
    · exact nR3
  have h4 : ‖coeff 4 (Rser ω e1 e2 e3 e4)‖ = 1 := by
    rw [← norm_ιC]
    exact nR4
  obtain ⟨V, H, L, κ, hRVG, hV, hH, nL0, nL1, nL2, nL3, eL0, eL1, eL2, eL3, eK0, eK1, eK2, eK3⟩ :=
    factor4 (Rser ω e1 e2 e3 e4) hε0 hεlt hlow h4
  have iK0 : rC ω e1 e2 e3 e4 4 * ιC (κ 0) = 1 := by
    have h := congrArg ιC eK0
    simp only [map_mul, map_one] at h
    exact h
  have iK1 : rC ω e1 e2 e3 e4 4 * ιC (κ 1) + rC ω e1 e2 e3 e4 5 * ιC (κ 0) = 0 := by
    have h := congrArg ιC eK1
    simp only [map_add, map_mul, map_zero] at h
    exact h
  have iK2 : rC ω e1 e2 e3 e4 4 * ιC (κ 2) + rC ω e1 e2 e3 e4 5 * ιC (κ 1) +
      rC ω e1 e2 e3 e4 6 * ιC (κ 0) = 0 := by
    have h := congrArg ιC eK2
    simp only [map_add, map_mul, map_zero] at h
    exact h
  have iK3 : rC ω e1 e2 e3 e4 4 * ιC (κ 3) + rC ω e1 e2 e3 e4 5 * ιC (κ 2) +
      rC ω e1 e2 e3 e4 6 * ιC (κ 1) + rC ω e1 e2 e3 e4 7 * ιC (κ 0) = 0 := by
    have h := congrArg ιC eK3
    simp only [map_add, map_mul, map_zero] at h
    exact h
  have iL0 : ιC (L 0) = rC ω e1 e2 e3 e4 0 * ιC (κ 0) := by
    show ιC (L 0) = ιC (coeff 0 (Rser ω e1 e2 e3 e4)) * ιC (κ 0)
    rw [eL0, map_mul]
  have iL1 : ιC (L 1) = rC ω e1 e2 e3 e4 0 * ιC (κ 1) + rC ω e1 e2 e3 e4 1 * ιC (κ 0) := by
    show ιC (L 1) = ιC (coeff 0 (Rser ω e1 e2 e3 e4)) * ιC (κ 1) +
      ιC (coeff 1 (Rser ω e1 e2 e3 e4)) * ιC (κ 0)
    rw [eL1, map_add, map_mul, map_mul]
  have iL2 : ιC (L 2) = rC ω e1 e2 e3 e4 0 * ιC (κ 2) + rC ω e1 e2 e3 e4 1 * ιC (κ 1) +
      rC ω e1 e2 e3 e4 2 * ιC (κ 0) := by
    show ιC (L 2) = ιC (coeff 0 (Rser ω e1 e2 e3 e4)) * ιC (κ 2) +
      ιC (coeff 1 (Rser ω e1 e2 e3 e4)) * ιC (κ 1) + ιC (coeff 2 (Rser ω e1 e2 e3 e4)) * ιC (κ 0)
    rw [eL2, map_add, map_add, map_mul, map_mul, map_mul]
  have iL3 : ιC (L 3) = rC ω e1 e2 e3 e4 0 * ιC (κ 3) + rC ω e1 e2 e3 e4 1 * ιC (κ 2) +
      rC ω e1 e2 e3 e4 2 * ιC (κ 1) + rC ω e1 e2 e3 e4 3 * ιC (κ 0) := by
    show ιC (L 3) = ιC (coeff 0 (Rser ω e1 e2 e3 e4)) * ιC (κ 3) +
      ιC (coeff 1 (Rser ω e1 e2 e3 e4)) * ιC (κ 2) + ιC (coeff 2 (Rser ω e1 e2 e3 e4)) * ιC (κ 1) +
        ιC (coeff 3 (Rser ω e1 e2 e3 e4)) * ιC (κ 0)
    rw [eL3, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul]
  -- the four critical roots
  have hu' : ∀ i, ‖uCof u i‖ < 1 := hu
  have hG0 : ∀ i, evU (hu i) (X ^ 4 + Lpoly L + H) = 0 := fun i =>
    evU_eq_zero_of_unit hV (hu i) (by rw [← hRVG]; exact (hP i).1)
  have hroot : ∀ i, uCof u i ^ 4 + ev4 (fun j => ιC (L j)) (uCof u i) +
      StrassmannC.ev (fun n => ιC (coeff n H)) (uCof u i) = 0 := by
    intro i
    have h := congrArg (fun t : O7 => (t : C7)) (hG0 i)
    simp only [ZeroMemClass.coe_zero] at h
    rw [coe_evU_G] at h
    exact h
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = Finset.univ.sup' Finset.univ_nonempty (fun i => ‖uCof u i‖) :=
    ⟨_, rfl⟩
  have hρu : ∀ i, ‖uCof u i‖ ≤ ρ := fun i => by
    rw [hρdef]
    exact Finset.le_sup' (fun i => ‖uCof u i‖) (Finset.mem_univ i)
  have hρ1 : ρ < 1 := by
    rw [hρdef]
    exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ => hu' i
  have hρ0 : 0 < ρ := lt_of_lt_of_le (norm_pos_iff.mpr (hu0 0)) (hρu 0)
  have hinj' : Function.Injective (uCof u) := fun i j h => hinj (Subtype.ext h)
  have hH' : ∀ n, ‖ιC (coeff n H)‖ ≤ ε ^ 2 := fun n => by
    rw [norm_ιC]
    exact hH n
  obtain ⟨ce0, ce1, ce2, ce3⟩ := interp hinj' hρ0 hρ1 hρu (sq_nonneg ε) hH' hroot
  have nc0 : ‖qc0 (uCof u)‖ ≤ ε := small ce0 (show ‖ιC (L 0)‖ ≤ ε by rw [norm_ιC]; exact nL0)
  have nc1 : ‖qc1 (uCof u)‖ ≤ ε := small ce1 (show ‖ιC (L 1)‖ ≤ ε by rw [norm_ιC]; exact nL1)
  have nc2 : ‖qc2 (uCof u)‖ ≤ ε := small ce2 (show ‖ιC (L 2)‖ ≤ ε by rw [norm_ιC]; exact nL2)
  have nc3 : ‖qc3 (uCof u)‖ ≤ ε := small ce3 (show ‖ιC (L 3)‖ ≤ ε by rw [norm_ιC]; exact nL3)
  /- ### The linear forms -/
  have hη : ε ≤ max ε (7 * ‖aa - 2 * ab + ad‖) := le_max_left _ _
  have hη7 : max ε (7 * ‖aa - 2 * ab + ad‖) ≤ 7 * ε :=
    max_le (le_mul_of_one_le_left hε0 (by norm_num)) (mul_le_mul_of_nonneg_left nl0 (by norm_num))
  have n7 : ‖(aa - 2 * ab + ad) / 7‖ = 7 * ‖aa - 2 * ab + ad‖ := by
    rw [norm_div, Gauss7.C7.norm_seven, div_inv_eq_mul, mul_comm]
  have t6' : ‖rC ω e1 e2 e3 e4 6 - (rst 6).ev (ιC ω)‖ ≤ max ε (7 * ‖aa - 2 * ab + ad‖) := by
    have e : rC ω e1 e2 e3 e4 6 - (rst 6).ev (ιC ω) =
        (rC ω e1 e2 e3 e4 6 - (rst 6).ev (ιC ω) - (aa - 2 * ab + ad) / 7) + (aa - 2 * ab + ad) / 7 := by
      ring
    rw [e]
    exact nle_add2 (T6.trans (le_max_left _ _)) (by rw [n7]; exact le_max_right _ _)
  have nK : ∀ j, ‖ιC (κ j)‖ ≤ 1 := fun j => nZ _
  obtain ⟨d0, d1, d2, d3⟩ := kappa_dev hε0 hη hη7 iK0 iK1 iK2 iK3 hk0 hk1 hk2 hk3 (nK 0) (nK 1)
    (nK 2) (nk ok0) (nk ok1) (nk ok2) (nk ok3) (nk okr5) (nk okr6) (nk okr7) nR4 T4 T5 t6' T7
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = max (ε ^ 2) (7 * ε * ‖aa - 2 * ab + ad‖) := ⟨_, rfl⟩
  have bE : ε ^ 2 ≤ E := by
    rw [hE]
    exact le_max_left _ _
  obtain ⟨Le0, Le1, Le2, Le3⟩ := L_dev hε0 nl0 hE T0 T1 T2 T3 rfl nl1 nl2 nl3 (nK 0) (nK 1)
    (nK 2) (nK 3) d0 d1 d2 d3
  have dev : ∀ {c l Lk Lst : C7}, ‖c - l‖ ≤ ε ^ 2 → l = Lk → ‖Lk - Lst‖ ≤ E → ‖c - Lst‖ ≤ E := by
    intro c l Lk Lst h1 h2 h3
    have e : c - Lst = (c - l) + (Lk - Lst) := by
      rw [h2]
      ring
    rw [e]
    exact nle_add2 (h1.trans bE) h3
  have D0 := dev ce0 iL0 Le0
  have D1 := dev ce1 iL1 Le1
  have D2 := dev ce2 iL2 Le2
  have D3 := dev ce3 iL3 Le3
  have hw' : ιC ω ^ 2 + ιC ω + 1 = 0 := hw
  have elj0 : (lj 0).ev (ιC ω) aa ab ad = aa - 2 * ab + ad := by
    rw [crit_low.2.2.2.2]
    simp only [Jet.ev, Jet.lin, QW.ev, QW.ofQ, Rat.cast_zero, Rat.cast_one, Rat.cast_neg,
      Rat.cast_ofNat]
    ring
  have eLj0 : Lj0.ev (ιC ω) aa ab ad = kst0.ev (ιC ω) * (aa - 2 * ab + ad) := by
    rw [Lj0, Jet.ev_scal _ _ _ _ hw', elj0]
  have eLj1 : Lj1.ev (ιC ω) aa ab ad = kst1.ev (ιC ω) * (aa - 2 * ab + ad) +
      kst0.ev (ιC ω) * (lj 1).ev (ιC ω) aa ab ad := by
    rw [Lj1, Jet.ev_add, Jet.ev_scal _ _ _ _ hw', Jet.ev_scal _ _ _ _ hw', elj0]
  have eLj2 : Lj2.ev (ιC ω) aa ab ad = kst2.ev (ιC ω) * (aa - 2 * ab + ad) +
      kst1.ev (ιC ω) * (lj 1).ev (ιC ω) aa ab ad + kst0.ev (ιC ω) * (lj 2).ev (ιC ω) aa ab ad := by
    rw [Lj2, Jet.ev_add, Jet.ev_add, Jet.ev_scal _ _ _ _ hw', Jet.ev_scal _ _ _ _ hw',
      Jet.ev_scal _ _ _ _ hw', elj0]
  have eLj3 : Lj3.ev (ιC ω) aa ab ad = kst3.ev (ιC ω) * (aa - 2 * ab + ad) +
      kst2.ev (ιC ω) * (lj 1).ev (ιC ω) aa ab ad + kst1.ev (ιC ω) * (lj 2).ev (ιC ω) aa ab ad +
        kst0.ev (ιC ω) * (lj 3).ev (ιC ω) aa ab ad := by
    rw [Lj3, Jet.ev_add, Jet.ev_add, Jet.ev_add, Jet.ev_scal _ _ _ _ hw', Jet.ev_scal _ _ _ _ hw',
      Jet.ev_scal _ _ _ _ hw', Jet.ev_scal _ _ _ _ hw', elj0]
  have e5 : (⟨QW.ofQ 0, QW.ofQ 5, QW.ofQ 10, QW.ofQ 5⟩ : Jet).ev (ιC ω) aa ab ad =
      5 * (aa + 2 * ab + ad) := by
    simp only [Jet.ev, Jet.lin, QW.ev, QW.ofQ, Rat.cast_zero, Rat.cast_ofNat]
    ring
  have hSlin : Lj0.ev (ιC ω) aa ab ad - Lj1.ev (ιC ω) aa ab ad +
      (Lj2.ev (ιC ω) aa ab ad - Lj3.ev (ιC ω) aa ab ad) = 5 * (aa + 2 * ab + ad) := by
    have h : ((Lj0.sub Lj1).add (Lj2.sub Lj3)).ev (ιC ω) aa ab ad =
        (⟨QW.ofQ 0, QW.ofQ 5, QW.ofQ 10, QW.ofQ 5⟩ : Jet).ev (ιC ω) aa ab ad := by
      rw [Lj_facts.1]
    rw [Jet.ev_add, Jet.ev_sub, Jet.ev_sub, e5] at h
    exact h
  rw [eLj0, eLj1, eLj2, eLj3] at hSlin
  have hS := four_dev hSlin D0 D1 D2 D3
  /- ### The norm -/
  have hPS : ∏ i, (1 + uCof u i) =
      1 + (qc0 (uCof u) - qc1 (uCof u) + qc2 (uCof u) - qc3 (uCof u)) := by
    have h := quartic_eq (uCof u) (-1)
    have e : ∏ j : Fin 4, (-1 - uCof u j) = ∏ i, (1 + uCof u i) := by
      rw [Fin.prod_univ_four, Fin.prod_univ_four]
      ring
    rw [e] at h
    linear_combination (-1 : C7) * h
  have hprod : (∏ i, (1 + uCof u i)) * (1 + (uf : C7)) = 1 := by
    have e : (∏ i, x i) = xiC ω ^ 4 * ∏ i, (1 + uCof u i) := by
      rw [Fin.prod_univ_four, Fin.prod_univ_four, hx 0, hx 1, hx 2, hx 3]
      ring
    rw [e, hxf, xiC_eq hω, xiC_eq hω2, map_sub, map_neg, map_one] at hN
    linear_combination (-1 : C7) * hN - (∏ i, (1 + uCof u i)) * (1 + (uf : C7)) *
      (ιC ω ^ 8 + ιC ω ^ 7 - ιC ω ^ 6 + ιC ω ^ 4 - ιC ω ^ 3 + ιC ω - 1) * hw
  have hA : ‖aa + 2 * ab + ad‖ ≤ E := by
    have hSu : ‖(qc0 (uCof u) - qc1 (uCof u) + qc2 (uCof u) - qc3 (uCof u)) * (uf : C7)‖ ≤
        ε ^ 2 := by
      rw [norm_mul, sq]
      exact mul_le_mul (nle_sub2 (nle_add2 (nle_sub2 nc0 nc1) nc2) nc3) (nuf.le.trans nRf0)
        (norm_nonneg _) hε0
    have e : (6 : C7) * (aa + 2 * ab + ad) =
        -((qc0 (uCof u) - qc1 (uCof u) + qc2 (uCof u) - qc3 (uCof u)) - 5 * (aa + 2 * ab + ad)) -
          ((uf : C7) - (aa + 2 * ab + ad)) -
            (qc0 (uCof u) - qc1 (uCof u) + qc2 (uCof u) - qc3 (uCof u)) * (uf : C7) := by
      have h := hprod
      rw [hPS] at h
      linear_combination h
    have h6 : ‖(6 : C7) * (aa + 2 * ab + ad)‖ ≤ E := by
      rw [e]
      exact nle_sub2 (nle_sub2 (by rw [norm_neg]; exact hS) (hus.trans bE)) (hSu.trans bE)
    rwa [norm_mul, norm_six_C7, one_mul] at h6
  /- ### The trace -/
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : PowerSeries ℤ_[7],
      Ψ = C b * ((1 + X) * d⁄dX ℤ_[7] (Phi ω e1 e2 e3 e4)) := ⟨_, rfl⟩
  have ng : ∀ n, ‖ιC (coeff n Ψ)‖ ≤ 1 := fun n => nZ _
  have hDi : ∀ i, hessDet (ιC a) (ιC b) (ιC d) (x i / (1 - x i)) (y i / (1 - y i)) =
      StrassmannC.ev (fun n => ιC (coeff n Ψ)) (uCof u i) := by
    intro i
    have eΨ : ((evU (hu i) Ψ : O7) : C7) = ιC b * ((1 + (u i : C7)) *
        ((evU (hu i) (d⁄dX ℤ_[7] (Phi ω e1 e2 e3 e4)) : O7) : C7)) := by
      rw [hΨ]
      simp only [map_mul, map_add, map_one, evU_C, evU_X, MulMemClass.coe_mul,
        AddMemClass.coe_add, OneMemClass.coe_one, coe_ιZ]
    rw [(hP i).2, show StrassmannC.ev (fun n => ιC (coeff n Ψ)) (uCof u i) =
      ((evU (hu i) Ψ : O7) : C7) from (coe_evU (hu i) Ψ).symm, eΨ]
    ring
  have hs : Summable fun n => ιC (coeff n Ψ) * psum (uCof u) n :=
    summable_psum hρ0.le hρ1 hρu ng
  have hT : ∑ i : Fin 4, hessDet (ιC a) (ιC b) (ιC d) (x i / (1 - x i)) (y i / (1 - y i)) =
      ∑' n, ιC (coeff n Ψ) * psum (uCof u) n := by
    rw [Finset.sum_congr rfl fun i _ => hDi i]
    exact sum_ev_eq hρ0.le hρ1 hρu ng
  have hsplit := Summable.sum_add_tsum_nat_add 5 hs
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsplit
  have g0 : ιC (coeff 0 Ψ) = ιC b * rC ω e1 e2 e3 e4 0 := by
    rw [hΨ, coeff_Psi_zero, map_mul, rC]
  have gS : ∀ n : ℕ, ιC (coeff (n + 1) Ψ) = ιC b * (rC ω e1 e2 e3 e4 (n + 1) * ((n : C7) + 2) +
      rC ω e1 e2 e3 e4 n * ((n : C7) + 1)) := by
    intro n
    rw [hΨ, coeff_Psi_succ, rC, rC]
    simp only [map_mul, map_add, map_natCast, map_ofNat, map_one]
  have g4 : ιC (coeff 4 Ψ) = ιC b * (rC ω e1 e2 e3 e4 4 * 5 + rC ω e1 e2 e3 e4 3 * 4) := by
    have h : ιC (coeff 4 Ψ) = ιC b * (rC ω e1 e2 e3 e4 4 * (((3 : ℕ) : C7) + 2) +
        rC ω e1 e2 e3 e4 3 * (((3 : ℕ) : C7) + 1)) := gS 3
    rw [h]
    ring
  have ngS : ∀ n : ℕ, ‖rC ω e1 e2 e3 e4 (n + 1)‖ ≤ ε → ‖rC ω e1 e2 e3 e4 n‖ ≤ ε →
      ‖ιC (coeff (n + 1) Ψ)‖ ≤ ε := by
    intro n h1 h0
    rw [gS n, norm_mul, nb, one_mul]
    refine nle_add2 ?_ ?_
    · rw [norm_mul]
      calc ‖rC ω e1 e2 e3 e4 (n + 1)‖ * ‖(n : C7) + 2‖ ≤ ε * 1 :=
            mul_le_mul h1 (by exact_mod_cast norm_num_le (n + 2)) (norm_nonneg _) hε0
        _ = ε := mul_one ε
    · rw [norm_mul]
      calc ‖rC ω e1 e2 e3 e4 n‖ * ‖(n : C7) + 1‖ ≤ ε * 1 :=
            mul_le_mul h0 (by exact_mod_cast norm_num_le (n + 1)) (norm_nonneg _) hε0
        _ = ε := mul_one ε
  have ng1 : ‖ιC (coeff 1 Ψ)‖ ≤ ε := ngS 0 nR1 nR0
  have ng2 : ‖ιC (coeff 2 Ψ)‖ ≤ ε := ngS 1 nR2 nR1
  have ng3 : ‖ιC (coeff 3 Ψ)‖ ≤ ε := ngS 2 nR3 nR2
  obtain ⟨pp1, pp4, pp5⟩ := norm_psum hε0 hε1 nc0 nc1 nc2 nc3
  have nτ : ‖∑' n, ιC (coeff (n + 5) Ψ) * psum (uCof u) (n + 5)‖ ≤ ε ^ 2 := by
    refine StrassmannC.norm_tsum_le (sq_nonneg ε) fun n => ?_
    rw [norm_mul]
    calc ‖ιC (coeff (n + 5) Ψ)‖ * ‖psum (uCof u) (n + 5)‖ ≤ 1 * ε ^ 2 :=
          mul_le_mul (ng _) (pp5 n) (norm_nonneg _) zero_le_one
      _ = ε ^ 2 := one_mul _
  have eT : (∑' n, ιC (coeff n Ψ) * psum (uCof u) n) + 16 * ιC b * rC ω e1 e2 e3 e4 0 =
      ιC (coeff 1 Ψ) * psum (uCof u) 1 + ιC (coeff 2 Ψ) * psum (uCof u) 2 +
        ιC (coeff 3 Ψ) * psum (uCof u) 3 + ιC b * 4 * rC ω e1 e2 e3 e4 3 * psum (uCof u) 4 +
        ιC b * 5 * rC ω e1 e2 e3 e4 4 * (psum (uCof u) 4 + 4 * qc0 (uCof u)) -
        20 * ιC b * rC ω e1 e2 e3 e4 4 * (qc0 (uCof u) - ιC (L 0)) +
        ∑' n, ιC (coeff (n + 5) Ψ) * psum (uCof u) (n + 5) := by
    linear_combination (-1 : C7) * hsplit + psum (uCof u) 0 * g0 +
      ιC b * rC ω e1 e2 e3 e4 0 * psum_zero (uCof u) + psum (uCof u) 4 * g4 -
      20 * ιC b * rC ω e1 e2 e3 e4 4 * iL0 - 20 * ιC b * rC ω e1 e2 e3 e4 0 * iK0
  have nT16 : ‖(∑' n, ιC (coeff n Ψ) * psum (uCof u) n) + 16 * ιC b * rC ω e1 e2 e3 e4 0‖ ≤
      ε ^ 2 := by
    rw [eT]
    have m1 : ‖ιC (coeff 1 Ψ) * psum (uCof u) 1‖ ≤ ε ^ 2 := by
      rw [norm_mul, sq]
      exact mul_le_mul ng1 (pp1 0) (norm_nonneg _) hε0
    have m2 : ‖ιC (coeff 2 Ψ) * psum (uCof u) 2‖ ≤ ε ^ 2 := by
      rw [norm_mul, sq]
      exact mul_le_mul ng2 (pp1 1) (norm_nonneg _) hε0
    have m3 : ‖ιC (coeff 3 Ψ) * psum (uCof u) 3‖ ≤ ε ^ 2 := by
      rw [norm_mul, sq]
      exact mul_le_mul ng3 (pp1 2) (norm_nonneg _) hε0
    have m4 : ‖ιC b * 4 * rC ω e1 e2 e3 e4 3 * psum (uCof u) 4‖ ≤ ε ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, nb, norm_four_C7, one_mul, one_mul, sq]
      exact mul_le_mul nR3 (pp1 3) (norm_nonneg _) hε0
    have m5 : ‖ιC b * 5 * rC ω e1 e2 e3 e4 4 * (psum (uCof u) 4 + 4 * qc0 (uCof u))‖ ≤ ε ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, nb, nR4, one_mul, mul_one]
      calc ‖(5 : C7)‖ * ‖psum (uCof u) 4 + 4 * qc0 (uCof u)‖ ≤ 1 * ε ^ 2 :=
            mul_le_mul (by exact_mod_cast norm_num_le 5) pp4 (norm_nonneg _) zero_le_one
        _ = ε ^ 2 := one_mul _
    have m6 : ‖20 * ιC b * rC ω e1 e2 e3 e4 4 * (qc0 (uCof u) - ιC (L 0))‖ ≤ ε ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, nb, nR4, mul_one, mul_one]
      calc ‖(20 : C7)‖ * ‖qc0 (uCof u) - ιC (L 0)‖ ≤ 1 * ε ^ 2 :=
            mul_le_mul (by exact_mod_cast norm_num_le 20) ce0 (norm_nonneg _) zero_le_one
        _ = ε ^ 2 := one_mul _
    exact nle_add2 (nle_sub2 (nle_add2 (nle_add2 (nle_add2 (nle_add2 m1 m2) m3) m4) m5) m6) nτ
  have hlmT : ‖aa - 2 * ab + ad‖ ≤ max (ε ^ 2) ‖∑' n, ιC (coeff n Ψ) * psum (uCof u) n‖ := by
    have e : (16 * ιC b) * (aa - 2 * ab + ad) =
        ((∑' n, ιC (coeff n Ψ) * psum (uCof u) n) + 16 * ιC b * rC ω e1 e2 e3 e4 0) -
          (∑' n, ιC (coeff n Ψ) * psum (uCof u) n) -
            16 * ιC b * (rC ω e1 e2 e3 e4 0 - (aa - 2 * ab + ad)) := by ring
    have n16 : ‖(16 * ιC b) * (aa - 2 * ab + ad)‖ = ‖aa - 2 * ab + ad‖ := by
      rw [norm_mul, norm_mul, nb, mul_one, norm_sixteen_C7, one_mul]
    rw [← n16, e]
    refine nle_sub2 (nle_sub2 (nT16.trans (le_max_left _ _)) (le_max_right _ _)) ?_
    rw [norm_mul, norm_mul, nb, mul_one, norm_sixteen_C7, one_mul]
    exact T0.trans (le_max_left _ _)
  have hTF : ‖∑' n, ιC (coeff n Ψ) * psum (uCof u) n‖ < ‖Df‖ := by
    rw [← hT, Fin.sum_univ_four]
    exact nlt_add2 (nlt_add2 (nlt_add2 (hcon 0) (hcon 1)) (hcon 2)) (hcon 3)
  have hFA : ‖Df‖ ≤ max ‖aa + 2 * ab + ad‖ (ε ^ 2) := by
    rw [hDfv]
    have e : rC (-1 - ω) e1 e2 e3 e4 0 =
        (rC (-1 - ω) e1 e2 e3 e4 0 + (aa + 2 * ab + ad)) - (aa + 2 * ab + ad) := by ring
    rw [e]
    exact nle_sub2 (F0.trans (le_max_right _ _)) (le_max_left _ _)
  /- ### Combination -/
  have hAE : ‖aa + 2 * ab + ad‖ ≤ max (ε ^ 2) (7 * ε * ‖aa - 2 * ab + ad‖) := by
    rw [← hE]
    exact hA
  obtain ⟨cA, cF, clm⟩ := combine hε0 hε7 (norm_nonneg _) hAE hlmT hTF hFA
  have nσ : ‖aa + ad‖ ≤ ε ^ 2 := by
    have e : (2 : C7) * (aa + ad) = (aa + 2 * ab + ad) + (aa - 2 * ab + ad) := by ring
    have h := nle_add2 cA clm
    rw [← e, norm_mul, norm_two_C7, one_mul] at h
    exact h
  have nb2 : ‖ab‖ ≤ ε ^ 2 := by
    have e : (4 : C7) * ab = (aa + 2 * ab + ad) - (aa - 2 * ab + ad) := by ring
    have h := nle_sub2 cA clm
    rw [← e, norm_mul, norm_four_C7, one_mul] at h
    exact h
  have naa : ‖aa‖ = ε := by
    by_contra hne
    have hlt : ‖aa‖ < ε := lt_of_le_of_ne haa hne
    have hab' : ‖ab‖ < ε := lt_of_le_of_lt nb2 εε
    have had' : ‖ad‖ = ε := by
      by_contra hne'
      have hlt' : ‖ad‖ < ε := lt_of_le_of_ne had hne'
      have hmx : max (max ‖aa‖ ‖ab‖) ‖ad‖ < ε := max_lt (max_lt hlt hab') hlt'
      rw [← hεdef] at hmx
      exact lt_irrefl _ hmx
    have h := norm_add_dom (x := ad) (y := aa) (by rw [had']; exact hlt)
    rw [had', add_comm] at h
    rw [h] at nσ
    exact lt_irrefl _ (lt_of_le_of_lt nσ εε)
  have hE2 : E ≤ ε ^ 2 := by
    rw [hE]
    exact max_le le_rfl (real_E2 hε0 h7 clm)
  /- ### The Newton polygon -/
  have eLj1' : Lj1.ev (ιC ω) aa ab ad = 90 * aa + Lj1.ld.ev (ιC ω) * (aa + ad) +
      Lj1.lb.ev (ιC ω) * ab := by
    rw [Jet.ev_eq, Jet.lin, Lj_facts.2.1, Lj_facts.2.2.1, QW.ev_add, QW.ev_ofQ, QW.ev_ofQ,
      Rat.cast_zero, Rat.cast_ofNat]
    ring
  have hc1 : ‖qc1 (uCof u)‖ = ε := by
    have a1 : ‖qc1 (uCof u) - Lj1.ev (ιC ω) aa ab ad‖ ≤ ε ^ 2 := by
      rw [eLj1]
      exact D1.trans hE2
    have a2 : ‖Lj1.ev (ιC ω) aa ab ad - 90 * aa‖ ≤ ε ^ 2 := by
      rw [eLj1']
      have e : 90 * aa + Lj1.ld.ev (ιC ω) * (aa + ad) + Lj1.lb.ev (ιC ω) * ab - 90 * aa =
          Lj1.ld.ev (ιC ω) * (aa + ad) + Lj1.lb.ev (ιC ω) * ab := by ring
      rw [e]
      exact nle_add2 (pm1 (nk Lj_facts.2.2.2.2) nσ) (pm1 (nk Lj_facts.2.2.2.1) nb2)
    have n90 : ‖90 * aa‖ = ε := by rw [norm_mul, norm_ninety_C7, one_mul, naa]
    have e : qc1 (uCof u) = 90 * aa + ((qc1 (uCof u) - Lj1.ev (ιC ω) aa ab ad) +
        (Lj1.ev (ιC ω) aa ab ad - 90 * aa)) := by ring
    rw [e, norm_add_dom (by rw [n90]; exact lt_of_le_of_lt (nle_add2 a1 a2) εε), n90]
  have hc0 : ‖qc0 (uCof u)‖ ≤ ε ^ 2 := by
    have a1 : ‖qc0 (uCof u) - kst0.ev (ιC ω) * (aa - 2 * ab + ad)‖ ≤ ε ^ 2 := D0.trans hE2
    have a2 : ‖kst0.ev (ιC ω) * (aa - 2 * ab + ad)‖ ≤ ε ^ 2 := pm1 (nk ok0) clm
    have e : qc0 (uCof u) = (qc0 (uCof u) - kst0.ev (ιC ω) * (aa - 2 * ab + ad)) +
        kst0.ev (ιC ω) * (aa - 2 * ab + ad) := by ring
    rw [e]
    exact nle_add2 a1 a2
  have h64 : (ε ^ 2) ^ 3 < ε ^ 4 := real_six_lt_four hεpos hεlt
  have hc0' : ‖qc0 (uCof u)‖ ^ 3 < ε ^ 4 :=
    lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) hc0 3) h64
  obtain ⟨i, hi3, hiP⟩ := root_cube hu' hεpos hc1 nc2 nc3 hc0'
  have hdPhi : ((evU (hu i) (d⁄dX ℤ_[7] (Phi ω e1 e2 e3 e4)) : O7) : C7) =
      uCof u i * ((evU (hu i) V : O7) : C7) * (4 * uCof u i ^ 3 + ιC (L 1) +
        2 * ιC (L 2) * uCof u i + 3 * ιC (L 3) * uCof u i ^ 2 +
          ((evU (hu i) (d⁄dX ℤ_[7] H) : O7) : C7)) := by
    rw [Phi_eq_X_mul]
    exact evU_deriv_at_zero hRVG (hu i) (hG0 i)
  have nH' : ‖((evU (hu i) (d⁄dX ℤ_[7] H) : O7) : C7)‖ ≤ ε ^ 2 := by
    refine norm_evU_le (sq_nonneg ε) (fun n => ?_) (hu i)
    rw [coeff_derivative, norm_mul]
    calc ‖coeff (n + 1) H‖ * ‖((n : ℤ_[7]) + 1)‖ ≤ ε ^ 2 * 1 :=
          mul_le_mul (hH _) (PadicInt.norm_le_one _) (norm_nonneg _) (sq_nonneg ε)
      _ = ε ^ 2 := mul_one _
  have nu1 : ‖uCof u i‖ ≤ 1 := (hu' i).le
  have hGP : ‖(4 * uCof u i ^ 3 + ιC (L 1) + 2 * ιC (L 2) * uCof u i +
      3 * ιC (L 3) * uCof u i ^ 2 + ((evU (hu i) (d⁄dX ℤ_[7] H) : O7) : C7)) -
      (4 * uCof u i ^ 3 + 3 * qc3 (uCof u) * uCof u i ^ 2 + 2 * qc2 (uCof u) * uCof u i +
        qc1 (uCof u))‖ ≤ ε ^ 2 := by
    have e : (4 * uCof u i ^ 3 + ιC (L 1) + 2 * ιC (L 2) * uCof u i +
        3 * ιC (L 3) * uCof u i ^ 2 + ((evU (hu i) (d⁄dX ℤ_[7] H) : O7) : C7)) -
        (4 * uCof u i ^ 3 + 3 * qc3 (uCof u) * uCof u i ^ 2 + 2 * qc2 (uCof u) * uCof u i +
          qc1 (uCof u)) = (ιC (L 1) - qc1 (uCof u)) + 2 * (ιC (L 2) - qc2 (uCof u)) * uCof u i +
        3 * (ιC (L 3) - qc3 (uCof u)) * uCof u i ^ 2 +
          ((evU (hu i) (d⁄dX ℤ_[7] H) : O7) : C7) := by ring
    rw [e]
    refine nle_add2 (nle_add2 (nle_add2 ?_ ?_) ?_) nH'
    · rw [norm_sub_rev]
      exact ce1
    · rw [norm_mul, norm_mul, norm_two_C7, one_mul]
      calc ‖ιC (L 2) - qc2 (uCof u)‖ * ‖uCof u i‖ ≤ ε ^ 2 * 1 :=
            mul_le_mul (by rw [norm_sub_rev]; exact ce2) nu1 (norm_nonneg _) (sq_nonneg ε)
        _ = ε ^ 2 := mul_one _
    · rw [norm_mul, norm_mul, norm_three_C7, one_mul, norm_pow]
      calc ‖ιC (L 3) - qc3 (uCof u)‖ * ‖uCof u i‖ ^ 2 ≤ ε ^ 2 * 1 :=
            mul_le_mul (by rw [norm_sub_rev]; exact ce3) (pow_le_one₀ (norm_nonneg _) nu1)
              (by positivity) (sq_nonneg ε)
        _ = ε ^ 2 := mul_one _
  have nG : ‖4 * uCof u i ^ 3 + ιC (L 1) + 2 * ιC (L 2) * uCof u i +
      3 * ιC (L 3) * uCof u i ^ 2 + ((evU (hu i) (d⁄dX ℤ_[7] H) : O7) : C7)‖ = ε := by
    have e : 4 * uCof u i ^ 3 + ιC (L 1) + 2 * ιC (L 2) * uCof u i +
        3 * ιC (L 3) * uCof u i ^ 2 + ((evU (hu i) (d⁄dX ℤ_[7] H) : O7) : C7) =
        (4 * uCof u i ^ 3 + 3 * qc3 (uCof u) * uCof u i ^ 2 + 2 * qc2 (uCof u) * uCof u i +
          qc1 (uCof u)) + ((4 * uCof u i ^ 3 + ιC (L 1) + 2 * ιC (L 2) * uCof u i +
            3 * ιC (L 3) * uCof u i ^ 2 + ((evU (hu i) (d⁄dX ℤ_[7] H) : O7) : C7)) -
              (4 * uCof u i ^ 3 + 3 * qc3 (uCof u) * uCof u i ^ 2 +
                2 * qc2 (uCof u) * uCof u i + qc1 (uCof u))) := by ring
    rw [e, norm_add_dom (by rw [hiP]; exact lt_of_le_of_lt hGP εε), hiP]
  have nV : ‖((evU (hu i) V : O7) : C7)‖ = 1 := norm_evU_unit hV (hu i)
  have n1u : ‖1 + (u i : C7)‖ = 1 := by
    rw [norm_add_dom (by rw [norm_one]; exact hu i), norm_one]
  have hDin : ‖hessDet (ιC a) (ιC b) (ιC d) (x i / (1 - x i)) (y i / (1 - y i))‖ =
      ‖uCof u i‖ * ε := by
    rw [(hP i).2, hdPhi, norm_mul, norm_mul, norm_mul, norm_mul, nb, n1u, nV, nG]
    ring
  have hlt := hcon i
  rw [hDin] at hlt
  have h1 : (‖uCof u i‖ * ε) ^ 3 < ‖Df‖ ^ 3 :=
    pow_lt_pow_left₀ hlt (mul_nonneg (norm_nonneg _) hε0) (by norm_num)
  have h2 : ‖Df‖ ^ 3 ≤ (ε ^ 2) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) cF 3
  have h3 : (‖uCof u i‖ * ε) ^ 3 = ε ^ 4 := by
    rw [mul_pow, hi3]
    ring
  rw [h3] at h1
  exact lt_irrefl _ ((h1.trans_le h2).trans h64)

end NahmDR.R2
