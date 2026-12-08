import NahmDR.R2Ndc
import NahmDR.Pair23
import NahmDR.Cap23Defs

/-!
# Section 23.1: the six rows and Theorem 23.4

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.1.
For the six rows `(2, 2, 6), (2, 5, 6), (4, 1, 4), (4, 6, 4), (6, 2, 2), (6, 5, 2)`, four
critical points over a cyclotomic residue pair `(c, c)` and a fold over the opposite pair
`(c', c')` (`{c, c'} = {2, 4}`) satisfy the comparison of Theorem 23.4: some critical point is
at least as deep as the fold.

* `nd_normal`: the rows `(4, 6, 4)` (`c = 2`) and `(4, 1, 4)` (`c = 4`) are the normal form of
  `R2.norm_depth`, with `ω ≡ c`; the critical points lie in the disc of `ξ = ω/(1 + ω)` and the
  fold in the disc of `ξ' = ω'/(1 + ω')`, `ω' = -1 - ω`. The norm `(∏ x) x_f = ±1` is `-1`
  because `ξ⁴ξ' = -1`.
* `sol_T`: the one-coordinate move `T`: `x ↦ 1/(1 - x)`, `y ↦ y`, `X ↦ -1 - 1/X`, with the
  matrix `(1 - 1/a, -b/a, Δ/a)` and the exponents multiplied by `2α`
  (`m' = 2α²m`, `α' = 2αm(α - m)`, `β' = -2αmβ`, `δ' = 2α(αδ - β²)`); `T_det`: `D' aX = -D`.
* `nd_T`: the rows `(2, 2, 6)`, `(2, 5, 6)` are moved by `T` to `(4, 6, 4)`, `(4, 1, 4)`.
* `sol_S`, `nd_S`: the exchange `S` moves `(6, 2, 2)`, `(6, 5, 2)` to `(2, 2, 6)`, `(2, 5, 6)`.
* `depth_compare`: all six rows.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.R2 NahmDR.Lemma223

namespace NahmDR.Ndc23

/-! ## Small facts -/

theorem ne_zero_of_norm_one {z : C7} (h : ‖z‖ = 1) : z ≠ 0 := fun h0 => by
  rw [h0, norm_zero] at h
  exact zero_ne_one h

theorem X_eq {x X : C7} (hXx : X * (1 - x) = x) (h1 : ‖1 - x‖ = 1) : X = x / (1 - x) := by
  rw [eq_div_iff (ne_zero_of_norm_one h1)]
  exact hXx

theorem nlt_sub {x y : C7} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x - y‖ < r := by
  rw [sub_eq_add_neg]
  exact nlt_add2 hx (by rwa [norm_neg])

theorem csub_near {X w c : C7} (h1 : ‖X - c‖ < 1) (h2 : ‖w - c‖ < 1) : ‖X - w‖ < 1 := by
  have e : X - w = (X - c) - (w - c) := by ring
  rw [e]
  exact nlt_sub h1 h2

theorem nlt_mul_le {z w : C7} (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) : ‖z * w‖ < 1 := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hw) hz

theorem nle_mul_lt {z w : C7} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ < 1) : ‖z * w‖ < 1 := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hz) hw

theorem norm_seven_lt : ‖(7 : C7)‖ < 1 := by
  rw [NahmDR.Gauss7.C7.norm_seven]
  norm_num

theorem seven_mul_lt (k : C7) (hk : ‖k‖ ≤ 1) : ‖7 * k‖ < 1 :=
  nlt_mul_le norm_seven_lt hk

theorem norm_half_seven : ‖(7 : C7) / 2‖ < 1 := by
  rw [norm_div, norm_two_C7, div_one]
  exact norm_seven_lt

theorem norm_le_one_of_lt {z : C7} (h : ‖z‖ < 1) : ‖z‖ ≤ 1 := h.le

theorem norm_int_le_one (n : ℤ) : ‖(n : C7)‖ ≤ 1 := by
  have e : (n : C7) = ιC (n : ℤ_[7]) := (map_intCast ιC n).symm
  rw [e, norm_ιC]
  exact PadicInt.norm_le_one _

/-- A unit congruent to a nonzero residue. -/
theorem norm_of_cong {z : C7} {n : ℕ} (hn : Nat.Coprime 7 n) (h : ‖z - (n : C7)‖ < 1) :
    ‖z‖ = 1 := by
  have e : z = (n : C7) + (z - n) := by ring
  rw [e, norm_add_dom (by rw [C7.norm_natCast_eq_one hn]; exact h), C7.norm_natCast_eq_one hn]

/-- **Near products**. -/
theorem cmul_near {a a' b b' : C7} (ha : ‖a - a'‖ < 1) (hb : ‖b - b'‖ < 1) (nb : ‖b‖ ≤ 1)
    (na' : ‖a'‖ ≤ 1) : ‖a * b - a' * b'‖ < 1 := by
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [e]
  exact nlt_add2 (nlt_mul_le ha nb) (nle_mul_lt na' hb)

theorem seventh_zp {t : ℤ_[7]} (h : ‖t‖ < 1) : ‖t‖ ≤ 7⁻¹ := by
  obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp h
  have h1 := PadicInt.norm_le_one c
  have e7 : ((7 : ℕ) : ℝ)⁻¹ = 7⁻¹ := by norm_num
  rw [hc, norm_mul, PadicInt.norm_p, e7]
  calc (7⁻¹ : ℝ) * ‖c‖ ≤ 7⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = 7⁻¹ := mul_one _

/-- An integral rational element of `ℂ₇` comes from `ℤ₇`. -/
theorem exists_zp {z : C7} (hz : IsRat z) (h : ‖z‖ ≤ 1) : ∃ t : ℤ_[7], ιC t = z := by
  obtain ⟨q, rfl⟩ := hz
  have e : ιQ (q : ℚ_[7]) = (q : C7) := map_ratCast ιQ q
  have hn : ‖(q : ℚ_[7])‖ ≤ 1 := by
    rw [← norm_ιQ, e]
    exact h
  refine ⟨⟨(q : ℚ_[7]), hn⟩, ?_⟩
  show ιQ (q : ℚ_[7]) = (q : C7)
  exact e

theorem ιC_inj {s t : ℤ_[7]} (h : ιC s = ιC t) : s = t := by
  have h0 : ‖s - t‖ = 0 := by
    rw [← norm_ιC, map_sub, h, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

theorem isRat_neg {z : C7} (hz : IsRat z) : IsRat (-z) := by
  obtain ⟨q, rfl⟩ := hz
  exact ⟨-q, Rat.cast_neg q⟩

theorem isRat_half : IsRat (1 / 2 : C7) := by
  refine ⟨1 / 2, ?_⟩
  first
    | norm_num
    | (push_cast; ring)
    | simp

theorem coprime_of_norm_nat {n : ℕ} (h : ‖(n : C7)‖ = 1) : Nat.Coprime 7 n := by
  rw [Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 7)]
  intro hd
  have h1 := NahmDR.FlatExtra.norm_nat_dvd7 hd
  rw [h] at h1
  norm_num at h1

/-! ## The cyclotomic roots -/

theorem exists_omega {c cf : ℕ} (hc : (c = 2 ∧ cf = 4) ∨ (c = 4 ∧ cf = 2)) :
    ∃ ω : ℤ_[7], ω ^ 2 + ω + 1 = 0 ∧ ‖ιC ω - (c : C7)‖ < 1 ∧
      ‖ιC (-1 - ω) - (cf : C7)‖ < 1 := by
  obtain ⟨w, hw, hw2⟩ := exists_w7
  have n2 : ‖ιC w - 2‖ < 1 := by
    have e : ιC w - 2 = ιC (w - 2) := by rw [map_sub, map_ofNat]
    rw [e, norm_ιC]
    exact hw2
  have n4 : ‖ιC (-1 - w) - 4‖ < 1 := by
    have e : ιC (-1 - w) - 4 = -(ιC w - 2) - 7 := by
      rw [map_sub, map_neg, map_one]
      ring
    rw [e]
    exact nlt_sub (by rwa [norm_neg]) norm_seven_lt
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨w, hw, ?_, ?_⟩
    · simpa using n2
    · simpa using n4
  · refine ⟨-1 - w, by linear_combination hw, ?_, ?_⟩
    · simpa using n4
    · have e : ιC (-1 - (-1 - w)) = ιC w := by
        rw [show (-1 - (-1 - w) : ℤ_[7]) = w by ring]
      rw [e]
      simpa using n2

theorem cyc_small {c : ℕ} (hc : c = 2 ∨ c = 4) : ‖1 + (c : C7) + (c : C7) ^ 2‖ < 1 := by
  rcases hc with rfl | rfl
  · have e : 1 + ((2 : ℕ) : C7) + ((2 : ℕ) : C7) ^ 2 = 7 * 1 := by
      first
        | (push_cast; ring)
        | norm_num
    rw [e]
    exact seven_mul_lt 1 (le_of_eq norm_one)
  · have e : 1 + ((4 : ℕ) : C7) + ((4 : ℕ) : C7) ^ 2 = 7 * 3 := by
      first
        | (push_cast; ring)
        | norm_num
    rw [e]
    exact seven_mul_lt 3 (le_of_eq norm_three_C7)

/-- A point whose `X = x/(1 - x)` is congruent to `ω` lies in the disc of `ξ = ω/(1 + ω)`. -/
theorem near_xi {ω : ℤ_[7]} (hω : ω ^ 2 + ω + 1 = 0) {x X : C7} (hXx : X * (1 - x) = x)
    (u1X : ‖1 + X‖ = 1) (hX : ‖X - ιC ω‖ < 1) : ‖x - xiC ω‖ < 1 := by
  have h1X : 1 + X ≠ 0 := ne_zero_of_norm_one u1X
  have hinv : (1 + X) * (1 + X)⁻¹ = 1 := mul_inv_cancel₀ h1X
  have ex : x = X * (1 + X)⁻¹ := by
    linear_combination (-(1 + X)⁻¹) * hXx + (-x) * hinv
  have exi : xiC ω = ιC ω * -ιC ω := by
    rw [xiC, div_eq_iff (one_add_w_ne hω)]
    linear_combination (ιC ω) * w_rel hω
  have e : x - xiC ω = (X - ιC ω) * ((1 + X)⁻¹ * -ιC ω) := by
    rw [ex, exi]
    linear_combination (X * (1 + X)⁻¹) * w_rel hω - (ιC ω) ^ 2 * hinv
  rw [e, norm_mul, norm_mul, norm_inv, u1X, inv_one, norm_neg, norm_w hω, one_mul, mul_one]
  exact hX

/-! ## Solutions with unit letters -/

/-- A solution with unit letters, `X = x/(1 - x)`, `Y = y/(1 - y)`. -/
structure Sol (m : ℕ) (α β δ : ℤ) (x y X Y : C7) : Prop where
  hXx : X * (1 - x) = x
  hYy : Y * (1 - y) = y
  ux : ‖x‖ = 1
  u1x : ‖1 - x‖ = 1
  uy : ‖y‖ = 1
  u1y : ‖1 - y‖ = 1
  uX : ‖X‖ = 1
  uX1 : ‖1 + X‖ = 1
  uY : ‖Y‖ = 1
  uY1 : ‖1 + Y‖ = 1
  E1 : (1 - x) ^ m = x ^ α * y ^ β
  E2 : (1 - y) ^ m = x ^ β * y ^ δ

/-- **The exchange `S`.** -/
theorem sol_S {m : ℕ} {α β δ : ℤ} {x y X Y : C7} (S : Sol m α β δ x y X Y) :
    Sol m δ β α y x Y X := by
  refine ⟨S.hYy, S.hXx, S.uy, S.u1y, S.ux, S.u1x, S.uY, S.uY1, S.uX, S.uX1, ?_, ?_⟩
  · rw [S.E2, mul_comm]
  · rw [S.E1, mul_comm]

/-- The exponent `2α²m` of the move `T`. -/
theorem cast_mT (α : ℤ) (m : ℕ) : ((2 * (α * α).natAbs * m : ℕ) : ℤ) = α * (2 * α * m) := by
  rw [Nat.cast_mul, Nat.cast_mul, Int.natAbs_of_nonneg (mul_self_nonneg α)]
  first
    | (push_cast; ring)
    | push_cast

/-- **The move `T`**: `x ↦ 1/(1 - x)`, `X ↦ -1 - 1/X`, with the exponents multiplied by
`2α`. -/
theorem sol_T {m : ℕ} {α β δ : ℤ} {x y X Y : C7} (S : Sol m α β δ x y X Y) :
    Sol (2 * (α * α).natAbs * m) (2 * α * m * (α - m)) (-(2 * α * m * β))
      (2 * α * (α * δ - β ^ 2)) (1 - x)⁻¹ y (-1 - X⁻¹) Y := by
  have hp : (1 : C7) - x ≠ 0 := ne_zero_of_norm_one S.u1x
  have hq : x ≠ 0 := ne_zero_of_norm_one S.ux
  have hr : y ≠ 0 := ne_zero_of_norm_one S.uy
  have hX0 : X ≠ 0 := ne_zero_of_norm_one S.uX
  have hpJ : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ hp
  have hXI : X * X⁻¹ = 1 := mul_inv_cancel₀ hX0
  have e1x : 1 - (1 - x)⁻¹ = -(x * (1 - x)⁻¹) := by linear_combination -hpJ
  have nJ : ‖(1 - x)⁻¹‖ = 1 := by rw [norm_inv, S.u1x, inv_one]
  have nXI : ‖X⁻¹‖ = 1 := by rw [norm_inv, S.uX, inv_one]
  have key : x ^ α = (1 - x) ^ (m : ℤ) * y ^ (-β) := by
    rw [zpow_natCast, S.E1, zpow_neg, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero β hr), mul_one]
  have hev : Even (2 * (α * α).natAbs * m) := ⟨(α * α).natAbs * m, by ring⟩
  refine ⟨?_, S.hYy, nJ, ?_, S.uy, S.u1y, ?_, ?_, S.uY, S.uY1, ?_, ?_⟩
  · linear_combination (1 - x)⁻¹ * (1 - x) * hXI + (X⁻¹ + 1) * hpJ - (1 - x)⁻¹ * X⁻¹ * S.hXx
  · rw [e1x, norm_neg, norm_mul, S.ux, nJ, one_mul]
  · have e : -1 - X⁻¹ = -((1 + X) * X⁻¹) := by linear_combination hXI
    rw [e, norm_neg, norm_mul, S.uX1, nXI, one_mul]
  · have e : 1 + (-1 - X⁻¹) = -X⁻¹ := by ring
    rw [e, norm_neg, nXI]
  · rw [e1x, hev.neg_pow, ← zpow_natCast, cast_mT, mul_zpow, zpow_mul, key, mul_zpow,
      ← zpow_mul, ← zpow_mul, inv_zpow', inv_zpow', mul_right_comm, ← zpow_add₀ hp]
    congr 2 <;> ring
  · have hm2 : ((2 * (α * α).natAbs * m : ℕ) : ℤ) = (m : ℤ) * (2 * α * α) := by
      rw [cast_mT]
      ring
    rw [← zpow_natCast, hm2, zpow_mul, zpow_natCast, S.E2, mul_zpow, ← zpow_mul, ← zpow_mul,
      show β * (2 * α * α) = α * (2 * α * β) by ring, zpow_mul, key, mul_zpow, ← zpow_mul,
      ← zpow_mul, inv_zpow', mul_assoc, ← zpow_add₀ hr]
    congr 2 <;> ring

/-- **The determinant under `T`**: `D' · aX = -D`. -/
theorem T_det {a b d X Y : C7} (ha0 : a ≠ 0) (hX0 : X ≠ 0) :
    hessDet (1 - a⁻¹) (-(b * a⁻¹)) ((a * d - b ^ 2) * a⁻¹) (-1 - X⁻¹) Y * (a * X) =
      -hessDet a b d X Y := by
  have h1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
  have h4 : X * X⁻¹ = 1 := mul_inv_cancel₀ hX0
  unfold hessDet
  linear_combination (-X * (X⁻¹ * a * d - X⁻¹ * b ^ 2 + Y + a * a⁻¹ * d + d)) * h1 +
    (-Y * a - a * d + b ^ 2) * h4

theorem norm_T_det {a b d X Y : C7} (na : ‖a‖ = 1) (nX : ‖X‖ = 1) :
    ‖hessDet (1 - a⁻¹) (-(b * a⁻¹)) ((a * d - b ^ 2) * a⁻¹) (-1 - X⁻¹) Y‖ =
      ‖hessDet a b d X Y‖ := by
  have h := congrArg norm (T_det (b := b) (d := d) (Y := Y) (ne_zero_of_norm_one na)
    (ne_zero_of_norm_one nX))
  rw [norm_mul, norm_mul, na, nX, mul_one, mul_one, norm_neg] at h
  exact h

/-- The residues under `T`: `X ≡ c` gives `-1 - 1/X ≡ c` for `c² + c + 1 ≡ 0`. -/
theorem T_res {c : ℕ} (hc : c = 2 ∨ c = 4) {X : C7} (uX : ‖X‖ = 1) (hX : ‖X - (c : C7)‖ < 1) :
    ‖-1 - X⁻¹ - (c : C7)‖ < 1 := by
  have hX0 : X ≠ 0 := ne_zero_of_norm_one uX
  have hXI : X * X⁻¹ = 1 := mul_inv_cancel₀ hX0
  have e : -1 - X⁻¹ - (c : C7) =
      -(((1 + (c : C7)) * (X - c) + (1 + (c : C7) + (c : C7) ^ 2)) * X⁻¹) := by
    linear_combination (1 + (c : C7)) * hXI
  have i1c : ‖1 + (c : C7)‖ ≤ 1 := by
    have e2 : 1 + (c : C7) = ((1 + c : ℕ) : C7) := by
      first
        | norm_num
        | (push_cast; ring)
    rw [e2]
    exact norm_num_le _
  rw [e, norm_neg, norm_mul, norm_inv, uX, inv_one, mul_one]
  exact nlt_add2 (nle_mul_lt i1c hX) (cyc_small hc)

/-- The residues of the matrix under `T`, rows `(2, 2, 6) → (4, 6, 4)` and
`(2, 5, 6) → (4, 1, 4)`. -/
theorem T_mat {a b d : C7} {b0 bc : ℕ} (hbc : (b0 = 2 ∧ bc = 6) ∨ (b0 = 5 ∧ bc = 1))
    (ca : ‖a - ((2 : ℕ) : C7)‖ < 1) (cb : ‖b - (b0 : C7)‖ < 1)
    (cd : ‖d - ((6 : ℕ) : C7)‖ < 1) :
    ‖(1 - a⁻¹) - ((4 : ℕ) : C7)‖ < 1 ∧ ‖-(b * a⁻¹) - (bc : C7)‖ < 1 ∧
      ‖(a * d - b ^ 2) * a⁻¹ - ((4 : ℕ) : C7)‖ < 1 := by
  have na : ‖a‖ = 1 := norm_of_cong (by norm_num) ca
  have ha0 : a ≠ 0 := ne_zero_of_norm_one na
  have hai : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
  have nai : ‖a⁻¹‖ = 1 := by rw [norm_inv, na, inv_one]
  have ib : ‖b‖ ≤ 1 := by
    have e : b = (b0 : C7) + (b - b0) := by ring
    rw [e]
    exact nle_add2 (norm_num_le b0) cb.le
  simp only [Nat.cast_ofNat] at ca cd ⊢
  have i2 : ‖(2 : C7)‖ ≤ 1 := le_of_eq norm_two_C7
  have sa2 : ‖2 * (a - 2)‖ < 1 := nle_mul_lt i2 ca
  have sd2 : ‖2 * (d - 6)‖ < 1 := nle_mul_lt i2 cd
  have sad : ‖(a - 2) * (d - 6)‖ < 1 := nlt_mul_le ca cd.le
  refine ⟨?_, ?_, ?_⟩
  · have e : 1 - a⁻¹ - 4 = -((3 * (a - 2) + 7) * a⁻¹) := by linear_combination 3 * hai
    rw [e, norm_neg, norm_mul, nai, mul_one]
    exact nlt_add2 (nle_mul_lt (le_of_eq norm_three_C7) ca) norm_seven_lt
  · rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Nat.cast_ofNat] at cb ⊢
      have e : -(b * a⁻¹) - 6 = -(((b - 2) + 6 * (a - 2) + 7 * 2) * a⁻¹) := by
        linear_combination 6 * hai
      rw [e, norm_neg, norm_mul, nai, mul_one]
      exact nlt_add2 (nlt_add2 cb (nle_mul_lt (le_of_eq norm_six_C7) ca)) (seven_mul_lt 2 i2)
    · simp only [Nat.cast_ofNat, Nat.cast_one] at cb ⊢
      have e : -(b * a⁻¹) - 1 = -(((b - 5) + (a - 2) + 7) * a⁻¹) := by
        linear_combination hai
      rw [e, norm_neg, norm_mul, nai, mul_one]
      exact nlt_add2 (nlt_add2 cb ca) norm_seven_lt
  · rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Nat.cast_ofNat] at cb
      have ib2 : ‖b + 2‖ ≤ 1 := nle_add2 ib i2
      have e : (a * d - b ^ 2) * a⁻¹ - 4 =
          ((a - 2) * (d - 6) + 2 * (a - 2) + 2 * (d - 6) - (b - 2) * (b + 2)) * a⁻¹ := by
        linear_combination 4 * hai
      rw [e, norm_mul, nai, mul_one]
      exact nlt_sub (nlt_add2 (nlt_add2 sad sa2) sd2) (nlt_mul_le cb ib2)
    · simp only [Nat.cast_ofNat] at cb
      have i5 : ‖(5 : C7)‖ ≤ 1 := by simpa using norm_num_le 5
      have ib5 : ‖b + 5‖ ≤ 1 := nle_add2 ib i5
      have i3 : ‖(-3 : C7)‖ ≤ 1 := by rw [norm_neg]; exact le_of_eq norm_three_C7
      have e : (a * d - b ^ 2) * a⁻¹ - 4 =
          ((a - 2) * (d - 6) + 2 * (a - 2) + 2 * (d - 6) - (b - 5) * (b + 5) + 7 * (-3)) *
            a⁻¹ := by
        linear_combination 4 * hai
      rw [e, norm_mul, nai, mul_one]
      exact nlt_add2 (nlt_sub (nlt_add2 (nlt_add2 sad sa2) sd2) (nlt_mul_le cb ib5))
        (seven_mul_lt (-3) i3)

/-! ## The normal rows `(4, 6, 4)` and `(4, 1, 4)` -/

theorem bc_half {c bc : ℕ} (hc : (c = 2 ∧ bc = 6) ∨ (c = 4 ∧ bc = 1)) :
    ‖(bc : C7) - (c : C7) - 1 / 2‖ < 1 := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e : ((6 : ℕ) : C7) - ((2 : ℕ) : C7) - 1 / 2 = 7 / 2 := by
      first
        | (push_cast; ring)
        | norm_num
    rw [e]
    exact norm_half_seven
  · have e : ((1 : ℕ) : C7) - ((4 : ℕ) : C7) - 1 / 2 = -(7 / 2) := by
      first
        | (push_cast; ring)
        | norm_num
    rw [e, norm_neg]
    exact norm_half_seven

theorem norm_xiC {ω : ℤ_[7]} (hω : ω ^ 2 + ω + 1 = 0) : ‖xiC ω‖ = 1 := by
  rw [xiC_eq hω, norm_neg, norm_pow, norm_w hω, one_pow]

theorem xiC_cyc {ω : ℤ_[7]} (hω : ω ^ 2 + ω + 1 = 0) : xiC ω ^ 2 - xiC ω + 1 = 0 := by
  rw [xiC_eq hω]
  linear_combination (ιC ω ^ 2 - ιC ω + 1) * w_rel hω

/-- `ξ⁴ ξ' = -1` for `ξ = ω/(1 + ω)`, `ξ' = ω'/(1 + ω')`, `ω' = -1 - ω`. -/
theorem xiC_four_fold {ω : ℤ_[7]} (hω : ω ^ 2 + ω + 1 = 0) :
    xiC ω ^ 4 * xiC (-1 - ω) = -1 := by
  have hω' : (-1 - ω) ^ 2 + (-1 - ω) + 1 = 0 := by linear_combination hω
  rw [xiC_eq hω, xiC_eq hω', map_sub, map_neg, map_one]
  linear_combination
    (-(ιC ω) ^ 8 - (ιC ω) ^ 7 + (ιC ω) ^ 6 - (ιC ω) ^ 4 + (ιC ω) ^ 3 - ιC ω + 1) * w_rel hω

theorem disc_coord {z ξ : C7} (h0 : ξ ≠ 0) (h1 : ‖ξ‖ = 1) (h : ‖z - ξ‖ < 1) :
    ‖z / ξ - 1‖ < 1 := by
  have e : z / ξ - 1 = (z - ξ) / ξ := by rw [sub_div, div_self h0]
  rw [e, norm_div, h1, div_one]
  exact h

theorem disc_back {z ξ : C7} (h0 : ξ ≠ 0) : z = ξ * (1 + (z / ξ - 1)) := by
  rw [show (1 : C7) + (z / ξ - 1) = z / ξ by ring, mul_comm, div_mul_cancel₀ _ h0]

set_option maxHeartbeats 1000000 in
/-- **Theorem 23.4 at the rows `(4, 6, 4)` (`c = 2`) and `(4, 1, 4)` (`c = 4`).** Four
critical points over `(c, c)` with distinct `x` and a fold over `(c', c')`, none of them
cyclotomic, with `(∏ x) x_f = ±1`: some critical point is at least as deep as the fold. -/
theorem nd_normal {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) {a b d : C7}
    (qa : IsRat a) (qb : IsRat b) (qd : IsRat d) (ha : a * m = α) (hb : b * m = β)
    (hd : d * m = δ) {c cf bc : ℕ}
    (hc : (c = 2 ∧ cf = 4 ∧ bc = 6) ∨ (c = 4 ∧ cf = 2 ∧ bc = 1))
    (ca : ‖a - ((4 : ℕ) : C7)‖ < 1) (cb : ‖b - (bc : C7)‖ < 1)
    (cd : ‖d - ((4 : ℕ) : C7)‖ < 1)
    {x y X Y : Fin 4 → C7} {xf yf Xf Yf : C7}
    (hS : ∀ i, Sol m α β δ (x i) (y i) (X i) (Y i)) (hSf : Sol m α β δ xf yf Xf Yf)
    (rX : ∀ i, ‖X i - (c : C7)‖ < 1) (rY : ∀ i, ‖Y i - (c : C7)‖ < 1)
    (rXf : ‖Xf - (cf : C7)‖ < 1) (rYf : ‖Yf - (cf : C7)‖ < 1)
    (hinj : Function.Injective x) (hcyc : ∀ i, x i ^ 2 - x i + 1 ≠ 0)
    (hcycf : xf ^ 2 - xf + 1 ≠ 0) (hN : (∏ i, x i) * xf = 1 ∨ (∏ i, x i) * xf = -1) :
    ∃ i, ‖hessDet a b d Xf Yf‖ ≤ ‖hessDet a b d (X i) (Y i)‖ := by
  classical
  have hc' : (c = 2 ∧ cf = 4) ∨ (c = 4 ∧ cf = 2) := by
    rcases hc with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have hcb : (c = 2 ∧ bc = 6) ∨ (c = 4 ∧ bc = 1) := by
    rcases hc with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr ⟨h1, h3⟩
  have hbc7 : Nat.Coprime 7 bc := by
    rcases hc with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> norm_num
  obtain ⟨ω, hω, hωc, hωf⟩ := exists_omega hc'
  have hω' : (-1 - ω) ^ 2 + (-1 - ω) + 1 = 0 := by linear_combination hω
  -- the entries
  have na : ‖a‖ = 1 := norm_of_cong (by norm_num) ca
  have nb : ‖b‖ = 1 := norm_of_cong hbc7 cb
  have nd : ‖d‖ = 1 := norm_of_cong (by norm_num) cd
  have hb0 : b ≠ 0 := ne_zero_of_norm_one nb
  have hinv : b * b⁻¹ = 1 := mul_inv_cancel₀ hb0
  have nbi : ‖b⁻¹‖ = 1 := by rw [norm_inv, nb, inv_one]
  simp only [Nat.cast_ofNat] at ca cd
  -- the entries in `ℤ₇`
  obtain ⟨A, eA⟩ := exists_zp qa (le_of_eq na)
  obtain ⟨B, eB⟩ := exists_zp qb (le_of_eq nb)
  obtain ⟨D, eD⟩ := exists_zp qd (le_of_eq nd)
  obtain ⟨H, eH⟩ := exists_zp isRat_half (le_of_eq (by rw [norm_div, norm_one, norm_two_C7, div_one]))
  obtain ⟨e1, ee1⟩ := exists_zp qb.inv (le_of_eq nbi)
  have n2 : ‖-(a * b⁻¹)‖ ≤ 1 := le_of_eq (by rw [norm_neg, norm_mul, na, nbi, one_mul])
  obtain ⟨e2, ee2⟩ := exists_zp (isRat_neg (qa.mul qb.inv)) n2
  have n3 : ‖d * b⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_mul, nd, nbi, one_mul])
  obtain ⟨e3, ee3⟩ := exists_zp (qd.mul qb.inv) n3
  have n4 : ‖(b ^ 2 - a * d) * b⁻¹‖ ≤ 1 := by
    rw [norm_mul, nbi, mul_one]
    exact nle_sub2 (le_of_eq (by rw [norm_pow, nb, one_pow]))
      (le_of_eq (by rw [norm_mul, na, nd, one_mul]))
  obtain ⟨e4, ee4⟩ := exists_zp (((qb.pow 2).sub (qa.mul qd)).mul qb.inv) n4
  -- the relations in `ℤ₇`
  have hbC : ιC (β : ℤ_[7]) = b * m := by rw [map_intCast, ← hb]
  have haC : ιC (α : ℤ_[7]) = a * m := by rw [map_intCast, ← ha]
  have hdC : ιC (δ : ℤ_[7]) = d * m := by rw [map_intCast, ← hd]
  have hmC : ιC (m : ℤ_[7]) = m := map_natCast ιC m
  have r1 : B * e1 = 1 := by
    apply ιC_inj
    rw [map_mul, eB, ee1, map_one, hinv]
  have r2 : B * e2 = -A := by
    apply ιC_inj
    rw [map_mul, map_neg, eB, ee2, eA]
    linear_combination (-a) * hinv
  have r3 : B * e3 = D := by
    apply ιC_inj
    rw [map_mul, eB, ee3, eD]
    linear_combination d * hinv
  have r4 : B * e4 = B ^ 2 - A * D := by
    apply ιC_inj
    rw [map_mul, map_sub, map_pow, map_mul, eB, ee4, eA, eD]
    linear_combination (b ^ 2 - a * d) * hinv
  have q1 : (β : ℤ_[7]) * e1 = (m : ℤ_[7]) := by
    apply ιC_inj
    rw [map_mul, hbC, ee1, hmC]
    linear_combination (m : C7) * hinv
  have q2 : (β : ℤ_[7]) * e2 = -(α : ℤ_[7]) := by
    apply ιC_inj
    rw [map_mul, map_neg, hbC, ee2, haC]
    linear_combination (-(a * m)) * hinv
  have q3 : (m : ℤ_[7]) * e3 = (δ : ℤ_[7]) * e1 := by
    apply ιC_inj
    rw [map_mul, map_mul, hmC, ee3, hdC, ee1]
    ring
  have q4 : (m : ℤ_[7]) * e4 = (β : ℤ_[7]) + (δ : ℤ_[7]) * e2 := by
    apply ιC_inj
    rw [map_mul, map_add, map_mul, hmC, ee4, hbC, hdC, ee2]
    linear_combination ((m : C7) * b) * hinv
  have hβC : ‖(β : C7)‖ = 1 := by
    rw [← hb, norm_mul, nb, C7.norm_natCast_eq_one hm, one_mul]
  -- the deviations from `A* = (1/2, 1/2 + ω, 1/2)`
  have s1 : ‖a - 1 / 2‖ ≤ 7⁻¹ := by
    have hlt : ‖a - 1 / 2‖ < 1 := by
      have e : a - 1 / 2 = (a - 4) + 7 / 2 := by ring
      rw [e]
      exact nlt_add2 ca norm_half_seven
    exact (NahmDR.Pair23.rat_seventh (qa.sub isRat_half) hlt).trans (le_of_eq (one_div 7))
  have s3 : ‖d - 1 / 2‖ ≤ 7⁻¹ := by
    have hlt : ‖d - 1 / 2‖ < 1 := by
      have e : d - 1 / 2 = (d - 4) + 7 / 2 := by ring
      rw [e]
      exact nlt_add2 cd norm_half_seven
    exact (NahmDR.Pair23.rat_seventh (qd.sub isRat_half) hlt).trans (le_of_eq (one_div 7))
  have s2 : ‖b - 1 / 2 - ιC ω‖ ≤ 7⁻¹ := by
    have hlt : ‖b - 1 / 2 - ιC ω‖ < 1 := by
      have e : b - 1 / 2 - ιC ω = (b - bc) - (ιC ω - c) + ((bc : C7) - c - 1 / 2) := by ring
      rw [e]
      exact nlt_add2 (nlt_sub cb hωc) (bc_half hcb)
    have e2 : b - 1 / 2 - ιC ω = ιC (B - H - ω) := by rw [map_sub, map_sub, eB, eH]
    rw [e2, norm_ιC] at hlt ⊢
    exact seventh_zp hlt
  have M0 : MatData ω A B D e1 e2 e3 e4 (a - 1 / 2) (b - 1 / 2 - ιC ω) (d - 1 / 2)
      (max (max ‖a - 1 / 2‖ ‖b - 1 / 2 - ιC ω‖) ‖d - 1 / 2‖) := by
    refine ⟨hω, ?_, ?_, ?_, r1, r2, r3, r4, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eA]; ring
    · rw [eB]; ring
    · rw [eD]; ring
    · exact (norm_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact max_le (max_le s1 s2) s3
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact le_max_right _ _
  -- the points in the discs of `ξ` and `ξ'`
  have nξ := norm_xiC hω
  have nξf := norm_xiC hω'
  have hξ0 : xiC ω ≠ 0 := ne_zero_of_norm_one nξ
  have hξf0 : xiC (-1 - ω) ≠ 0 := ne_zero_of_norm_one nξf
  have posx : ∀ i, ‖x i - xiC ω‖ < 1 := fun i =>
    near_xi hω (hS i).hXx (hS i).uX1 (csub_near (rX i) hωc)
  have posy : ∀ i, ‖y i - xiC ω‖ < 1 := fun i =>
    near_xi hω (hS i).hYy (hS i).uY1 (csub_near (rY i) hωc)
  have posxf : ‖xf - xiC (-1 - ω)‖ < 1 := near_xi hω' hSf.hXx hSf.uX1 (csub_near rXf hωf)
  have posyf : ‖yf - xiC (-1 - ω)‖ < 1 := near_xi hω' hSf.hYy hSf.uY1 (csub_near rYf hωf)
  obtain ⟨u, hu_def⟩ : ∃ u : Fin 4 → O7, ∀ i, (u i : C7) = x i / xiC ω - 1 :=
    ⟨fun i => ⟨x i / xiC ω - 1, (disc_coord hξ0 nξ (posx i)).le⟩, fun i => rfl⟩
  have hu : ∀ i, ‖(u i : C7)‖ < 1 := fun i => by
    rw [hu_def]
    exact disc_coord hξ0 nξ (posx i)
  have hinj' : Function.Injective u := by
    intro i j h
    have e := congrArg (fun z : O7 => (z : C7)) h
    simp only [hu_def] at e
    have e2 : x i / xiC ω = x j / xiC ω := by linear_combination e
    exact hinj ((div_left_inj' hξ0).mp e2)
  have hu0 : ∀ i, (u i : C7) ≠ 0 := by
    intro i h0
    rw [hu_def] at h0
    have e : x i = xiC ω := (div_eq_one_iff_eq hξ0).mp (by linear_combination h0)
    exact hcyc i (by rw [e]; exact xiC_cyc hω)
  obtain ⟨uf, huf_def⟩ : ∃ uf : O7, (uf : C7) = xf / xiC (-1 - ω) - 1 :=
    ⟨⟨xf / xiC (-1 - ω) - 1, (disc_coord hξf0 nξf posxf).le⟩, rfl⟩
  have huf : ‖(uf : C7)‖ < 1 := by
    rw [huf_def]
    exact disc_coord hξf0 nξf posxf
  have huf0 : (uf : C7) ≠ 0 := by
    intro h0
    rw [huf_def] at h0
    have e : xf = xiC (-1 - ω) := (div_eq_one_iff_eq hξf0).mp (by linear_combination h0)
    exact hcycf (by rw [e]; exact xiC_cyc hω')
  -- the norm is `-1`
  have hprod : ‖(∏ i, x i) * xf - xiC ω ^ 4 * xiC (-1 - ω)‖ < 1 := by
    rw [Fin.prod_univ_four]
    have i1 : ‖xiC ω‖ ≤ 1 := le_of_eq nξ
    have p1 := cmul_near (posx 0) (posx 1) (le_of_eq (hS 1).ux) i1
    have p2 := cmul_near p1 (posx 2) (le_of_eq (hS 2).ux) (le_of_eq (by simp [nξ]))
    have p3 := cmul_near p2 (posx 3) (le_of_eq (hS 3).ux) (le_of_eq (by simp [nξ]))
    have p4 := cmul_near p3 posxf (le_of_eq hSf.ux) (le_of_eq (by simp [nξ]))
    have e : xiC ω * xiC ω * xiC ω * xiC ω * xiC (-1 - ω) = xiC ω ^ 4 * xiC (-1 - ω) := by
      ring
    rw [e] at p4
    exact p4
  have hN' : (∏ i, x i) * xf = -1 := by
    rcases hN with h | h
    · exfalso
      rw [h, xiC_four_fold hω] at hprod
      have e : (1 : C7) - -1 = 2 := by ring
      rw [e, norm_two_C7] at hprod
      exact lt_irrefl _ hprod
    · exact h
  -- Theorem 23.4
  obtain ⟨i, hi⟩ := norm_depth (v := fun i => y i / xiC ω - 1) (x := x) (y := y)
    (vf := yf / xiC (-1 - ω) - 1) (xf := xf) (yf := yf) M0 hm hβC q1 q2 q3 q4 hu hinj' hu0
    (fun i => disc_coord hξ0 nξ (posy i)) (fun i => by rw [hu_def]; exact disc_back hξ0)
    (fun i => disc_back hξ0) (fun i => (hS i).E1) (fun i => (hS i).E2) huf huf0
    (disc_coord hξf0 nξf posyf) (by rw [huf_def]; exact disc_back hξf0) (disc_back hξf0)
    hSf.E1 hSf.E2 hN'
  refine ⟨i, ?_⟩
  rw [eA, eB, eD, ← X_eq hSf.hXx hSf.u1x, ← X_eq hSf.hYy hSf.u1y,
    ← X_eq (hS i).hXx (hS i).u1x, ← X_eq (hS i).hYy (hS i).u1y] at hi
  exact hi

/-! ## The rows `(2, 2, 6)` and `(2, 5, 6)`: the move `T` -/

theorem cyc_T {z : C7} (h1 : ‖1 - z‖ = 1) (hz : z ^ 2 - z + 1 ≠ 0) :
    ((1 - z)⁻¹) ^ 2 - (1 - z)⁻¹ + 1 ≠ 0 := by
  intro h
  have hp : (1 - z) * (1 - z)⁻¹ = 1 := mul_inv_cancel₀ (ne_zero_of_norm_one h1)
  apply hz
  linear_combination (1 - z) ^ 2 * h - (z + (1 - z) * (1 - z)⁻¹) * hp

theorem cast_mT_C (α : ℤ) (m : ℕ) :
    ((2 * (α * α).natAbs * m : ℕ) : C7) = (α : C7) * (2 * α * m) := by
  have e : ((2 * (α * α).natAbs * m : ℕ) : C7) =
      (((2 * (α * α).natAbs * m : ℕ) : ℤ) : C7) := (Int.cast_natCast _).symm
  rw [e, cast_mT]
  first
    | (push_cast; ring)
    | push_cast

set_option maxHeartbeats 1000000 in
/-- **Theorem 23.4 at the rows `(2, 2, 6)` (`c = 2`) and `(2, 5, 6)` (`c = 4`)**, by the move
`T` to `(4, 6, 4)` and `(4, 1, 4)`. -/
theorem nd_T {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) {a b d : C7}
    (qa : IsRat a) (qb : IsRat b) (qd : IsRat d) (ha : a * m = α) (hb : b * m = β)
    (hd : d * m = δ) {c cf b0 bc : ℕ}
    (hc : (c = 2 ∧ cf = 4 ∧ b0 = 2 ∧ bc = 6) ∨ (c = 4 ∧ cf = 2 ∧ b0 = 5 ∧ bc = 1))
    (ca : ‖a - ((2 : ℕ) : C7)‖ < 1) (cb : ‖b - (b0 : C7)‖ < 1)
    (cd : ‖d - ((6 : ℕ) : C7)‖ < 1)
    {x y X Y : Fin 4 → C7} {xf yf Xf Yf : C7}
    (hS : ∀ i, Sol m α β δ (x i) (y i) (X i) (Y i)) (hSf : Sol m α β δ xf yf Xf Yf)
    (rX : ∀ i, ‖X i - (c : C7)‖ < 1) (rY : ∀ i, ‖Y i - (c : C7)‖ < 1)
    (rXf : ‖Xf - (cf : C7)‖ < 1) (rYf : ‖Yf - (cf : C7)‖ < 1)
    (hinj : Function.Injective x) (hcyc : ∀ i, x i ^ 2 - x i + 1 ≠ 0)
    (hcycf : xf ^ 2 - xf + 1 ≠ 0)
    (hN : (∏ i, (1 - x i)) * (1 - xf) = 1 ∨ (∏ i, (1 - x i)) * (1 - xf) = -1) :
    ∃ i, ‖hessDet a b d Xf Yf‖ ≤ ‖hessDet a b d (X i) (Y i)‖ := by
  classical
  have na : ‖a‖ = 1 := norm_of_cong (by norm_num) ca
  have ha0 : a ≠ 0 := ne_zero_of_norm_one na
  have hai : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
  have hbc : (b0 = 2 ∧ bc = 6) ∨ (b0 = 5 ∧ bc = 1) := by
    rcases hc with ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩
    · exact Or.inl ⟨h3, h4⟩
    · exact Or.inr ⟨h3, h4⟩
  have hc' : (c = 2 ∧ cf = 4 ∧ bc = 6) ∨ (c = 4 ∧ cf = 2 ∧ bc = 1) := by
    rcases hc with ⟨h1, h2, -, h4⟩ | ⟨h1, h2, -, h4⟩
    · exact Or.inl ⟨h1, h2, h4⟩
    · exact Or.inr ⟨h1, h2, h4⟩
  have hc2 : c = 2 ∨ c = 4 := by
    rcases hc with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hcf2 : cf = 2 ∨ cf = 4 := by
    rcases hc with ⟨-, h2, -⟩ | ⟨-, h2, -⟩
    · exact Or.inr h2
    · exact Or.inl h2
  obtain ⟨ca', cb', cd'⟩ := T_mat hbc ca cb cd
  -- the exponents of the moved equations
  have hα : ‖(α : C7)‖ = 1 := by rw [← ha, norm_mul, na, C7.norm_natCast_eq_one hm, one_mul]
  have hm' : Nat.Coprime 7 (2 * (α * α).natAbs * m) := by
    apply coprime_of_norm_nat
    rw [cast_mT_C, norm_mul, norm_mul, norm_mul, hα, norm_two_C7, C7.norm_natCast_eq_one hm]
    norm_num
  have qa' : IsRat (1 - a⁻¹) := isRat_one.sub qa.inv
  have qb' : IsRat (-(b * a⁻¹)) := isRat_neg (qb.mul qa.inv)
  have qd' : IsRat ((a * d - b ^ 2) * a⁻¹) := ((qa.mul qd).sub (qb.pow 2)).mul qa.inv
  have ha' : (1 - a⁻¹) * ((2 * (α * α).natAbs * m : ℕ) : C7) =
      ((2 * α * m * (α - m) : ℤ) : C7) := by
    rw [cast_mT_C]
    push_cast
    rw [← ha]
    linear_combination (-2 * a * (m : C7) ^ 3) * hai
  have hb' : -(b * a⁻¹) * ((2 * (α * α).natAbs * m : ℕ) : C7) =
      ((-(2 * α * m * β) : ℤ) : C7) := by
    rw [cast_mT_C]
    push_cast
    rw [← ha, ← hb]
    linear_combination (-2 * a * b * (m : C7) ^ 3) * hai
  have hd' : (a * d - b ^ 2) * a⁻¹ * ((2 * (α * α).natAbs * m : ℕ) : C7) =
      ((2 * α * (α * δ - β ^ 2) : ℤ) : C7) := by
    rw [cast_mT_C]
    push_cast
    rw [← ha, ← hb, ← hd]
    linear_combination (2 * a * (m : C7) ^ 3 * (a * d - b ^ 2)) * hai
  -- the moved points
  have hS' : ∀ i, Sol (2 * (α * α).natAbs * m) (2 * α * m * (α - m)) (-(2 * α * m * β))
      (2 * α * (α * δ - β ^ 2)) ((1 - x i)⁻¹) (y i) (-1 - (X i)⁻¹) (Y i) :=
    fun i => sol_T (hS i)
  have hSf' := sol_T hSf
  have rX' : ∀ i, ‖(-1 - (X i)⁻¹) - (c : C7)‖ < 1 := fun i => T_res hc2 (hS i).uX (rX i)
  have rXf' : ‖(-1 - Xf⁻¹) - (cf : C7)‖ < 1 := T_res hcf2 hSf.uX rXf
  have hinj' : Function.Injective (fun i => (1 - x i)⁻¹) := by
    intro i j h
    have e : (1 - x i)⁻¹ = (1 - x j)⁻¹ := h
    exact hinj (sub_right_injective (inv_injective e))
  have hN' : (∏ i, (1 - x i)⁻¹) * (1 - xf)⁻¹ = 1 ∨
      (∏ i, (1 - x i)⁻¹) * (1 - xf)⁻¹ = -1 := by
    rw [Finset.prod_inv_distrib, ← mul_inv]
    rcases hN with h | h
    · left
      rw [h, inv_one]
    · right
      rw [h, inv_neg, inv_one]
  obtain ⟨i, hi⟩ := nd_normal (x := fun i => (1 - x i)⁻¹) (y := y)
    (X := fun i => -1 - (X i)⁻¹) (Y := Y) (xf := (1 - xf)⁻¹) (yf := yf) (Xf := -1 - Xf⁻¹)
    (Yf := Yf) hm' qa' qb' qd' ha' hb' hd' hc' ca' cb' cd' hS' hSf' rX' rY rXf' rYf hinj'
    (fun i => cyc_T (hS i).u1x (hcyc i)) (cyc_T hSf.u1x hcycf) hN'
  have hi' : ‖hessDet (1 - a⁻¹) (-(b * a⁻¹)) ((a * d - b ^ 2) * a⁻¹) (-1 - Xf⁻¹) Yf‖ ≤
      ‖hessDet (1 - a⁻¹) (-(b * a⁻¹)) ((a * d - b ^ 2) * a⁻¹) (-1 - (X i)⁻¹) (Y i)‖ := hi
  rw [norm_T_det na hSf.uX, norm_T_det na (hS i).uX] at hi'
  exact ⟨i, hi'⟩

/-! ## The rows `(6, 2, 2)` and `(6, 5, 2)`: the exchange `S` -/

set_option maxHeartbeats 1000000 in
/-- **Theorem 23.4 at the rows `(6, 2, 2)` and `(6, 5, 2)`**, by the exchange `S` to
`(2, 2, 6)` and `(2, 5, 6)`. -/
theorem nd_S {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) {a b d : C7}
    (qa : IsRat a) (qb : IsRat b) (qd : IsRat d) (ha : a * m = α) (hb : b * m = β)
    (hd : d * m = δ) {c cf b0 bc : ℕ}
    (hc : (c = 2 ∧ cf = 4 ∧ b0 = 2 ∧ bc = 6) ∨ (c = 4 ∧ cf = 2 ∧ b0 = 5 ∧ bc = 1))
    (ca : ‖a - ((6 : ℕ) : C7)‖ < 1) (cb : ‖b - (b0 : C7)‖ < 1)
    (cd : ‖d - ((2 : ℕ) : C7)‖ < 1)
    {x y X Y : Fin 4 → C7} {xf yf Xf Yf : C7}
    (hS : ∀ i, Sol m α β δ (x i) (y i) (X i) (Y i)) (hSf : Sol m α β δ xf yf Xf Yf)
    (rX : ∀ i, ‖X i - (c : C7)‖ < 1) (rY : ∀ i, ‖Y i - (c : C7)‖ < 1)
    (rXf : ‖Xf - (cf : C7)‖ < 1) (rYf : ‖Yf - (cf : C7)‖ < 1)
    (hinj : Function.Injective y) (hcyc : ∀ i, y i ^ 2 - y i + 1 ≠ 0)
    (hcycf : yf ^ 2 - yf + 1 ≠ 0)
    (hN : (∏ i, (1 - y i)) * (1 - yf) = 1 ∨ (∏ i, (1 - y i)) * (1 - yf) = -1) :
    ∃ i, ‖hessDet a b d Xf Yf‖ ≤ ‖hessDet a b d (X i) (Y i)‖ := by
  obtain ⟨i, hi⟩ := nd_T (x := y) (y := x) (X := Y) (Y := X) (xf := yf) (yf := xf) (Xf := Yf)
    (Yf := Xf) hm qd qb qa hd hb ha hc cd cb ca (fun i => sol_S (hS i)) (sol_S hSf) rY rX
    rYf rXf hinj hcyc hcycf hN
  have e : ∀ X Y : C7, hessDet d b a Y X = hessDet a b d X Y := fun X Y => by
    unfold hessDet
    ring
  rw [e, e] at hi
  exact ⟨i, hi⟩

/-! ## The six rows -/

/-- The critical and fold residue pairs `(c, c)`, `(c', c')` of the six rows: `c = 2` for
`b ∈ {2, 6}` and `c = 4` for `b ∈ {1, 5}`. -/
def cyc6 (b0 : ℕ) : ℕ × ℕ := if b0 = 2 ∨ b0 = 6 then (2, 4) else (4, 2)

set_option maxHeartbeats 1000000 in
/-- **Theorem 23.4 for the six rows** (`Cap23.six23`). -/
theorem depth_compare {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) {a b d : C7}
    (qa : IsRat a) (qb : IsRat b) (qd : IsRat d) (ha : a * m = α) (hb : b * m = β)
    (hd : d * m = δ) {a0 b0 d0 : ℕ} (ca : ‖a - (a0 : C7)‖ < 1) (cb : ‖b - (b0 : C7)‖ < 1)
    (cd : ‖d - (d0 : C7)‖ < 1) (hrow : (a0, b0, d0) ∈ Cap23.six23)
    {x y X Y : Fin 4 → C7} {xf yf Xf Yf : C7}
    (hS : ∀ i, Sol m α β δ (x i) (y i) (X i) (Y i)) (hSf : Sol m α β δ xf yf Xf Yf)
    (rX : ∀ i, ‖X i - ((cyc6 b0).1 : C7)‖ < 1) (rY : ∀ i, ‖Y i - ((cyc6 b0).1 : C7)‖ < 1)
    (rXf : ‖Xf - ((cyc6 b0).2 : C7)‖ < 1) (rYf : ‖Yf - ((cyc6 b0).2 : C7)‖ < 1)
    (hinjx : Function.Injective x) (hinjy : Function.Injective y)
    (hcx : ∀ i, x i ^ 2 - x i + 1 ≠ 0) (hcy : ∀ i, y i ^ 2 - y i + 1 ≠ 0)
    (hcxf : xf ^ 2 - xf + 1 ≠ 0) (hcyf : yf ^ 2 - yf + 1 ≠ 0)
    (nx : (∏ i, x i) * xf = 1 ∨ (∏ i, x i) * xf = -1)
    (n1x : (∏ i, (1 - x i)) * (1 - xf) = 1 ∨ (∏ i, (1 - x i)) * (1 - xf) = -1)
    (n1y : (∏ i, (1 - y i)) * (1 - yf) = 1 ∨ (∏ i, (1 - y i)) * (1 - yf) = -1) :
    ∃ i, ‖hessDet a b d Xf Yf‖ ≤ ‖hessDet a b d (X i) (Y i)‖ := by
  simp only [Cap23.six23, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hrow
  rcases hrow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- `(2, 2, 6)`
    exact nd_T (c := 2) (cf := 4) (b0 := 2) (bc := 6) hm qa qb qd ha hb hd
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) ca cb cd hS hSf rX rY rXf rYf hinjx hcx hcxf n1x
  · -- `(2, 5, 6)`
    exact nd_T (c := 4) (cf := 2) (b0 := 5) (bc := 1) hm qa qb qd ha hb hd
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩) ca cb cd hS hSf rX rY rXf rYf hinjx hcx hcxf n1x
  · -- `(4, 1, 4)`
    exact nd_normal (c := 4) (cf := 2) (bc := 1) hm qa qb qd ha hb hd (Or.inr ⟨rfl, rfl, rfl⟩)
      ca cb cd hS hSf rX rY rXf rYf hinjx hcx hcxf nx
  · -- `(4, 6, 4)`
    exact nd_normal (c := 2) (cf := 4) (bc := 6) hm qa qb qd ha hb hd (Or.inl ⟨rfl, rfl, rfl⟩)
      ca cb cd hS hSf rX rY rXf rYf hinjx hcx hcxf nx
  · -- `(6, 2, 2)`
    exact nd_S (c := 2) (cf := 4) (b0 := 2) (bc := 6) hm qa qb qd ha hb hd
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) ca cb cd hS hSf rX rY rXf rYf hinjy hcy hcyf n1y
  · -- `(6, 5, 2)`
    exact nd_S (c := 4) (cf := 2) (b0 := 5) (bc := 1) hm qa qb qd ha hb hd
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩) ca cb cd hS hSf rX rY rXf rYf hinjy hcy hcyf n1y

end NahmDR.Ndc23
