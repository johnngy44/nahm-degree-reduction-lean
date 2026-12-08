import NahmDR.Seg24Approx
import NahmDR.Seg24Data
import NahmDR.Thm241

/-!
# Section 24.6: a deep point that is not soft has `F ≡ 0`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.6:
"Theorem 24.1 supplies `F(H) = 0` when `v(Z) > 0` and `v(D) > k`. For `v(Z) = 0`, the following
support calculation gives the same conclusion. … If `F(H) ≠ 0`, both singleton initial forms are
nonzero. On the joining face the normalized equations have numerators
`8R³ + 24R² + 30R + 15`, `144R⁴ + 768R³ + 1800R² + 2160R + 1105`. Their gcd modulo seven is one.
Thus the non-soft deep branch also requires `F(H) = 0`, uniformly in the three depths."

**Statement (`nonsoft_deep`).** In the chart of Theorem 24.1 (`‖a‖, ‖b - 1‖, ‖d‖ ≤ u < 1`,
`h, V` units, `X = h - a`, `Y = (b² + D)/h - d`, `bπB = Z + hV`, `πC = V`, `0 < ‖π‖ < 1`), let
`Z` be a unit and `0 < ‖D‖ < u`. If `Ψ₂ = Ψ₃ = 0`, then `‖F‖ < u`.

**Proof.** Put `m = max(‖D‖/u, ‖π‖) < 1`. The generators of `Seg24Defs.gensD j` have size at
most `ρⱼ = max(u^{2j} m^{j+2}, u^{2j+1} m^{j+1}) < u^{2j} m^{j+1}` (`gen_le`, `rho_lt`), so the
segment forms are at most `ρⱼ` (`seg_bound`, from `Seg24Approx.approx_TS` and
`Seg24Data.deepChk_two`, `deepChk_three`). With `x = Fπ`, `y = hZD`,

  `48 · (segment of P₂) = F · N₂(x, y)`,  `1152 · (segment of P₃) = F² · N₃(x, y)`,

`N₂ = 15x³ + 30x²y + 24xy² + 8y³`, `N₃ = 1105x⁴ + 2160x³y + 1800x²y² + 768xy³ + 144y⁴`.
If `‖F‖ = u`, then `r = max(‖x‖, ‖y‖) = um` and `‖N₂‖ < r³`, `‖N₃‖ < r⁴`. This is impossible
(`no_common`): if `‖x‖ = r`, the identity `x⁴ = 4y N₂ + 6 N₃ - 7E` with an integral form `E`
gives `‖x‖⁴ < r⁴`; if `‖x‖ < ‖y‖ = r`, the term `8y³` dominates `N₂`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ

open NahmDR.Soft24

namespace NahmDR.Seg24

/-! ## Sizes -/

/-- The size of a monomial `u^n δ^l ϖ^t` with `δ = u m₁`, `m₁, ϖ ≤ m ≤ 1`. -/
theorem gen_le {u m m1 δ ϖ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hm0 : 0 ≤ m1) (h1m : m1 ≤ m)
    (hϖ0 : 0 ≤ ϖ) (hϖm : ϖ ≤ m) (hm1 : m ≤ 1) (hδ : δ = u * m1) {N s n l t : ℕ}
    (hN : N ≤ n + l) (hs : s ≤ l + t) : u ^ n * δ ^ l * ϖ ^ t ≤ u ^ N * m ^ s := by
  have hm0' : 0 ≤ m := hm0.trans h1m
  have e1 : u ^ n * δ ^ l = u ^ (n + l) * m1 ^ l := by
    rw [hδ, mul_pow, pow_add]
    ring
  have a1 : u ^ (n + l) ≤ u ^ N := pow_le_pow_of_le_one hu0 hu1 hN
  have a2 : m1 ^ l ≤ m ^ l := pow_le_pow_left₀ hm0 h1m l
  have a3 : ϖ ^ t ≤ m ^ t := pow_le_pow_left₀ hϖ0 hϖm t
  have a4 : m ^ (l + t) ≤ m ^ s := pow_le_pow_of_le_one hm0' hm1 hs
  have b1 : u ^ (n + l) * m1 ^ l ≤ u ^ N * m ^ l :=
    mul_le_mul a1 a2 (pow_nonneg hm0 l) (pow_nonneg hu0 N)
  have b2 : u ^ (n + l) * m1 ^ l * ϖ ^ t ≤ u ^ N * m ^ l * m ^ t :=
    mul_le_mul b1 a3 (pow_nonneg hϖ0 t) (mul_nonneg (pow_nonneg hu0 N) (pow_nonneg hm0' l))
  have e2 : u ^ N * m ^ l * m ^ t = u ^ N * m ^ (l + t) := by
    rw [pow_add]
    ring
  rw [e1]
  exact (b2.trans (le_of_eq e2)).trans (mul_le_mul_of_nonneg_left a4 (pow_nonneg hu0 N))

/-- The bound of the generators is below the segment. -/
theorem rho_lt {u m : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hm0 : 0 < m) (hm1 : m < 1) (N s : ℕ) :
    max (u ^ N * m ^ (s + 1)) (u ^ (N + 1) * m ^ s) < u ^ N * m ^ s := by
  have hp : 0 < u ^ N * m ^ s := mul_pos (pow_pos hu0 N) (pow_pos hm0 s)
  refine max_lt ?_ ?_
  · have e : u ^ N * m ^ (s + 1) = u ^ N * m ^ s * m := by
      rw [pow_succ]
      ring
    rw [e]
    exact mul_lt_of_lt_one_right hp hm1
  · have e : u ^ (N + 1) * m ^ s = u ^ N * m ^ s * u := by
      rw [pow_succ]
      ring
    rw [e]
    exact mul_lt_of_lt_one_right hp hu1

/-! ## The two normalized equations have no common zero -/

theorem mono_le {x y : C7} {r : ℝ} (hr : 0 ≤ r) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) {c : C7}
    (hc : ‖c‖ ≤ 1) (i k : ℕ) : ‖c * x ^ i * y ^ k‖ ≤ r ^ (i + k) := by
  rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_add]
  have h1 : ‖x‖ ^ i ≤ r ^ i := pow_le_pow_left₀ (norm_nonneg _) hx i
  have h2 : ‖y‖ ^ k ≤ r ^ k := pow_le_pow_left₀ (norm_nonneg _) hy k
  have h3 : ‖c‖ * ‖x‖ ^ i ≤ 1 * r ^ i :=
    mul_le_mul hc h1 (pow_nonneg (norm_nonneg _) i) zero_le_one
  rw [one_mul] at h3
  exact mul_le_mul h3 h2 (pow_nonneg (norm_nonneg _) k) (pow_nonneg hr i)

theorem slt_le {x y : C7} {a b : ℝ} (ha : 0 < a) (hx : ‖x‖ ≤ a) (hy : ‖y‖ < b) :
    ‖x * y‖ < a * b := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx (norm_nonneg y))
    (mul_lt_mul_of_pos_left hy ha)

theorem slt_lt {x y : C7} {a b : ℝ} (hb : 0 < b) (hx : ‖x‖ < a) (hy : ‖y‖ ≤ b) :
    ‖x * y‖ < a * b := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy (norm_nonneg x))
    (mul_lt_mul_of_pos_right hx hb)

set_option maxHeartbeats 1000000 in
/-- **The normalized equations of `P₂` and `P₃` have no common zero modulo `7`.** With
`r = max(‖x‖, ‖y‖) > 0`, the forms `N₂(x, y)` and `N₃(x, y)` cannot both be below `r³`, `r⁴`. -/
theorem no_common {x y : C7} {r : ℝ} (hr : 0 < r) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (hmax : ‖x‖ = r ∨ ‖y‖ = r)
    (h2 : ‖15 * x ^ 3 + 30 * x ^ 2 * y + 24 * x * y ^ 2 + 8 * y ^ 3‖ < r ^ 3)
    (h3 : ‖1105 * x ^ 4 + 2160 * x ^ 3 * y + 1800 * x ^ 2 * y ^ 2 + 768 * x * y ^ 3 +
      144 * y ^ 4‖ < r ^ 4) : False := by
  have n4 : ‖(4 : C7)‖ ≤ 1 := by simpa using FlatExtra.norm_nat_le 4
  have n6 : ‖(6 : C7)‖ ≤ 1 := by simpa using FlatExtra.norm_nat_le 6
  have n7 : ‖(7 : C7)‖ ≤ 7⁻¹ := by
    have h := FlatExtra.norm_seven_mul_le 1 (le_of_eq norm_one)
    rw [mul_one] at h
    exact h
  by_cases hc : ‖x‖ = r
  · -- `x⁴ = 4y N₂ + 6 N₃ - 7E`
    have c0 : ‖(947 : C7)‖ ≤ 1 := by simpa using FlatExtra.norm_nat_le 947
    have c1 : ‖(1860 : C7)‖ ≤ 1 := by simpa using FlatExtra.norm_nat_le 1860
    have c2 : ‖(1560 : C7)‖ ≤ 1 := by simpa using FlatExtra.norm_nat_le 1560
    have c3 : ‖(672 : C7)‖ ≤ 1 := by simpa using FlatExtra.norm_nat_le 672
    have c4 : ‖(128 : C7)‖ ≤ 1 := by simpa using FlatExtra.norm_nat_le 128
    have t0 : ‖(947 : C7) * x ^ 4 * y ^ 0‖ ≤ r ^ 4 := mono_le hr.le hx hy c0 4 0
    have t1 : ‖(1860 : C7) * x ^ 3 * y ^ 1‖ ≤ r ^ 4 := mono_le hr.le hx hy c1 3 1
    have t2 : ‖(1560 : C7) * x ^ 2 * y ^ 2‖ ≤ r ^ 4 := mono_le hr.le hx hy c2 2 2
    have t3 : ‖(672 : C7) * x ^ 1 * y ^ 3‖ ≤ r ^ 4 := mono_le hr.le hx hy c3 1 3
    have t4 : ‖(128 : C7) * x ^ 0 * y ^ 4‖ ≤ r ^ 4 := mono_le hr.le hx hy c4 0 4
    have hE := FlatExtra.nle_add (FlatExtra.nle_add (FlatExtra.nle_add (FlatExtra.nle_add t0 t1)
      t2) t3) t4
    have b3 : ‖(7 : C7) * ((947 : C7) * x ^ 4 * y ^ 0 + (1860 : C7) * x ^ 3 * y ^ 1 +
        (1560 : C7) * x ^ 2 * y ^ 2 + (672 : C7) * x ^ 1 * y ^ 3 +
        (128 : C7) * x ^ 0 * y ^ 4)‖ < r ^ 4 := by
      rw [norm_mul]
      have h1 := mul_le_mul n7 hE (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 7⁻¹)
      have h2' : (7 : ℝ)⁻¹ * r ^ 4 < 1 * r ^ 4 :=
        mul_lt_mul_of_pos_right (by norm_num) (pow_pos hr 4)
      rw [one_mul] at h2'
      exact lt_of_le_of_lt h1 h2'
    have b1 : ‖(4 * y) * (15 * x ^ 3 + 30 * x ^ 2 * y + 24 * x * y ^ 2 + 8 * y ^ 3)‖ <
        r ^ 4 := by
      have h4y : ‖(4 : C7) * y‖ ≤ r := by
        rw [norm_mul]
        have h := mul_le_mul n4 hy (norm_nonneg _) zero_le_one
        rw [one_mul] at h
        exact h
      have h := slt_le hr h4y h2
      have e : r * r ^ 3 = r ^ 4 := by ring
      rw [e] at h
      exact h
    have b2 : ‖(6 : C7) * (1105 * x ^ 4 + 2160 * x ^ 3 * y + 1800 * x ^ 2 * y ^ 2 +
        768 * x * y ^ 3 + 144 * y ^ 4)‖ < r ^ 4 := by
      rw [norm_mul]
      have h := mul_le_mul n6 (le_refl ‖1105 * x ^ 4 + 2160 * x ^ 3 * y + 1800 * x ^ 2 * y ^ 2 +
        768 * x * y ^ 3 + 144 * y ^ 4‖) (norm_nonneg _) zero_le_one
      rw [one_mul] at h
      exact lt_of_le_of_lt h h3
    have e : x ^ 4 = (4 * y) * (15 * x ^ 3 + 30 * x ^ 2 * y + 24 * x * y ^ 2 + 8 * y ^ 3) +
        (6 : C7) * (1105 * x ^ 4 + 2160 * x ^ 3 * y + 1800 * x ^ 2 * y ^ 2 + 768 * x * y ^ 3 +
          144 * y ^ 4) +
        -((7 : C7) * ((947 : C7) * x ^ 4 * y ^ 0 + (1860 : C7) * x ^ 3 * y ^ 1 +
          (1560 : C7) * x ^ 2 * y ^ 2 + (672 : C7) * x ^ 1 * y ^ 3 +
          (128 : C7) * x ^ 0 * y ^ 4)) := by ring
    have hlt : ‖x ^ 4‖ < r ^ 4 := by
      rw [e]
      exact FlatExtra.nlt_add (FlatExtra.nlt_add b1 b2) (by rw [norm_neg]; exact b3)
    rw [norm_pow, hc] at hlt
    exact lt_irrefl _ hlt
  · -- `‖x‖ < ‖y‖ = r`: the term `8y³` dominates
    have hyr : ‖y‖ = r := hmax.resolve_left hc
    have hxr : ‖x‖ < r := lt_of_le_of_ne hx hc
    have u8 : ‖(8 : C7)‖ = 1 := by
      simpa using C7.norm_natCast_eq_one (N := 8)
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr (by decide))
    have d0 : ‖(24 : C7)‖ ≤ 1 := by simpa using FlatExtra.norm_nat_le 24
    have d1 : ‖(30 : C7)‖ ≤ 1 := by simpa using FlatExtra.norm_nat_le 30
    have d2 : ‖(15 : C7)‖ ≤ 1 := by simpa using FlatExtra.norm_nat_le 15
    have q0 : ‖(24 : C7) * x ^ 0 * y ^ 2‖ ≤ r ^ 2 := mono_le hr.le hx hy d0 0 2
    have q1 : ‖(30 : C7) * x ^ 1 * y ^ 1‖ ≤ r ^ 2 := mono_le hr.le hx hy d1 1 1
    have q2 : ‖(15 : C7) * x ^ 2 * y ^ 0‖ ≤ r ^ 2 := mono_le hr.le hx hy d2 2 0
    have hQ := FlatExtra.nle_add (FlatExtra.nle_add q0 q1) q2
    have hsm : ‖x * ((24 : C7) * x ^ 0 * y ^ 2 + (30 : C7) * x ^ 1 * y ^ 1 +
        (15 : C7) * x ^ 2 * y ^ 0)‖ < r ^ 3 := by
      have h := slt_lt (pow_pos hr 2) hxr hQ
      have e : r * r ^ 2 = r ^ 3 := by ring
      rw [e] at h
      exact h
    have h8 : ‖(8 : C7) * y ^ 3‖ = r ^ 3 := by
      rw [norm_mul, u8, one_mul, norm_pow, hyr]
    have e : 15 * x ^ 3 + 30 * x ^ 2 * y + 24 * x * y ^ 2 + 8 * y ^ 3 =
        (8 : C7) * y ^ 3 + x * ((24 : C7) * x ^ 0 * y ^ 2 + (30 : C7) * x ^ 1 * y ^ 1 +
          (15 : C7) * x ^ 2 * y ^ 0) := by ring
    have hlt' : ‖x * ((24 : C7) * x ^ 0 * y ^ 2 + (30 : C7) * x ^ 1 * y ^ 1 +
        (15 : C7) * x ^ 2 * y ^ 0)‖ < ‖(8 : C7) * y ^ 3‖ := by
      rw [h8]
      exact hsm
    have hN : ‖15 * x ^ 3 + 30 * x ^ 2 * y + 24 * x * y ^ 2 + 8 * y ^ 3‖ = r ^ 3 := by
      rw [e, FlatExtra.nadd_of_lt hlt', h8]
    rw [hN] at h2
    exact lt_irrefl _ h2

/-! ## The segment forms at a point -/

section Pt

variable {a b d h V D Z pz X Y : C7}

/-- One term of the segment, evaluated. -/
theorem eval_bdTerm_mk (c : ℚ) (n l i t α β γ : ℕ) :
    eval (wpt a b d h V D Z pz X Y) (bdTerm (c, (n, l, i, t), (α, β, γ))) =
      (c : C7) * Fv a b d h ^ n * h ^ α * (1 + h) ^ β * V ^ γ * D ^ l * Z ^ i * pz ^ t :=
  eval_bdTerm _

/-- `48 · (segment of P₂) = F · N₂(Fπ, hZD)`. -/
theorem eval_bdD_two : (48 : C7) * eval (wpt a b d h V D Z pz X Y) (bdD 2) =
    Fv a b d h * (15 * (Fv a b d h * pz) ^ 3 + 30 * (Fv a b d h * pz) ^ 2 * (h * Z * D) +
      24 * (Fv a b d h * pz) * (h * Z * D) ^ 2 + 8 * (h * Z * D) ^ 3) := by
  have hL : bdDataD 2 = [(5 / 16, (4, 0, 0, 3), (0, 0, 0)), (5 / 8, (3, 1, 1, 2), (1, 0, 0)),
      (1 / 2, (2, 2, 2, 1), (2, 0, 0)), (1 / 6, (1, 3, 3, 0), (3, 0, 0))] := rfl
  rw [bdD, hL, TData.eval_bsum]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eval_bdTerm_mk]
  push_cast
  ring

/-- `1152 · (segment of P₃) = F² · N₃(Fπ, hZD)`. -/
theorem eval_bdD_three : (1152 : C7) * eval (wpt a b d h V D Z pz X Y) (bdD 3) =
    Fv a b d h ^ 2 * (1105 * (Fv a b d h * pz) ^ 4 +
      2160 * (Fv a b d h * pz) ^ 3 * (h * Z * D) +
      1800 * (Fv a b d h * pz) ^ 2 * (h * Z * D) ^ 2 +
      768 * (Fv a b d h * pz) * (h * Z * D) ^ 3 + 144 * (h * Z * D) ^ 4) := by
  have hL : bdDataD 3 = [(1105 / 1152, (6, 0, 0, 4), (0, 0, 0)),
      (15 / 8, (5, 1, 1, 3), (1, 0, 0)), (25 / 16, (4, 2, 2, 2), (2, 0, 0)),
      (2 / 3, (3, 3, 3, 1), (3, 0, 0)), (1 / 8, (2, 4, 4, 0), (4, 0, 0))] := rfl
  rw [bdD, hL, TData.eval_bsum]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eval_bdTerm_mk]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
/-- **The segment form of `Pⱼ` is at most the bound of the generators**, at a point with
`Ψⱼ = 0`, `‖D‖ = u m₁` and `m₁, ‖π‖ ≤ m ≤ 1`. -/
theorem seg_bound {B C : C7} {u m1 m : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (ha : ‖a‖ ≤ u)
    (hb : ‖b - 1‖ ≤ u) (hd : ‖d‖ ≤ u) (hh : ‖h‖ = 1) (hV : ‖V‖ = 1) (hD0 : D ≠ 0)
    (hδ : ‖D‖ = u * m1) (hm0 : 0 ≤ m1) (h1m : m1 ≤ m) (hpm : ‖pz‖ ≤ m) (hm1 : m ≤ 1)
    (hZ : ‖Z‖ ≤ 1) (hX : X = h - a) (hY : Y = (b ^ 2 + D) * h⁻¹ - d)
    (hB : B * (b * pz) = Z + h * V) (hC : C * pz = V) {j : ℕ} (hj : j ∈ [1, 2, 3, 4])
    (hchk : deepChk j = true) (hpsi : Psi a b d B C X Y j = 0) :
    ‖eval (wpt a b d h V D Z pz X Y) (bdD j)‖ ≤
      max (u ^ (2 * j) * m ^ (j + 2)) (u ^ (2 * j + 1) * m ^ (j + 1)) := by
  have hh0 : h ≠ 0 := by
    intro h'
    rw [h', norm_zero] at hh
    exact zero_ne_one hh
  have hm0' : 0 ≤ m := hm0.trans h1m
  have hD1 : ‖D‖ ≤ 1 := by
    rw [hδ]
    have h := mul_le_mul hu1.le (h1m.trans hm1) hm0 zero_le_one
    rw [one_mul] at h
    exact h
  have hpz1 : ‖pz‖ ≤ 1 := hpm.trans hm1
  have hbn : ‖b‖ ≤ 1 := by
    have e : b = 1 + (b - 1) := by ring
    rw [e]
    exact FlatExtra.nle_add norm_one.le (hb.trans hu1.le)
  have hX1 : ‖X‖ ≤ 1 := by
    rw [hX, sub_eq_add_neg]
    exact FlatExtra.nle_add hh.le (by rw [norm_neg]; exact ha.trans hu1.le)
  have hY1 : ‖Y‖ ≤ 1 := by
    rw [hY, sub_eq_add_neg]
    refine FlatExtra.nle_add ?_ (by rw [norm_neg]; exact hd.trans hu1.le)
    rw [norm_mul, norm_inv, hh, inv_one, mul_one]
    exact FlatExtra.nle_add (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hbn) hD1
  have H : Chart (wpt a b d h V D Z pz X Y) a b d B C X Y :=
    { ha := wpt_30
      hb := wpt_31
      hd := wpt_32
      hξ := wpt_39
      hη := wpt_40
      hX := by rw [wpt_33]; exact hX
      hY := by rw [wpt_35, wpt_34]; exact hY
      hD := by
        rw [wpt_35]
        unfold hessDet
        rw [hX, hY]
        linear_combination (b ^ 2 + D) * mul_inv_cancel₀ hh0
      hB := by rw [wpt_36, wpt_33, wpt_37, wpt_38]; exact hB
      hC := by rw [wpt_37, wpt_38]; exact hC }
  have hgen : ∀ g ∈ gensD j, u ^ g.1 * ‖D‖ ^ g.2.1 * (1 : ℝ) ^ g.2.2.1 * ‖pz‖ ^ g.2.2.2 ≤
      max (u ^ (2 * j) * m ^ (j + 2)) (u ^ (2 * j + 1) * m ^ (j + 1)) := by
    intro g hg
    unfold gensD at hg
    rw [List.mem_append] at hg
    rcases hg with hg | hg
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hg
      have hl' := List.mem_range.mp hl
      show u ^ (2 * j - l) * ‖D‖ ^ l * (1 : ℝ) ^ 0 * ‖pz‖ ^ (j + 2 - l) ≤ _
      rw [pow_zero, mul_one]
      exact (gen_le hu0.le hu1.le hm0 h1m (norm_nonneg pz) hpm hm1 hδ (by omega)
        (by omega)).trans (le_max_left _ _)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hg
      have hl' := List.mem_range.mp hl
      show u ^ (2 * j + 1 - l) * ‖D‖ ^ l * (1 : ℝ) ^ 0 * ‖pz‖ ^ (j + 1 - l) ≤ _
      rw [pow_zero, mul_one]
      exact (gen_le hu0.le hu1.le hm0 h1m (norm_nonneg pz) hpm hm1 hδ (by omega)
        (by omega)).trans (le_max_right _ _)
  have P0 : Pt (gensD j) (wpt a b d h V D Z pz X Y)
      (max (u ^ (2 * j) * m ^ (j + 2)) (u ^ (2 * j + 1) * m ^ (j + 1))) u ‖D‖ 1 ‖pz‖ :=
    { hw := wpt_norm (ha.trans hu1.le) (hb.trans hu1.le) (hd.trans hu1.le) hh hV hD1 hZ hpz1
        hX1 hY1
      hh := by rw [wpt_33, wpt_34]; exact mul_inv_cancel₀ hh0
      hu0 := hu0.le
      hu1 := hu1.le
      hδ0 := norm_nonneg D
      hδ1 := hD1
      hζ0 := zero_le_one
      hζ1 := le_refl 1
      hp0 := norm_nonneg pz
      hp1 := hpz1
      na := by rw [wpt_30]; exact ha
      nb := by rw [wpt_31]; exact hb
      nd := by rw [wpt_32]; exact hd
      nD := le_of_eq (by rw [wpt_35])
      nZ := by rw [wpt_36]; exact hZ
      np := le_of_eq (by rw [wpt_38])
      hρ := le_max_of_le_left (mul_nonneg (pow_nonneg hu0.le _) (pow_nonneg hm0' _))
      hgen := hgen }
  have hDne : hessDet a b d X Y ≠ 0 := by
    rw [H.hD, wpt_35]
    exact hD0
  simp only [deepChk, Bool.and_eq_true] at hchk
  obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hchk
  have happ := approx_TS P0 H hDne hj hc1 hc2
  rw [hpsi, mul_zero, zero_sub, norm_neg] at happ
  have he : eval (wpt a b d h V D Z pz X Y) (TS (gensD j) j).1 =
      eval (wpt a b d h V D Z pz X Y) (bdD j) := by
    have h1 := eq_nil_of_isEmpty hc3
    have h2 : eval (wpt a b d h V D Z pz X Y)
        (normalize (sub (TS (gensD j) j).1 (bdD j))) = 0 := by
      rw [h1, eval_nil]
    rw [eval_normalize, eval_sub] at h2
    exact sub_eq_zero.mp h2
  rw [he] at happ
  exact happ

set_option maxHeartbeats 4000000 in
/-- **A deep point that is not soft has `F ≡ 0`** (Section 24.6). Let `‖a‖, ‖b - 1‖, ‖d‖ ≤ u`
with `0 < u < 1`, let `h, V, Z` be units, `0 < ‖D‖ < u`, `0 < ‖π‖ < 1`, and put `X = h - a`,
`Y = (b² + D)/h - d`, `bπB = Z + hV`, `πC = V`. If `Ψ₂ = Ψ₃ = 0`, then `‖F‖ < u`. -/
theorem nonsoft_deep {B C : C7} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (ha : ‖a‖ ≤ u)
    (hb : ‖b - 1‖ ≤ u) (hd : ‖d‖ ≤ u) (hh : ‖h‖ = 1) (hV : ‖V‖ = 1) (hD0 : D ≠ 0)
    (hDu : ‖D‖ < u) (hp0 : pz ≠ 0) (hp1 : ‖pz‖ < 1) (hZ : ‖Z‖ = 1) (hX : X = h - a)
    (hY : Y = (b ^ 2 + D) * h⁻¹ - d) (hB : B * (b * pz) = Z + h * V) (hC : C * pz = V)
    (hpsi : ∀ j ∈ [2, 3], Psi a b d B C X Y j = 0) : ‖Fv a b d h‖ < u := by
  by_contra hF
  have nF : ‖Fv a b d h‖ ≤ u := norm_Fv_le ha hb hd hh
  have eF : ‖Fv a b d h‖ = u := le_antisymm nF (not_lt.mp hF)
  -- the sizes
  obtain ⟨m1, hm1d⟩ : ∃ m1 : ℝ, m1 = ‖D‖ / u := ⟨_, rfl⟩
  have hDpos : 0 < ‖D‖ := norm_pos_iff.mpr hD0
  have hppos : 0 < ‖pz‖ := norm_pos_iff.mpr hp0
  have hm1pos : 0 < m1 := by
    rw [hm1d]
    exact div_pos hDpos hu0
  have hm1lt : m1 < 1 := by
    rw [hm1d]
    exact (div_lt_one hu0).mpr hDu
  have hδ : ‖D‖ = u * m1 := by
    rw [hm1d, mul_comm]
    exact (div_mul_cancel₀ _ hu0.ne').symm
  obtain ⟨m, hmd⟩ : ∃ m : ℝ, m = max m1 ‖pz‖ := ⟨_, rfl⟩
  have h1m : m1 ≤ m := by
    rw [hmd]
    exact le_max_left _ _
  have hpm : ‖pz‖ ≤ m := by
    rw [hmd]
    exact le_max_right _ _
  have hmpos : 0 < m := lt_of_lt_of_le hm1pos h1m
  have hmlt : m < 1 := by
    rw [hmd]
    exact max_lt hm1lt hp1
  -- the two segment forms
  have hb2 : ‖eval (wpt a b d h V D Z pz X Y) (bdD 2)‖ ≤ max (u ^ 4 * m ^ 4) (u ^ 5 * m ^ 3) :=
    seg_bound hu0 hu1 ha hb hd hh hV hD0 hδ hm1pos.le h1m hpm hmlt.le hZ.le hX hY hB hC
      (by simp) deepChk_two (hpsi 2 (by simp))
  have hb3 : ‖eval (wpt a b d h V D Z pz X Y) (bdD 3)‖ ≤ max (u ^ 6 * m ^ 5) (u ^ 7 * m ^ 4) :=
    seg_bound hu0 hu1 ha hb hd hh hV hD0 hδ hm1pos.le h1m hpm hmlt.le hZ.le hX hY hB hC
      (by simp) deepChk_three (hpsi 3 (by simp))
  have r2 : max (u ^ 4 * m ^ 4) (u ^ 5 * m ^ 3) < u ^ 4 * m ^ 3 := rho_lt hu0 hu1 hmpos hmlt 4 3
  have r3 : max (u ^ 6 * m ^ 5) (u ^ 7 * m ^ 4) < u ^ 6 * m ^ 4 := rho_lt hu0 hu1 hmpos hmlt 6 4
  have n48 : ‖(48 : C7)‖ = 1 := by
    simpa using C7.norm_natCast_eq_one (N := 48)
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr (by decide))
  have n1152 : ‖(1152 : C7)‖ = 1 := by
    simpa using C7.norm_natCast_eq_one (N := 1152)
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr (by decide))
  obtain ⟨x, hxd⟩ : ∃ x : C7, x = Fv a b d h * pz := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y : C7, y = h * Z * D := ⟨_, rfl⟩
  have e2 := eval_bdD_two (a := a) (b := b) (d := d) (h := h) (V := V) (D := D) (Z := Z)
    (pz := pz) (X := X) (Y := Y)
  have e3 := eval_bdD_three (a := a) (b := b) (d := d) (h := h) (V := V) (D := D) (Z := Z)
    (pz := pz) (X := X) (Y := Y)
  rw [← hxd, ← hyd] at e2 e3
  have hN2 : ‖15 * x ^ 3 + 30 * x ^ 2 * y + 24 * x * y ^ 2 + 8 * y ^ 3‖ < (u * m) ^ 3 := by
    have h1 : ‖Fv a b d h * (15 * x ^ 3 + 30 * x ^ 2 * y + 24 * x * y ^ 2 + 8 * y ^ 3)‖ ≤
        max (u ^ 4 * m ^ 4) (u ^ 5 * m ^ 3) := by
      rw [← e2, norm_mul, n48, one_mul]
      exact hb2
    have h2 := lt_of_le_of_lt h1 r2
    have e : u ^ 4 * m ^ 3 = u * (u * m) ^ 3 := by ring
    rw [norm_mul, eF, e] at h2
    exact lt_of_mul_lt_mul_left h2 hu0.le
  have hN3 : ‖1105 * x ^ 4 + 2160 * x ^ 3 * y + 1800 * x ^ 2 * y ^ 2 + 768 * x * y ^ 3 +
      144 * y ^ 4‖ < (u * m) ^ 4 := by
    have h1 : ‖Fv a b d h ^ 2 * (1105 * x ^ 4 + 2160 * x ^ 3 * y + 1800 * x ^ 2 * y ^ 2 +
        768 * x * y ^ 3 + 144 * y ^ 4)‖ ≤ max (u ^ 6 * m ^ 5) (u ^ 7 * m ^ 4) := by
      rw [← e3, norm_mul, n1152, one_mul]
      exact hb3
    have h2 := lt_of_le_of_lt h1 r3
    have e : u ^ 6 * m ^ 4 = u ^ 2 * (u * m) ^ 4 := by ring
    rw [norm_mul, norm_pow, eF, e] at h2
    exact lt_of_mul_lt_mul_left h2 (pow_nonneg hu0.le 2)
  -- `x`, `y` and `r = um`
  have nx : ‖x‖ = u * ‖pz‖ := by rw [hxd, norm_mul, eF]
  have ny : ‖y‖ = u * m1 := by rw [hyd, norm_mul, norm_mul, hh, hZ, one_mul, one_mul, hδ]
  have hx : ‖x‖ ≤ u * m := by
    rw [nx]
    exact mul_le_mul_of_nonneg_left hpm hu0.le
  have hy : ‖y‖ ≤ u * m := by
    rw [ny]
    exact mul_le_mul_of_nonneg_left h1m hu0.le
  have hmax : ‖x‖ = u * m ∨ ‖y‖ = u * m := by
    rcases max_choice m1 ‖pz‖ with hc | hc
    · right
      rw [ny, hmd, hc]
    · left
      rw [nx, hmd, hc]
  exact no_common (mul_pos hu0 hmpos) hx hy hmax hN2 hN3

end Pt

end NahmDR.Seg24
