import NahmDR.Mix23Fam
import NahmDR.Norm23Fam
import NahmDR.Lemma223
import NahmDR.ReflectJ

/-!
# Lemma 23.8: two places of a curve fibre

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.8.
For each of the three families of curve fibres of the leading census (sum, product, dual sum)
and any two determinant-unit places with the same rational datum, the residues of `X` and `Y`
agree, unless the first place lies exactly on the curve of an exact finite family:

* non-flat fibres (`Norm23.sumFibs23`, `prodFibs23`, `dualFibs23`): the normal census of
  `Norm23`, as in `Lemma223.sum_pair`;
* flat fibres: the mixed census of `Mix23` for `S₁`, `P₁`, `P₂`. The families `S₂`, `D₁`, `D₂`
  are their images under the reflection `J` (`lam_reflect`), applied to the datum and to both
  places: `(a, b, d, B, C, r, X, Y) ↦ (1 - a, -b, 1 - d, 1/2 - B, 1/2 - C, 1/6 - r, -1 - X,
  -1 - Y)`. The scale of the reflected shift is `θ' = (1/2 - B)⁻¹`, with `θ' (θ/2 - 1) = θ`;
* if all mixed normal coordinates vanish (the datum is exact), the phase puts the place on the
  curve: `Y + 1 + X = 0` (sum), `XY = 1` with `ad - b² = -1` or `(b, d) = (1 - a, a)`
  (product), `(1 + X)(1 + Y) = 1` (dual sum). These cases are settled globally.

Main statements: `sum_pair23`, `prod_pair23`, `dual_pair23`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.Norm22 NahmDR.Lemma223 NahmDR.Mix23

namespace NahmDR.Pair23

/-! ## Small elements -/

theorem small_neg {x : C7} (hx : ‖x‖ < 1) : ‖-x‖ < 1 := by
  rw [norm_neg]
  exact hx

theorem small_sub {x y : C7} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x - y‖ < 1 := by
  rw [sub_eq_add_neg]
  exact FlatExtra.nlt_add hx (small_neg hy)

theorem small_mul_int {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hx) hy

theorem small_mul_int' {x y : C7} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ < 1 := by
  rw [mul_comm]
  exact small_mul_int hy hx

theorem small_of_mul_unit {E k P : C7} (hk : ‖k‖ = 1) (h : E * k = P) (hP : ‖P‖ < 1) :
    ‖E‖ < 1 := by
  rw [← h, norm_mul, hk, mul_one] at hP
  exact hP

theorem small_div_unit {x y : C7} (hx : ‖x‖ < 1) (hy : ‖y‖ = 1) : ‖x / y‖ < 1 := by
  rw [norm_div, hy, div_one]
  exact hx

theorem small_nat {n : ℕ} (h : n % 7 = 0) : ‖(n : C7)‖ < 1 := by
  have h2 := cg_nat (p := n) (q := 0) (by omega)
  rw [Nat.cast_zero, sub_zero] at h2
  exact h2

theorem norm_one_sub_small {z : C7} (hz : ‖z‖ < 1) : ‖1 - z‖ = 1 := by
  have hne : ‖(1 : C7)‖ ≠ ‖-z‖ := by
    rw [norm_one, norm_neg]
    exact hz.ne'
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one, norm_neg,
    max_eq_left hz.le]

theorem norm_two : ‖(2 : C7)‖ = 1 := by
  have h := C7.norm_natCast_eq_one (N := 2) (by decide)
  simpa using h

theorem norm_four : ‖(4 : C7)‖ = 1 := by
  have h := C7.norm_natCast_eq_one (N := 4) (by decide)
  simpa using h

theorem norm_twelve : ‖(12 : C7)‖ = 1 := by
  have h := C7.norm_natCast_eq_one (N := 12) (by decide)
  simpa using h

theorem small_half {θ : C7} (h : ‖θ‖ < 1) : ‖θ / 2‖ < 1 := small_div_unit h norm_two

theorem small_sq {θ : C7} (h : ‖θ‖ < 1) : ‖θ ^ 2‖ < 1 := by
  rw [norm_pow]
  have h0 := norm_nonneg θ
  nlinarith

theorem small_sq_div {θ c : C7} (h : ‖θ‖ < 1) (hc : ‖c‖ = 1) : ‖θ ^ 2 / c‖ < 1 :=
  small_div_unit (small_sq h) hc

theorem small_aθ {a θ c : C7} (ia : ‖a‖ ≤ 1) (h : ‖θ‖ < 1) (hc : ‖c‖ = 1) :
    ‖a * θ ^ 2 / c‖ < 1 := by
  rw [mul_div_assoc]
  exact small_mul_int ia (small_sq_div h hc)

/-- `θ/2 - 1` is a unit. -/
theorem norm_k {θ : C7} (h : ‖θ‖ < 1) : ‖θ / 2 - 1‖ = 1 := by
  have e : θ / 2 - 1 = -(1 - θ / 2) := by ring
  rw [e, norm_neg]
  exact norm_one_sub_small (small_half h)

/-- A small rational element has norm at most `1/7`. -/
theorem rat_seventh {z : C7} (hz : IsRat z) (h : ‖z‖ < 1) : ‖z‖ ≤ 1 / 7 := by
  obtain ⟨q, rfl⟩ := hz
  rw [← map_ratCast ιQ, norm_ιQ] at h ⊢
  have h' : ‖(q : ℚ_[7])‖ < ((7 : ℕ) : ℝ) ^ (0 : ℤ) := by
    rw [zpow_zero]
    exact h
  have h2 := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (q : ℚ_[7]) 0).mp h'
  rw [zero_sub, zpow_neg_one, Nat.cast_ofNat] at h2
  rw [one_div]
  exact h2

/-! ## Rational elements -/

theorem isRat_div {x y : C7} (hx : IsRat x) (hy : IsRat y) : IsRat (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem isRat_neg {x : C7} (hx : IsRat x) : IsRat (-x) := by
  obtain ⟨p, rfl⟩ := hx
  exact ⟨-p, Rat.cast_neg p⟩

theorem isRat_six : IsRat (6 : C7) := by
  refine ⟨6, ?_⟩
  simp

theorem isRat_twelve : IsRat (12 : C7) := by
  refine ⟨12, ?_⟩
  simp

/-- **The scale and the direction, when the last coordinate may vanish.** Four small rational
numbers, not all zero: the first one of largest norm is a scale `s`, and the residues of the
quotients by `s` are a normalized direction. -/
theorem select_dir0 {n1 n2 n3 n4 : C7} (q1 : IsRat n1) (q2 : IsRat n2) (q3 : IsRat n3)
    (q4 : IsRat n4) (hp : ¬(n1 = 0 ∧ n2 = 0 ∧ n3 = 0 ∧ n4 = 0)) (s1 : ‖n1‖ < 1)
    (s2 : ‖n2‖ < 1) (s3 : ‖n3‖ < 1) (s4 : ‖n4‖ < 1) :
    ∃ (s : C7) (c1 c2 c3 c4 : ℕ), s ≠ 0 ∧ ‖s‖ < 1 ∧ ‖n1‖ ≤ ‖s‖ ∧ ‖n2‖ ≤ ‖s‖ ∧ ‖n3‖ ≤ ‖s‖ ∧
      ‖n4‖ ≤ ‖s‖ ∧ ‖n1 / s - (c1 : C7)‖ < 1 ∧ ‖n2 / s - (c2 : C7)‖ < 1 ∧
      ‖n3 / s - (c3 : C7)‖ < 1 ∧ ‖n4 / s - (c4 : C7)‖ < 1 ∧ IsDir c1 c2 c3 c4 := by
  have key : ∀ m : C7, ‖n1‖ ≤ ‖m‖ → ‖n2‖ ≤ ‖m‖ → ‖n3‖ ≤ ‖m‖ → ‖n4‖ ≤ ‖m‖ → m ≠ 0 := by
    intro m h1 h2 h3 h4 hm
    rw [hm, norm_zero] at h1 h2 h3 h4
    exact hp ⟨norm_le_zero_iff.mp h1, norm_le_zero_iff.mp h2, norm_le_zero_iff.mp h3,
      norm_le_zero_iff.mp h4⟩
  rcases four_cases ‖n1‖ ‖n2‖ ‖n3‖ ‖n4‖ with ⟨a2, a3, a4⟩ | ⟨a1, a3, a4⟩ | ⟨a1, a2, a4⟩ |
    ⟨a1, a2, a3⟩
  · have h0 : n1 ≠ 0 := key n1 le_rfl a2 a3 a4
    obtain ⟨c2, hc2, k2⟩ := res_div q2 q1 h0 a2
    obtain ⟨c3, hc3, k3⟩ := res_div q3 q1 h0 a3
    obtain ⟨c4, hc4, k4⟩ := res_div q4 q1 h0 a4
    exact ⟨n1, 1, c2, c3, c4, h0, s1, le_refl _, a2, a3, a4, res_one h0, k2, k3, k4,
      isDir1 hc2 hc3 hc4⟩
  · have h0 : n2 ≠ 0 := key n2 a1.le le_rfl a3 a4
    obtain ⟨c3, hc3, k3⟩ := res_div q3 q2 h0 a3
    obtain ⟨c4, hc4, k4⟩ := res_div q4 q2 h0 a4
    exact ⟨n2, 0, 1, c3, c4, h0, s2, a1.le, le_refl _, a3, a4, res_zero a1, res_one h0, k3, k4,
      isDir2 hc3 hc4⟩
  · have h0 : n3 ≠ 0 := key n3 a1.le a2.le le_rfl a4
    obtain ⟨c4, hc4, k4⟩ := res_div q4 q3 h0 a4
    exact ⟨n3, 0, 0, 1, c4, h0, s3, a1.le, a2.le, le_refl _, a4, res_zero a1, res_zero a2,
      res_one h0, k4, isDir3 hc4⟩
  · have h0 : n4 ≠ 0 := key n4 a1.le a2.le a3.le le_rfl
    exact ⟨n4, 0, 0, 0, 1, h0, s4, a1.le, a2.le, a3.le, le_refl _, res_zero a1, res_zero a2,
      res_zero a3, res_one h0, isDir4⟩

/-! ## The reflection `J` -/

theorem hessDet_J (a b d X Y : C7) :
    hessDet (1 - a) (-b) (1 - d) (-1 - X) (-1 - Y) = hessDet a b d X Y := by
  unfold hessDet
  ring

/-- **A place under the reflection `J`** (`lam_reflect`). -/
theorem placeJ {a b d B C r X Y : C7} (P : PlaceHyp a b d B C r X Y) :
    PlaceHyp (1 - a) (-b) (1 - d) (1 / 2 - B) (1 / 2 - C) (1 / 6 - r) (-1 - X) (-1 - Y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show -1 - X = -(1 + X) by ring, norm_neg]
    exact P.hX1
  · rw [show 1 + (-1 - X) = -X by ring, norm_neg]
    exact P.hX
  · rw [show -1 - Y = -(1 + Y) by ring, norm_neg]
    exact P.hY1
  · rw [show 1 + (-1 - Y) = -Y by ring, norm_neg]
    exact P.hY
  · rw [hessDet_J]
    exact P.hD
  · rw [lam_reflect_one, P.h1]
  · rw [lam_reflect_ne_one (show (2 : ℕ) ≠ 1 by norm_num), P.h2, mul_zero]
  · rw [lam_reflect_ne_one (show (3 : ℕ) ≠ 1 by norm_num), P.h3, mul_zero]
  · rw [lam_reflect_ne_one (show (4 : ℕ) ≠ 1 by norm_num), P.h4, mul_zero]
  · rw [lam_reflect_ne_one (show (5 : ℕ) ≠ 1 by norm_num), P.h5, mul_zero]

/-- **The scale of the reflected shift.** With `θ B = 1` and `θ` small, `θ' = (1/2 - B)⁻¹`
satisfies `θ' (1/2 - B) = 1`, `θ' (θ/2 - 1) = θ` and `‖θ'‖ = ‖θ‖`. -/
theorem scaleJ {B θ : C7} (hθB : θ * B = 1) (hθ1 : ‖θ‖ < 1) :
    ∃ θ' : C7, θ' * (1 / 2 - B) = 1 ∧ θ' * (θ / 2 - 1) = θ ∧ ‖θ'‖ = ‖θ‖ ∧
      θ' = (1 / 2 - B)⁻¹ := by
  have hk : ‖θ / 2 - 1‖ = 1 := norm_k hθ1
  have hk0 : θ / 2 - 1 ≠ 0 := by
    intro e
    rw [e, norm_zero] at hk
    exact zero_ne_one hk
  have e1 : θ * (1 / 2 - B) = θ / 2 - 1 := by linear_combination -hθB
  have hB0 : (1 / 2 - B) ≠ 0 := by
    intro e
    rw [e, mul_zero] at e1
    exact hk0 e1.symm
  have h : (1 / 2 - B)⁻¹ * (θ / 2 - 1) = θ := by
    rw [← e1, mul_comm θ, ← mul_assoc, inv_mul_cancel₀ hB0, one_mul]
  refine ⟨(1 / 2 - B)⁻¹, inv_mul_cancel₀ hB0, h, ?_, rfl⟩
  have h2 := congrArg norm h
  rw [norm_mul, hk, mul_one] at h2
  exact h2

/-- The residue of `1 - a`. -/
theorem res_J {a : C7} {a0 : ℕ} (ha0 : a0 < 7) (ca : ‖a - (a0 : C7)‖ < 1) :
    ‖(1 - a) - (((8 - a0) % 7 : ℕ) : C7)‖ < 1 := by
  have h : ‖((a0 + (8 - a0) % 7 : ℕ) : C7) - ((1 : ℕ) : C7)‖ < 1 := cg_nat (by omega)
  have e : (1 - a) - (((8 - a0) % 7 : ℕ) : C7) =
      -(a - (a0 : C7)) + -(((a0 + (8 - a0) % 7 : ℕ) : C7) - ((1 : ℕ) : C7)) := by
    push_cast
    ring
  rw [e]
  exact FlatExtra.nlt_add (small_neg ca) (small_neg h)

/-! ## The fibre lists -/

theorem mem_fibsS1 {n : ℕ} (h : n < 7) : (n, 0) ∈ fibsS1 := by
  unfold fibsS1
  exact List.mem_map.mpr ⟨n, List.mem_range.mpr h, rfl⟩

theorem sumFlat_all : ∀ p ∈ Norm23.sumFlat23, p.2 = p.1 ∨ (p.2 + 1) % 7 = p.1 := by decide

theorem sumFlat_cases {x y : ℕ} (h : (x, y) ∈ Norm23.sumFlat23) : y = x ∨ (y + 1) % 7 = x :=
  sumFlat_all _ h

theorem prodFlat_all : ∀ p ∈ Norm23.prodFlat23, (p.2 = 0 ∨ p.2 = 6) ∧ (p.1, 0) ∈ fibsP := by
  decide

theorem prodFlat_cases {x y : ℕ} (h : (x, y) ∈ Norm23.prodFlat23) :
    (y = 0 ∨ y = 6) ∧ (x, 0) ∈ fibsP :=
  prodFlat_all _ h

theorem dualFlat_all : ∀ p ∈ Norm23.dualFlat23,
    (p.2 = 0 ∨ p.2 = 6) ∧ ((8 - p.1) % 7, 0) ∈ fibsP := by
  decide

theorem dualFlat_cases {x y : ℕ} (h : (x, y) ∈ Norm23.dualFlat23) :
    (y = 0 ∨ y = 6) ∧ ((8 - x) % 7, 0) ∈ fibsP :=
  dualFlat_all _ h

/-! ## The three computed families of the mixed chart -/

/-- **Two places of the family `S₁`.** The mixed normal coordinates are small rational numbers.
If they are not all zero, the mixed census gives both places the same residue of `X`, and the
small transverse coordinate the same residue of `Y`. If they are all zero, the phase puts the
first place on the curve. -/
theorem S1_core {a b d B C r θ : C7} {β : ℝ} {a0 : ℕ} (hfib : (a0, 0) ∈ fibsS1)
    (qa : IsRat a) (qb : IsRat b) (qd : IsRat d) (qC : IsRat C) (qr : IsRat r) (qθ : IsRat θ)
    (ia : ‖a‖ ≤ 1) (ca : ‖a - (a0 : C7)‖ < 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hθB : θ * B = 1) (s1 : ‖d - (1 + a + 2 * (b - a))‖ < 1) (s2 : ‖θ * C - 1 + θ / 2‖ < 1)
    (s3 : ‖θ ^ 2 * r - θ ^ 2 / 12‖ < 1) (su : ‖b - a‖ < 1) {X Y X' Y' : C7}
    (P : PlaceHyp a b d B C r X Y) (P' : PlaceHyp a b d B C r X' Y')
    (hΩ : ‖Y + 1 + X‖ < 1) (hΩ' : ‖Y' + 1 + X'‖ < 1) :
    (‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨ Y + 1 + X = 0 := by
  have hu7 : ‖b - a‖ ≤ 1 / 7 := rat_seventh (qb.sub qa) su
  have hθ7 : ‖θ‖ ≤ 1 / 7 := mix_theta7 hβ hθ
  have s4 : ‖θ * (b - a)‖ < 1 := by
    rw [norm_mul]
    calc ‖θ‖ * ‖b - a‖ ≤ 1 / 7 * (1 / 7) :=
          mul_le_mul hθ7 hu7 (norm_nonneg _) (by norm_num)
      _ < 1 := by norm_num
  by_cases hp : d - (1 + a + 2 * (b - a)) = 0 ∧ θ * C - 1 + θ / 2 = 0 ∧
      θ ^ 2 * r - θ ^ 2 / 12 = 0 ∧ θ * (b - a) = 0
  · right
    by_contra hO0
    obtain ⟨e1, e2, e3, e4⟩ := hp
    have k0 : ‖(0 : C7)‖ < 1 := by
      rw [norm_zero]
      exact zero_lt_one
    exact S1_phase hfib ia P.hX P.hX1 P.hD hβ hθ hθB P.h1 P.h2 P.h3 P.h4 P.h5 ca hu7 hO0 hΩ
      (z1 := 0) (z2 := 0) (z3 := 0) (z4 := 0) (by rw [mul_zero, e1]) (by rw [mul_zero, e2])
      (by rw [mul_zero, e3]) (by rw [mul_zero, e4]) k0 k0 k0 k0
  · left
    have q1 : IsRat (d - (1 + a + 2 * (b - a))) :=
      qd.sub ((isRat_one.add qa).add (isRat_two.mul (qb.sub qa)))
    have q2 : IsRat (θ * C - 1 + θ / 2) :=
      ((qθ.mul qC).sub isRat_one).add (isRat_div qθ isRat_two)
    have q3 : IsRat (θ ^ 2 * r - θ ^ 2 / 12) :=
      ((qθ.pow 2).mul qr).sub (isRat_div (qθ.pow 2) isRat_twelve)
    have q4 : IsRat (θ * (b - a)) := qθ.mul (qb.sub qa)
    obtain ⟨s, c1, c2, c3, c4, hs0, hs, b1, b2, b3, b4, k1, k2, k3, k4, hdir⟩ :=
      select_dir0 q1 q2 q3 q4 hp s1 s2 s3 s4
    obtain ⟨t0, e0, hT⟩ := S1_point hfib ia P.hX P.hX1 P.hD hβ hθ hθB P.h1 P.h2 P.h3 P.h4 P.h5
      ca hu7 hs0 hs hΩ b1 b2 b3 b4 k1 k2 k3 k4 hdir
    obtain ⟨t0', e0', hT'⟩ := S1_point hfib ia P'.hX P'.hX1 P'.hD hβ hθ hθB P'.h1 P'.h2 P'.h3
      P'.h4 P'.h5 ca hu7 hs0 hs hΩ' b1 b2 b3 b4 k1 k2 k3 k4 hdir
    have et : t0 = t0' := same_pt e0 e0'
    rw [← et] at hT'
    have hXX : ‖X - X'‖ < 1 := cg_trans hT (cg_symm hT')
    refine ⟨hXX, ?_⟩
    have e : Y - Y' = (Y + 1 + X) + -(Y' + 1 + X') + -(X - X') := by ring
    rw [e]
    exact FlatExtra.nlt_add (FlatExtra.nlt_add hΩ (small_neg hΩ')) (small_neg hXX)

/-- **Two places of the family `P₁`** (as `S1_core`). In the exact case `u = 0`, `b = 1`,
`d = 0`. -/
theorem P1_core {a b d B C r θ : C7} {β : ℝ} {a0 : ℕ} (hfib : (a0, 0) ∈ fibsP)
    (qa : IsRat a) (qb : IsRat b) (qd : IsRat d) (qC : IsRat C) (qr : IsRat r) (qθ : IsRat θ)
    (ia : ‖a‖ ≤ 1) (ca : ‖a - (a0 : C7)‖ < 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hθB : θ * B = 1) (s1 : ‖b - (1 + a * (θ * C - θ))‖ < 1)
    (s2 : ‖d - a * ((θ * C - θ) * (θ * C - θ))‖ < 1)
    (s3 : ‖2 * a * (θ ^ 2 * r) - 1 - a * θ ^ 2 / 12‖ < 1) (su : ‖θ * C - θ‖ < 1)
    {X Y X' Y' : C7} (P : PlaceHyp a b d B C r X Y) (P' : PlaceHyp a b d B C r X' Y')
    (hΩ : ‖Y - X⁻¹‖ < 1) (hΩ' : ‖Y' - X'⁻¹‖ < 1) :
    (‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨ (Y - X⁻¹ = 0 ∧ a * d - b ^ 2 = -1) := by
  have hu7 : ‖θ * C - θ‖ ≤ 1 / 7 := rat_seventh ((qθ.mul qC).sub qθ) su
  have hθ7 : ‖θ‖ ≤ 1 / 7 := mix_theta7 hβ hθ
  have hθ0 : θ ≠ 0 := left_ne_zero_of_mul_eq_one hθB
  have s4 : ‖θ * (θ * C - θ)‖ < 1 := by
    rw [norm_mul]
    calc ‖θ‖ * ‖θ * C - θ‖ ≤ 1 / 7 * (1 / 7) :=
          mul_le_mul hθ7 hu7 (norm_nonneg _) (by norm_num)
      _ < 1 := by norm_num
  by_cases hp : b - (1 + a * (θ * C - θ)) = 0 ∧ d - a * ((θ * C - θ) * (θ * C - θ)) = 0 ∧
      2 * a * (θ ^ 2 * r) - 1 - a * θ ^ 2 / 12 = 0 ∧ θ * (θ * C - θ) = 0
  · right
    obtain ⟨e1, e2, e3, e4⟩ := hp
    have hu0 : θ * C - θ = 0 := (mul_eq_zero.mp e4).resolve_left hθ0
    refine ⟨?_, ?_⟩
    · by_contra hO0
      have k0 : ‖(0 : C7)‖ < 1 := by
        rw [norm_zero]
        exact zero_lt_one
      exact P1_phase hfib ia P.hX P.hX1 P.hD hβ hθ hθB P.h1 P.h2 P.h3 P.h4 P.h5 ca hu7 hO0 hΩ
        (z1 := 0) (z2 := 0) (z3 := 0) (z4 := 0) (by rw [mul_zero, e1]) (by rw [mul_zero, e2])
        (by rw [mul_zero, e3]) (by rw [mul_zero, e4]) k0 k0 k0 k0
    · have hb : b = 1 := by linear_combination e1 + a * hu0
      have hd : d = 0 := by linear_combination e2 + a * (θ * C - θ) * hu0
      rw [hb, hd]
      ring
  · left
    have q1 : IsRat (b - (1 + a * (θ * C - θ))) :=
      qb.sub (isRat_one.add (qa.mul ((qθ.mul qC).sub qθ)))
    have q2 : IsRat (d - a * ((θ * C - θ) * (θ * C - θ))) :=
      qd.sub (qa.mul (((qθ.mul qC).sub qθ).mul ((qθ.mul qC).sub qθ)))
    have q3 : IsRat (2 * a * (θ ^ 2 * r) - 1 - a * θ ^ 2 / 12) :=
      (((isRat_two.mul qa).mul ((qθ.pow 2).mul qr)).sub isRat_one).sub
        (isRat_div (qa.mul (qθ.pow 2)) isRat_twelve)
    have q4 : IsRat (θ * (θ * C - θ)) := qθ.mul ((qθ.mul qC).sub qθ)
    obtain ⟨s, c1, c2, c3, c4, hs0, hs, b1, b2, b3, b4, k1, k2, k3, k4, hdir⟩ :=
      select_dir0 q1 q2 q3 q4 hp s1 s2 s3 s4
    obtain ⟨t0, e0, hT⟩ := P1_point hfib ia P.hX P.hX1 P.hD hβ hθ hθB P.h1 P.h2 P.h3 P.h4 P.h5
      ca hu7 hs0 hs hΩ b1 b2 b3 b4 k1 k2 k3 k4 hdir
    obtain ⟨t0', e0', hT'⟩ := P1_point hfib ia P'.hX P'.hX1 P'.hD hβ hθ hθB P'.h1 P'.h2 P'.h3
      P'.h4 P'.h5 ca hu7 hs0 hs hΩ' b1 b2 b3 b4 k1 k2 k3 k4 hdir
    have et : t0 = t0' := same_pt e0 e0'
    rw [← et] at hT'
    have hXX : ‖X - X'‖ < 1 := cg_trans hT (cg_symm hT')
    refine ⟨hXX, ?_⟩
    have hinv : ‖X⁻¹ - X'⁻¹‖ < 1 := inv_cg P.hX P'.hX hXX
    have e : Y - Y' = (Y - X⁻¹) + -(Y' - X'⁻¹) + (X⁻¹ - X'⁻¹) := by ring
    rw [e]
    exact FlatExtra.nlt_add (FlatExtra.nlt_add hΩ (small_neg hΩ')) hinv

/-- **Two places of the family `P₂`** (as `S1_core`). In the exact case `u = 0`, `b = 1 - a`,
`d = a`. -/
theorem P2_core {a b d B C r θ : C7} {β : ℝ} {a0 : ℕ} (hfib : (a0, 0) ∈ fibsP)
    (qa : IsRat a) (qb : IsRat b) (qd : IsRat d) (qC : IsRat C) (qr : IsRat r) (qθ : IsRat θ)
    (ia : ‖a‖ ≤ 1) (ca : ‖a - (a0 : C7)‖ < 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hθB : θ * B = 1) (s1 : ‖b - (1 - a + a * (θ * C + 1))‖ < 1)
    (s2 : ‖d - a * ((θ * C + 1 - 1) * (θ * C + 1 - 1))‖ < 1)
    (s3 : ‖2 * a * (θ ^ 2 * r) - 1 - a * θ ^ 2 / 12‖ < 1) (su : ‖θ * C + 1‖ < 1)
    {X Y X' Y' : C7} (P : PlaceHyp a b d B C r X Y) (P' : PlaceHyp a b d B C r X' Y')
    (hΩ : ‖Y - X⁻¹‖ < 1) (hΩ' : ‖Y' - X'⁻¹‖ < 1) :
    (‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨ (Y - X⁻¹ = 0 ∧ b = 1 - a ∧ d = a) := by
  have hu7 : ‖θ * C + 1‖ ≤ 1 / 7 := rat_seventh ((qθ.mul qC).add isRat_one) su
  have hθ7 : ‖θ‖ ≤ 1 / 7 := mix_theta7 hβ hθ
  have hθ0 : θ ≠ 0 := left_ne_zero_of_mul_eq_one hθB
  have s4 : ‖θ * (θ * C + 1)‖ < 1 := by
    rw [norm_mul]
    calc ‖θ‖ * ‖θ * C + 1‖ ≤ 1 / 7 * (1 / 7) :=
          mul_le_mul hθ7 hu7 (norm_nonneg _) (by norm_num)
      _ < 1 := by norm_num
  by_cases hp : b - (1 - a + a * (θ * C + 1)) = 0 ∧
      d - a * ((θ * C + 1 - 1) * (θ * C + 1 - 1)) = 0 ∧
      2 * a * (θ ^ 2 * r) - 1 - a * θ ^ 2 / 12 = 0 ∧ θ * (θ * C + 1) = 0
  · right
    obtain ⟨e1, e2, e3, e4⟩ := hp
    have hu0 : θ * C + 1 = 0 := (mul_eq_zero.mp e4).resolve_left hθ0
    refine ⟨?_, ?_, ?_⟩
    · by_contra hO0
      have k0 : ‖(0 : C7)‖ < 1 := by
        rw [norm_zero]
        exact zero_lt_one
      exact P2_phase hfib ia P.hX P.hX1 P.hD hβ hθ hθB P.h1 P.h2 P.h3 P.h4 P.h5 ca hu7 hO0 hΩ
        (z1 := 0) (z2 := 0) (z3 := 0) (z4 := 0) (by rw [mul_zero, e1]) (by rw [mul_zero, e2])
        (by rw [mul_zero, e3]) (by rw [mul_zero, e4]) k0 k0 k0 k0
    · linear_combination e1 + a * hu0
    · linear_combination e2 + a * (θ * C + 1 - 2) * hu0
  · left
    have q1 : IsRat (b - (1 - a + a * (θ * C + 1))) :=
      qb.sub ((isRat_one.sub qa).add (qa.mul ((qθ.mul qC).add isRat_one)))
    have q2 : IsRat (d - a * ((θ * C + 1 - 1) * (θ * C + 1 - 1))) :=
      qd.sub (qa.mul ((((qθ.mul qC).add isRat_one).sub isRat_one).mul
        (((qθ.mul qC).add isRat_one).sub isRat_one)))
    have q3 : IsRat (2 * a * (θ ^ 2 * r) - 1 - a * θ ^ 2 / 12) :=
      (((isRat_two.mul qa).mul ((qθ.pow 2).mul qr)).sub isRat_one).sub
        (isRat_div (qa.mul (qθ.pow 2)) isRat_twelve)
    have q4 : IsRat (θ * (θ * C + 1)) := qθ.mul ((qθ.mul qC).add isRat_one)
    obtain ⟨s, c1, c2, c3, c4, hs0, hs, b1, b2, b3, b4, k1, k2, k3, k4, hdir⟩ :=
      select_dir0 q1 q2 q3 q4 hp s1 s2 s3 s4
    obtain ⟨t0, e0, hT⟩ := P2_point hfib ia P.hX P.hX1 P.hD hβ hθ hθB P.h1 P.h2 P.h3 P.h4 P.h5
      ca hu7 hs0 hs hΩ b1 b2 b3 b4 k1 k2 k3 k4 hdir
    obtain ⟨t0', e0', hT'⟩ := P2_point hfib ia P'.hX P'.hX1 P'.hD hβ hθ hθB P'.h1 P'.h2 P'.h3
      P'.h4 P'.h5 ca hu7 hs0 hs hΩ' b1 b2 b3 b4 k1 k2 k3 k4 hdir
    have et : t0 = t0' := same_pt e0 e0'
    rw [← et] at hT'
    have hXX : ‖X - X'‖ < 1 := cg_trans hT (cg_symm hT')
    refine ⟨hXX, ?_⟩
    have hinv : ‖X⁻¹ - X'⁻¹‖ < 1 := inv_cg P.hX P'.hX hXX
    have e : Y - Y' = (Y - X⁻¹) + -(Y' - X'⁻¹) + (X⁻¹ - X'⁻¹) := by ring
    rw [e]
    exact FlatExtra.nlt_add (FlatExtra.nlt_add hΩ (small_neg hΩ')) hinv

/-! ## The sum family -/

/-- **Two places of a curve fibre of the sum family** (Lemma 23.8). -/
theorem sum_pair23 {a b d B C r θ : C7} {β : ℝ} {f : Fib} (hon : Norm23.onSum23 f = true)
    (hcv : curveE0 f 0 = true) (hu1 : f.u = 1) (hfa : f.a < 7) (qa : IsRat a) (qb : IsRat b)
    (qd : IsRat d) (qC : IsRat C) (qr : IsRat r) (qθ : IsRat θ) (ca : ‖a - (f.a : C7)‖ < 1)
    (cb : ‖b - (f.b : C7)‖ < 1) (cd : ‖d - (f.d : C7)‖ < 1) (hθB : θ * B = 1)
    (cv : ‖θ * C - (f.v : C7)‖ < 1) (cr : ‖θ ^ 2 * r - (f.rho : C7)‖ < 1) (hβ : 7 ≤ β)
    (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) {X Y X' Y' : C7}
    (P : PlaceHyp a b d B C r X Y) (P' : PlaceHyp a b d B C r X' Y') :
    (‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨ Y + 1 + X = 0 := by
  have ia := int_of_cong ca
  have ib := int_of_cong cb
  have idd := int_of_cong cd
  have i2 := norm_two_le
  -- the fibre
  have h := hon
  unfold Norm23.onSum23 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e1 : (f.d + f.a) % 7 = (1 + 2 * f.b) % 7 := of_decide_eq_true h1
  have ev : f.v = 1 := eq_of_beq h2
  have er : f.rho = 0 := eq_of_beq h3
  have hu : ‖θ * B - (f.u : C7)‖ < 1 := by
    rw [hθB, hu1, Nat.cast_one, sub_self, norm_zero]
    exact zero_lt_one
  have hβ1 : 1 < β := by linarith
  have hθ1 : ‖θ‖ < 1 := theta_lt_one hβ1 hθ
  have hθ0 : θ ≠ 0 := left_ne_zero_of_mul_eq_one hθB
  -- the normal coordinates are small
  have s1 : ‖d - (1 + 2 * b - a)‖ < 1 := by
    have c1 : ‖(d + a) - ((f.d : C7) + (f.a : C7))‖ < 1 := cg_add cd ca
    have c2 : ‖(1 + 2 * b) - (1 + 2 * (f.b : C7))‖ < 1 :=
      cg_add (cg_refl 1) (cg_mul (cg_refl 2) cb i2 (TPoint.norm_nat_le_one f.b))
    have c3 : ‖((f.d : C7) + (f.a : C7)) - (1 + 2 * (f.b : C7))‖ < 1 :=
      nat_cg e1 (by cast_ring)
    have e : d - (1 + 2 * b - a) = ((d + a) - ((f.d : C7) + (f.a : C7))) +
        (((f.d : C7) + (f.a : C7)) - (1 + 2 * (f.b : C7))) +
        -((1 + 2 * b) - (1 + 2 * (f.b : C7))) := by ring
    rw [e]
    exact FlatExtra.nlt_add (FlatExtra.nlt_add c1 c3) (by rw [norm_neg]; exact c2)
  have s2 : ‖θ * C - 1‖ < 1 := by
    have h := cv
    rw [ev, Nat.cast_one] at h
    exact h
  have s3 : ‖θ ^ 2 * r‖ < 1 := by
    have h := cr
    rw [er, Nat.cast_zero, sub_zero] at h
    exact h
  -- the transverse coordinate
  have hΩ : ∀ {U V : C7}, PlaceHyp a b d B C r U V → ‖V + 1 + U‖ < 1 := by
    intro U V Q
    have hE := E0_res_small ca cb cd hu cv cr Q.hX Q.hY Q.hD hβ hθ hB hC Q.h1 Q.h2 Q.h3
    have hc := curve_small hcv Q.hX.le Q.hY.le hE
    rw [eval_curve0, wC0, wC1] at hc
    exact Om_sum hc
  rcases h4 with h4 | h4
  · -- a non-flat fibre: the normal census of `Norm23`
    left
    have hm : (f.a, f.b) ∈ Norm23.sumFibs23 := mem_of_contains h4
    obtain ⟨s, c1, c2, c3, c4, hs0, hs, b1, b2, b3, b4, k1, k2, k3, k4, hdir⟩ :=
      select_dir (qd.sub ((isRat_one.add (isRat_two.mul qb)).sub qa))
        ((qθ.mul qC).sub isRat_one) ((qθ.pow 2).mul qr) qθ hθ0 s1 s2 s3 hθ1
    obtain ⟨t0, e0, hT⟩ := Norm23.sum_point_of Norm23.census_sum23 hm ia ib idd P.hX P.hX1
      P.hY.le P.hD hβ hθ hB hC hθB P.h1 P.h2 P.h3 P.h4 P.h5 ca cb hs0 hs (hΩ P) b1 b2 b3 b4
      k1 k2 k3 k4 hdir
    obtain ⟨t0', e0', hT'⟩ := Norm23.sum_point_of Norm23.census_sum23 hm ia ib idd P'.hX
      P'.hX1 P'.hY.le P'.hD hβ hθ hB hC hθB P'.h1 P'.h2 P'.h3 P'.h4 P'.h5 ca cb hs0 hs (hΩ P')
      b1 b2 b3 b4 k1 k2 k3 k4 hdir
    have et : t0 = t0' := same_pt e0 e0'
    rw [← et] at hT'
    have hXX : ‖X - X'‖ < 1 := cg_trans hT (cg_symm hT')
    refine ⟨hXX, ?_⟩
    have e : Y - Y' = (Y + 1 + X) + -(Y' + 1 + X') + -(X - X') := by ring
    rw [e]
    exact FlatExtra.nlt_add (FlatExtra.nlt_add (hΩ P) (small_neg (hΩ P'))) (small_neg hXX)
  · -- a flat fibre: the mixed census
    have hm : (f.a, f.b) ∈ Norm23.sumFlat23 := mem_of_contains h4
    rcases sumFlat_cases hm with hS1 | hS2
    · -- `S₁`
      have s1' : ‖d - (1 + a + 2 * (b - a))‖ < 1 := by
        have e : d - (1 + a + 2 * (b - a)) = d - (1 + 2 * b - a) := by ring
        rw [e]
        exact s1
      have s2' : ‖θ * C - 1 + θ / 2‖ < 1 := FlatExtra.nlt_add s2 (small_half hθ1)
      have s3' : ‖θ ^ 2 * r - θ ^ 2 / 12‖ < 1 := small_sub s3 (small_sq_div hθ1 norm_twelve)
      have su : ‖b - a‖ < 1 := by
        have e : b - a = (b - (f.b : C7)) - (a - (f.a : C7)) := by
          rw [hS1]
          ring
        rw [e]
        exact small_sub cb ca
      exact S1_core (mem_fibsS1 hfa) qa qb qd qC qr qθ ia ca hβ hθ hθB s1' s2' s3' su P P'
        (hΩ P) (hΩ P')
    · -- `S₂ = J(S₁)`
      obtain ⟨θ', hθB', hθk, hθn, hθd⟩ := scaleJ hθB hθ1
      have hθ' : ‖θ'‖ * β = 1 := by
        rw [hθn]
        exact hθ
      have qB : IsRat B := by
        rw [eq_inv_of_mul_eq_one_right hθB]
        exact qθ.inv
      have qθ' : IsRat θ' := by
        rw [hθd]
        exact ((isRat_div isRat_one isRat_two).sub qB).inv
      have hk : ‖θ / 2 - 1‖ = 1 := norm_k hθ1
      have hk2 : ‖(θ / 2 - 1) ^ 2‖ = 1 := by rw [norm_pow, hk, one_pow]
      have s1J : ‖(1 - d) - (1 + (1 - a) + 2 * (-b - (1 - a)))‖ < 1 := by
        have e : (1 - d) - (1 + (1 - a) + 2 * (-b - (1 - a))) = -(d - (1 + 2 * b - a)) := by
          ring
        rw [e]
        exact small_neg s1
      have s2J : ‖θ' * (1 / 2 - C) - 1 + θ' / 2‖ < 1 := by
        refine small_of_mul_unit hk (P := -(θ * C - 1) + θ / 2) ?_ ?_
        · linear_combination (1 - C) * hθk
        · exact FlatExtra.nlt_add (small_neg s2) (small_half hθ1)
      have s3J : ‖θ' ^ 2 * (1 / 6 - r) - θ' ^ 2 / 12‖ < 1 := by
        refine small_of_mul_unit hk2 (P := θ ^ 2 / 12 - θ ^ 2 * r) ?_ ?_
        · linear_combination (1 / 12 - r) * (θ' * (θ / 2 - 1) + θ) * hθk
        · exact small_sub (small_sq_div hθ1 norm_twelve) s3
      have suJ : ‖-b - (1 - a)‖ < 1 := by
        have c : ‖((f.b + 1 : ℕ) : C7) - (f.a : C7)‖ < 1 := cg_nat (by omega)
        have e : -b - (1 - a) =
            -((b - (f.b : C7)) - (a - (f.a : C7)) + (((f.b + 1 : ℕ) : C7) - (f.a : C7))) := by
          push_cast
          ring
        rw [e]
        exact small_neg (FlatExtra.nlt_add (small_sub cb ca) c)
      have hΩJ : ∀ {U V : C7}, PlaceHyp a b d B C r U V → ‖(-1 - V) + 1 + (-1 - U)‖ < 1 := by
        intro U V Q
        have e : (-1 - V) + 1 + (-1 - U) = -(V + 1 + U) := by ring
        rw [e]
        exact small_neg (hΩ Q)
      have ia' : ‖1 - a‖ ≤ 1 := FlatExtra.norm_one_sub_le_one ia
      rcases S1_core (mem_fibsS1 (Nat.mod_lt (8 - f.a) (by norm_num))) (isRat_one.sub qa)
          (isRat_neg qb)
          (isRat_one.sub qd) ((isRat_div isRat_one isRat_two).sub qC)
          ((isRat_div isRat_one isRat_six).sub qr) qθ' ia' (res_J hfa ca) hβ hθ' hθB' s1J s2J
          s3J suJ (placeJ P) (placeJ P') (hΩJ P) (hΩJ P') with ⟨hXX, hYY⟩ | hex
      · left
        refine ⟨?_, ?_⟩
        · have e : X - X' = -((-1 - X) - (-1 - X')) := by ring
          rw [e]
          exact small_neg hXX
        · have e : Y - Y' = -((-1 - Y) - (-1 - Y')) := by ring
          rw [e]
          exact small_neg hYY
      · right
        linear_combination -hex

/-! ## The product family -/

/-- **Two places of a curve fibre of the product family** (Lemma 23.8). -/
theorem prod_pair23 {a b d B C r θ : C7} {β : ℝ} {f : Fib} (hon : Norm23.onProd23 f = true)
    (hcv : curveE0 f 1 = true) (hu1 : f.u = 1) (qa : IsRat a) (qb : IsRat b) (qd : IsRat d)
    (qC : IsRat C) (qr : IsRat r) (qθ : IsRat θ) (ca : ‖a - (f.a : C7)‖ < 1)
    (cb : ‖b - (f.b : C7)‖ < 1) (cd : ‖d - (f.d : C7)‖ < 1) (hθB : θ * B = 1)
    (cv : ‖θ * C - (f.v : C7)‖ < 1) (cr : ‖θ ^ 2 * r - (f.rho : C7)‖ < 1) (hβ : 7 ≤ β)
    (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) {X Y X' Y' : C7}
    (P : PlaceHyp a b d B C r X Y) (P' : PlaceHyp a b d B C r X' Y') :
    (‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨
      (X * Y = 1 ∧ (a * d - b ^ 2 = -1 ∨ (b = 1 - a ∧ d = a))) := by
  have ia := int_of_cong ca
  have ib := int_of_cong cb
  have idd := int_of_cong cd
  have iv : ‖θ * C‖ ≤ 1 := int_of_cong cv
  have i2 := norm_two_le
  have na : ‖(f.a : C7)‖ ≤ 1 := TPoint.norm_nat_le_one f.a
  have nv : ‖(f.v : C7)‖ ≤ 1 := TPoint.norm_nat_le_one f.v
  have nr : ‖(f.rho : C7)‖ ≤ 1 := TPoint.norm_nat_le_one f.rho
  -- the fibre
  have h := hon
  unfold Norm23.onProd23 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e1 : f.b % 7 = (1 + f.a * f.v) % 7 := of_decide_eq_true h1
  have e2 : f.d % 7 = (f.a * f.v * f.v) % 7 := of_decide_eq_true h2
  have e3 : (2 * f.a * f.rho) % 7 = 1 := of_decide_eq_true h3
  have e3' : (2 * f.a * f.rho) % 7 = 1 % 7 := e3.trans (by decide)
  have hu : ‖θ * B - (f.u : C7)‖ < 1 := by
    rw [hθB, hu1, Nat.cast_one, sub_self, norm_zero]
    exact zero_lt_one
  have hβ1 : 1 < β := by linarith
  have hθ1 : ‖θ‖ < 1 := theta_lt_one hβ1 hθ
  have hθ0 : θ ≠ 0 := left_ne_zero_of_mul_eq_one hθB
  have hX0 : ∀ {U V : C7}, PlaceHyp a b d B C r U V → U ≠ 0 := by
    intro U V Q e
    have h := Q.hX
    rw [e, norm_zero] at h
    exact zero_ne_one h
  -- the scalar coordinate
  have s3 : ‖2 * a * (θ ^ 2 * r) - 1‖ < 1 := by
    have c2 : ‖2 * a * (θ ^ 2 * r) - 2 * (f.a : C7) * (f.rho : C7)‖ < 1 :=
      cg_mul (cg_mul (cg_refl 2) ca i2 na) cr (int_mul i2 ia) nr
    have c3 : ‖2 * (f.a : C7) * (f.rho : C7) - 1‖ < 1 := nat_cg e3' (by cast_ring)
    have e : 2 * a * (θ ^ 2 * r) - 1 =
        (2 * a * (θ ^ 2 * r) - 2 * (f.a : C7) * (f.rho : C7)) +
        (2 * (f.a : C7) * (f.rho : C7) - 1) := by ring
    rw [e]
    exact FlatExtra.nlt_add c2 c3
  -- the transverse coordinate
  have hΩ : ∀ {U V : C7}, PlaceHyp a b d B C r U V → ‖V - U⁻¹‖ < 1 := by
    intro U V Q
    have hE := E0_res_small ca cb cd hu cv cr Q.hX Q.hY Q.hD hβ hθ hB hC Q.h1 Q.h2 Q.h3
    have hc := curve_small hcv Q.hX.le Q.hY.le hE
    rw [eval_curve1, wC0, wC1] at hc
    exact Om_prod Q.hX hc
  have hcurve : ∀ {U V : C7}, PlaceHyp a b d B C r U V → V - U⁻¹ = 0 → U * V = 1 := by
    intro U V Q e
    rw [sub_eq_zero.mp e]
    exact mul_inv_cancel₀ (hX0 Q)
  rcases h4 with h4 | h4
  · -- a non-flat fibre: the normal census of `Norm23`
    left
    have hm : (f.a, f.v) ∈ Norm23.prodFibs23 := mem_of_contains h4
    have s1 : ‖b - (1 + a * (θ * C))‖ < 1 := by
      have c2 : ‖(1 + a * (θ * C)) - (1 + (f.a : C7) * (f.v : C7))‖ < 1 :=
        cg_add (cg_refl 1) (cg_mul ca cv ia nv)
      have c3 : ‖(f.b : C7) - (1 + (f.a : C7) * (f.v : C7))‖ < 1 := nat_cg e1 (by cast_ring)
      have e : b - (1 + a * (θ * C)) = (b - (f.b : C7)) +
          ((f.b : C7) - (1 + (f.a : C7) * (f.v : C7))) +
          -((1 + a * (θ * C)) - (1 + (f.a : C7) * (f.v : C7))) := by ring
      rw [e]
      exact FlatExtra.nlt_add (FlatExtra.nlt_add cb c3) (by rw [norm_neg]; exact c2)
    have s2 : ‖d - a * (θ * C * (θ * C))‖ < 1 := by
      have nvv : ‖(f.v : C7) * (f.v : C7)‖ ≤ 1 := int_mul nv nv
      have c2 : ‖a * (θ * C * (θ * C)) - (f.a : C7) * ((f.v : C7) * (f.v : C7))‖ < 1 :=
        cg_mul ca (cg_mul cv cv iv nv) ia nvv
      have c3 : ‖(f.d : C7) - (f.a : C7) * ((f.v : C7) * (f.v : C7))‖ < 1 :=
        nat_cg e2 (by cast_ring)
      have e : d - a * (θ * C * (θ * C)) = (d - (f.d : C7)) +
          ((f.d : C7) - (f.a : C7) * ((f.v : C7) * (f.v : C7))) +
          -(a * (θ * C * (θ * C)) - (f.a : C7) * ((f.v : C7) * (f.v : C7))) := by ring
      rw [e]
      exact FlatExtra.nlt_add (FlatExtra.nlt_add cd c3) (by rw [norm_neg]; exact c2)
    obtain ⟨s, c1, c2, c3, c4, hs0, hs, b1, b2, b3, b4, k1, k2, k3, k4, hdir⟩ :=
      select_dir (qb.sub (isRat_one.add (qa.mul (qθ.mul qC))))
        (qd.sub (qa.mul ((qθ.mul qC).mul (qθ.mul qC))))
        (((isRat_two.mul qa).mul ((qθ.pow 2).mul qr)).sub isRat_one) qθ hθ0 s1 s2 s3 hθ1
    obtain ⟨t0, e0, hT⟩ := Norm23.prod_point_of Norm23.census_prod23 hm ia ib idd P.hX P.hX1
      P.hY.le P.hD hβ hθ hB hC hθB P.h1 P.h2 P.h3 P.h4 P.h5 ca cv hs0 hs (hΩ P) b1 b2 b3 b4
      k1 k2 k3 k4 hdir
    obtain ⟨t0', e0', hT'⟩ := Norm23.prod_point_of Norm23.census_prod23 hm ia ib idd P'.hX
      P'.hX1 P'.hY.le P'.hD hβ hθ hB hC hθB P'.h1 P'.h2 P'.h3 P'.h4 P'.h5 ca cv hs0 hs (hΩ P')
      b1 b2 b3 b4 k1 k2 k3 k4 hdir
    have et : t0 = t0' := same_pt e0 e0'
    rw [← et] at hT'
    have hXX : ‖X - X'‖ < 1 := cg_trans hT (cg_symm hT')
    refine ⟨hXX, ?_⟩
    have hinv : ‖X⁻¹ - X'⁻¹‖ < 1 := inv_cg P.hX P'.hX hXX
    have e : Y - Y' = (Y - X⁻¹) + -(Y' - X'⁻¹) + (X⁻¹ - X'⁻¹) := by ring
    rw [e]
    exact FlatExtra.nlt_add (FlatExtra.nlt_add (hΩ P) (small_neg (hΩ P'))) hinv
  · -- a flat fibre: the mixed census
    have hm : (f.a, f.v) ∈ Norm23.prodFlat23 := mem_of_contains h4
    obtain ⟨hv, hfib⟩ := prodFlat_cases hm
    have s3' : ‖2 * a * (θ ^ 2 * r) - 1 - a * θ ^ 2 / 12‖ < 1 :=
      small_sub s3 (small_aθ ia hθ1 norm_twelve)
    rcases hv with hv | hv
    · -- `P₁`: `v ≡ 0`
      have e1' : f.b % 7 = 1 % 7 := by
        rw [hv] at e1
        omega
      have e2' : f.d % 7 = 0 := by
        rw [hv] at e2
        omega
      have hv0 : ‖θ * C‖ < 1 := by
        have h := cv
        rw [hv, Nat.cast_zero, sub_zero] at h
        exact h
      have su : ‖θ * C - θ‖ < 1 := small_sub hv0 hθ1
      have s1 : ‖b - (1 + a * (θ * C - θ))‖ < 1 := by
        have c : ‖(f.b : C7) - ((1 : ℕ) : C7)‖ < 1 := cg_nat e1'
        have e : b - (1 + a * (θ * C - θ)) =
            (b - (f.b : C7)) + ((f.b : C7) - ((1 : ℕ) : C7)) - a * (θ * C - θ) := by
          push_cast
          ring
        rw [e]
        exact small_sub (FlatExtra.nlt_add cb c) (small_mul_int ia su)
      have s2 : ‖d - a * ((θ * C - θ) * (θ * C - θ))‖ < 1 := by
        have e : d - a * ((θ * C - θ) * (θ * C - θ)) =
            (d - (f.d : C7)) + (f.d : C7) - a * ((θ * C - θ) * (θ * C - θ)) := by ring
        rw [e]
        exact small_sub (FlatExtra.nlt_add cd (small_nat e2'))
          (small_mul_int ia (small_mul_int su.le su))
      rcases P1_core hfib qa qb qd qC qr qθ ia ca hβ hθ hθB s1 s2 s3' su P P' (hΩ P) (hΩ P')
        with hag | ⟨hex, hΔ⟩
      · exact Or.inl hag
      · exact Or.inr ⟨hcurve P hex, Or.inl hΔ⟩
    · -- `P₂`: `v ≡ -1`
      have e1' : (f.b + f.a) % 7 = 1 % 7 := by
        rw [hv] at e1
        omega
      have e2' : f.d % 7 = f.a % 7 := by
        rw [hv] at e2
        omega
      have hv1 : ‖θ * C + 1‖ < 1 := by
        have h := cv
        rw [hv] at h
        have e : θ * C + 1 = (θ * C - ((6 : ℕ) : C7)) + ((7 : ℕ) : C7) := by
          push_cast
          ring
        rw [e]
        exact FlatExtra.nlt_add h (small_nat (by norm_num))
      have s1 : ‖b - (1 - a + a * (θ * C + 1))‖ < 1 := by
        have c : ‖((f.b + f.a : ℕ) : C7) - ((1 : ℕ) : C7)‖ < 1 := cg_nat e1'
        have e : b - (1 - a + a * (θ * C + 1)) =
            (b - (f.b : C7)) + (a - (f.a : C7)) + (((f.b + f.a : ℕ) : C7) - ((1 : ℕ) : C7)) -
              a * (θ * C + 1) := by
          push_cast
          ring
        rw [e]
        exact small_sub (FlatExtra.nlt_add (FlatExtra.nlt_add cb ca) c) (small_mul_int ia hv1)
      have s2 : ‖d - a * ((θ * C + 1 - 1) * (θ * C + 1 - 1))‖ < 1 := by
        have c : ‖(f.d : C7) - (f.a : C7)‖ < 1 := cg_nat e2'
        have i1 : ‖θ * C - 1‖ ≤ 1 := by
          rw [sub_eq_add_neg]
          exact FlatExtra.nle_add iv (le_of_eq (by rw [norm_neg, norm_one]))
        have e : d - a * ((θ * C + 1 - 1) * (θ * C + 1 - 1)) =
            (d - (f.d : C7)) - (a - (f.a : C7)) + ((f.d : C7) - (f.a : C7)) -
              a * ((θ * C - 1) * (θ * C + 1)) := by ring
        rw [e]
        exact small_sub (FlatExtra.nlt_add (small_sub cd ca) c)
          (small_mul_int ia (small_mul_int i1 hv1))
      rcases P2_core hfib qa qb qd qC qr qθ ia ca hβ hθ hθB s1 s2 s3' hv1 P P' (hΩ P) (hΩ P')
        with hag | ⟨hex, hb, hd⟩
      · exact Or.inl hag
      · exact Or.inr ⟨hcurve P hex, Or.inr ⟨hb, hd⟩⟩

/-! ## The dual-sum family -/

/-- **Two places of a curve fibre of the dual-sum family** (Lemma 23.8). -/
theorem dual_pair23 {a b d B C r θ : C7} {β : ℝ} {f : Fib} (hon : Norm23.onDual23 f = true)
    (hcv : curveE0 f 2 = true) (hu1 : f.u = 1) (hfa : f.a < 7) (qa : IsRat a) (qb : IsRat b)
    (qd : IsRat d) (qC : IsRat C) (qr : IsRat r) (qθ : IsRat θ) (ca : ‖a - (f.a : C7)‖ < 1)
    (cb : ‖b - (f.b : C7)‖ < 1) (cd : ‖d - (f.d : C7)‖ < 1) (hθB : θ * B = 1)
    (cv : ‖θ * C - (f.v : C7)‖ < 1) (cr : ‖θ ^ 2 * r - (f.rho : C7)‖ < 1) (hβ : 7 ≤ β)
    (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) {X Y X' Y' : C7}
    (P : PlaceHyp a b d B C r X Y) (P' : PlaceHyp a b d B C r X' Y') :
    (‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨ (1 + X) * (1 + Y) = 1 := by
  have ia := int_of_cong ca
  have ib := int_of_cong cb
  have idd := int_of_cong cd
  have iv : ‖θ * C‖ ≤ 1 := int_of_cong cv
  have i2 := norm_two_le
  have na : ‖(f.a : C7)‖ ≤ 1 := TPoint.norm_nat_le_one f.a
  have nv : ‖(f.v : C7)‖ ≤ 1 := TPoint.norm_nat_le_one f.v
  have nr : ‖(f.rho : C7)‖ ≤ 1 := TPoint.norm_nat_le_one f.rho
  -- the fibre
  have h := hon
  unfold Norm23.onDual23 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e1 : (f.b + 1 + f.v) % 7 = (f.v * f.a) % 7 := of_decide_eq_true h1
  have e2 : (f.d + f.v * f.v) % 7 = (1 + f.v * f.v * f.a) % 7 := of_decide_eq_true h2
  have e3 : (2 * f.a * f.rho) % 7 = (1 + 2 * f.rho) % 7 := of_decide_eq_true h3
  have hu : ‖θ * B - (f.u : C7)‖ < 1 := by
    rw [hθB, hu1, Nat.cast_one, sub_self, norm_zero]
    exact zero_lt_one
  have hβ1 : 1 < β := by linarith
  have hθ1 : ‖θ‖ < 1 := theta_lt_one hβ1 hθ
  have hθ0 : θ ≠ 0 := left_ne_zero_of_mul_eq_one hθB
  have cvv : ‖θ * C * (θ * C) - (f.v : C7) * (f.v : C7)‖ < 1 := cg_mul cv cv iv nv
  -- the scalar coordinate: `2 (a - 1) ρ ≡ 1`
  have s3 : ‖2 * (a - 1) * (θ ^ 2 * r) - 1‖ < 1 := by
    have c1 : ‖2 * a * (θ ^ 2 * r) - 2 * (f.a : C7) * (f.rho : C7)‖ < 1 :=
      cg_mul (cg_mul (cg_refl 2) ca i2 na) cr (int_mul i2 ia) nr
    have c2 : ‖(1 + 2 * (θ ^ 2 * r)) - (1 + 2 * (f.rho : C7))‖ < 1 :=
      cg_add (cg_refl 1) (cg_mul (cg_refl 2) cr i2 nr)
    have c3 : ‖2 * (f.a : C7) * (f.rho : C7) - (1 + 2 * (f.rho : C7))‖ < 1 :=
      nat_cg e3 (by cast_ring)
    have e : 2 * (a - 1) * (θ ^ 2 * r) - 1 =
        (2 * a * (θ ^ 2 * r) - 2 * (f.a : C7) * (f.rho : C7)) +
        (2 * (f.a : C7) * (f.rho : C7) - (1 + 2 * (f.rho : C7))) +
        -((1 + 2 * (θ ^ 2 * r)) - (1 + 2 * (f.rho : C7))) := by ring
    rw [e]
    exact FlatExtra.nlt_add (FlatExtra.nlt_add c1 c3) (by rw [norm_neg]; exact c2)
  -- the transverse coordinate
  have hΩ : ∀ {U V : C7}, PlaceHyp a b d B C r U V → ‖V - ((U + 1)⁻¹ - 1)‖ < 1 := by
    intro U V Q
    have hE := E0_res_small ca cb cd hu cv cr Q.hX Q.hY Q.hD hβ hθ hB hC Q.h1 Q.h2 Q.h3
    have hc := curve_small hcv Q.hX.le Q.hY.le hE
    rw [eval_curve2, wC0, wC1] at hc
    exact Om_dual Q.hX1 hc
  rcases h4 with h4 | h4
  · -- a non-flat fibre: the normal census of `Norm23`
    left
    have hm : (f.a, f.v) ∈ Norm23.dualFibs23 := mem_of_contains h4
    have s1 : ‖b - (θ * C * (a - 1) - 1)‖ < 1 := by
      have c1 : ‖(b + 1 + θ * C) - ((f.b : C7) + 1 + (f.v : C7))‖ < 1 :=
        cg_add (cg_add cb (cg_refl 1)) cv
      have c2 : ‖θ * C * a - (f.v : C7) * (f.a : C7)‖ < 1 := cg_mul cv ca iv na
      have c3 : ‖((f.b : C7) + 1 + (f.v : C7)) - (f.v : C7) * (f.a : C7)‖ < 1 :=
        nat_cg e1 (by cast_ring)
      have e : b - (θ * C * (a - 1) - 1) =
          ((b + 1 + θ * C) - ((f.b : C7) + 1 + (f.v : C7))) +
          (((f.b : C7) + 1 + (f.v : C7)) - (f.v : C7) * (f.a : C7)) +
          -(θ * C * a - (f.v : C7) * (f.a : C7)) := by ring
      rw [e]
      exact FlatExtra.nlt_add (FlatExtra.nlt_add c1 c3) (by rw [norm_neg]; exact c2)
    have s2 : ‖d - (1 + θ * C * (θ * C) * (a - 1))‖ < 1 := by
      have c1 : ‖(d + θ * C * (θ * C)) - ((f.d : C7) + (f.v : C7) * (f.v : C7))‖ < 1 :=
        cg_add cd cvv
      have c2 : ‖(1 + θ * C * (θ * C) * a) - (1 + (f.v : C7) * (f.v : C7) * (f.a : C7))‖ < 1 :=
        cg_add (cg_refl 1) (cg_mul cvv ca (int_mul iv iv) na)
      have c3 : ‖((f.d : C7) + (f.v : C7) * (f.v : C7)) -
          (1 + (f.v : C7) * (f.v : C7) * (f.a : C7))‖ < 1 := nat_cg e2 (by cast_ring)
      have e : d - (1 + θ * C * (θ * C) * (a - 1)) =
          ((d + θ * C * (θ * C)) - ((f.d : C7) + (f.v : C7) * (f.v : C7))) +
          (((f.d : C7) + (f.v : C7) * (f.v : C7)) -
            (1 + (f.v : C7) * (f.v : C7) * (f.a : C7))) +
          -((1 + θ * C * (θ * C) * a) - (1 + (f.v : C7) * (f.v : C7) * (f.a : C7))) := by
        ring
      rw [e]
      exact FlatExtra.nlt_add (FlatExtra.nlt_add c1 c3) (by rw [norm_neg]; exact c2)
    obtain ⟨s, c1, c2, c3, c4, hs0, hs, b1, b2, b3, b4, k1, k2, k3, k4, hdir⟩ :=
      select_dir (qb.sub (((qθ.mul qC).mul (qa.sub isRat_one)).sub isRat_one))
        (qd.sub (isRat_one.add (((qθ.mul qC).mul (qθ.mul qC)).mul (qa.sub isRat_one))))
        (((isRat_two.mul (qa.sub isRat_one)).mul ((qθ.pow 2).mul qr)).sub isRat_one) qθ hθ0
        s1 s2 s3 hθ1
    obtain ⟨t0, e0, hT⟩ := Norm23.dual_point_of Norm23.census_dual23 hm ia ib idd P.hX P.hX1
      P.hY.le P.hD hβ hθ hB hC hθB P.h1 P.h2 P.h3 P.h4 P.h5 ca cv hs0 hs (hΩ P) b1 b2 b3 b4
      k1 k2 k3 k4 hdir
    obtain ⟨t0', e0', hT'⟩ := Norm23.dual_point_of Norm23.census_dual23 hm ia ib idd P'.hX
      P'.hX1 P'.hY.le P'.hD hβ hθ hB hC hθB P'.h1 P'.h2 P'.h3 P'.h4 P'.h5 ca cv hs0 hs (hΩ P')
      b1 b2 b3 b4 k1 k2 k3 k4 hdir
    have et : t0 = t0' := same_pt e0 e0'
    rw [← et] at hT'
    have hTT : ‖(X + 1) - (X' + 1)‖ < 1 := cg_trans hT (cg_symm hT')
    have hXX : ‖X - X'‖ < 1 := by
      have e : X - X' = (X + 1) - (X' + 1) := by ring
      rw [e]
      exact hTT
    refine ⟨hXX, ?_⟩
    have n1 : ‖X + 1‖ = 1 := by
      rw [add_comm]
      exact P.hX1
    have n1' : ‖X' + 1‖ = 1 := by
      rw [add_comm]
      exact P'.hX1
    have hinv : ‖(X + 1)⁻¹ - (X' + 1)⁻¹‖ < 1 := inv_cg n1 n1' hTT
    have e : Y - Y' = (Y - ((X + 1)⁻¹ - 1)) + -(Y' - ((X' + 1)⁻¹ - 1)) +
        ((X + 1)⁻¹ - (X' + 1)⁻¹) := by ring
    rw [e]
    exact FlatExtra.nlt_add (FlatExtra.nlt_add (hΩ P) (small_neg (hΩ P'))) hinv
  · -- a flat fibre: `J` and the mixed census of `P₁` or `P₂`
    have hm : (f.a, f.v) ∈ Norm23.dualFlat23 := mem_of_contains h4
    obtain ⟨hv, hfib⟩ := dualFlat_cases hm
    obtain ⟨θ', hθB', hθk, hθn, hθd⟩ := scaleJ hθB hθ1
    have hθ' : ‖θ'‖ * β = 1 := by
      rw [hθn]
      exact hθ
    have qB : IsRat B := by
      rw [eq_inv_of_mul_eq_one_right hθB]
      exact qθ.inv
    have qθ' : IsRat θ' := by
      rw [hθd]
      exact ((isRat_div isRat_one isRat_two).sub qB).inv
    have hk : ‖θ / 2 - 1‖ = 1 := norm_k hθ1
    have hk2 : ‖(θ / 2 - 1) ^ 2‖ = 1 := by rw [norm_pow, hk, one_pow]
    have ia' : ‖1 - a‖ ≤ 1 := FlatExtra.norm_one_sub_le_one ia
    have ca' := res_J hfa ca
    have qa' : IsRat (1 - a) := isRat_one.sub qa
    have qb' : IsRat (-b) := isRat_neg qb
    have qd' : IsRat (1 - d) := isRat_one.sub qd
    have qC' : IsRat (1 / 2 - C) := (isRat_div isRat_one isRat_two).sub qC
    have qr' : IsRat (1 / 6 - r) := (isRat_div isRat_one isRat_six).sub qr
    -- the reflected scalar coordinate
    have s3J : ‖2 * (1 - a) * (θ' ^ 2 * (1 / 6 - r)) - 1 - (1 - a) * θ' ^ 2 / 12‖ < 1 := by
      refine small_of_mul_unit hk2
        (P := (2 * (a - 1) * (θ ^ 2 * r) - 1) + θ - a * θ ^ 2 / 4) ?_ ?_
      · linear_combination (1 - a) * (2 * (1 / 6 - r) - 1 / 12) * (θ' * (θ / 2 - 1) + θ) * hθk
      · exact small_sub (FlatExtra.nlt_add s3 hθ1) (small_aθ ia hθ1 norm_four)
    -- the reflected transverse coordinate
    have hΩJ : ∀ {U V : C7}, PlaceHyp a b d B C r U V → ‖(-1 - V) - (-1 - U)⁻¹‖ < 1 := by
      intro U V Q
      have e : (-1 - V) - (-1 - U)⁻¹ = -(V - ((U + 1)⁻¹ - 1)) := by
        rw [show (-1 - U) = -(U + 1) by ring, inv_neg]
        ring
      rw [e]
      exact small_neg (hΩ Q)
    have hcurve : ∀ {U V : C7}, PlaceHyp a b d B C r U V → (-1 - V) - (-1 - U)⁻¹ = 0 →
        (1 + U) * (1 + V) = 1 := by
      intro U V Q e0
      have hU1 : U + 1 ≠ 0 := by
        intro e
        have h := Q.hX1
        rw [add_comm, e, norm_zero] at h
        exact zero_ne_one h
      have e : (-1 - V) - (-1 - U)⁻¹ = -(V - ((U + 1)⁻¹ - 1)) := by
        rw [show (-1 - U) = -(U + 1) by ring, inv_neg]
        ring
      rw [e, neg_eq_zero, sub_eq_zero] at e0
      rw [e0]
      have e2 : (1 + U) * (1 + ((U + 1)⁻¹ - 1)) = (U + 1) * (U + 1)⁻¹ := by ring
      rw [e2, mul_inv_cancel₀ hU1]
    have back : ∀ {U V : C7}, ‖(-1 - X) - (-1 - U)‖ < 1 → ‖(-1 - Y) - (-1 - V)‖ < 1 →
        ‖X - U‖ < 1 ∧ ‖Y - V‖ < 1 := by
      intro U V hU hV
      refine ⟨?_, ?_⟩
      · have e : X - U = -((-1 - X) - (-1 - U)) := by ring
        rw [e]
        exact small_neg hU
      · have e : Y - V = -((-1 - Y) - (-1 - V)) := by ring
        rw [e]
        exact small_neg hV
    rcases hv with hv | hv
    · -- `D₁ = J(P₁)`: `v ≡ 0`
      have e1' : (f.b + 1) % 7 = 0 := by
        rw [hv] at e1
        omega
      have e2' : f.d % 7 = 1 % 7 := by
        rw [hv] at e2
        omega
      have hv0 : ‖θ * C‖ < 1 := by
        have h := cv
        rw [hv, Nat.cast_zero, sub_zero] at h
        exact h
      have suJ : ‖θ' * (1 / 2 - C) - θ'‖ < 1 := by
        refine small_of_mul_unit hk (P := -(θ / 2 + θ * C)) ?_ ?_
        · linear_combination (1 / 2 - C - 1) * hθk
        · exact small_neg (FlatExtra.nlt_add (small_half hθ1) hv0)
      have s1J : ‖-b - (1 + (1 - a) * (θ' * (1 / 2 - C) - θ'))‖ < 1 := by
        have c : ‖b + 1‖ < 1 := by
          have e : b + 1 = (b - (f.b : C7)) + ((f.b + 1 : ℕ) : C7) := by
            push_cast
            ring
          rw [e]
          exact FlatExtra.nlt_add cb (small_nat e1')
        have e : -b - (1 + (1 - a) * (θ' * (1 / 2 - C) - θ')) =
            -(b + 1) - (1 - a) * (θ' * (1 / 2 - C) - θ') := by ring
        rw [e]
        exact small_sub (small_neg c) (small_mul_int ia' suJ)
      have s2J : ‖(1 - d) - (1 - a) * ((θ' * (1 / 2 - C) - θ') * (θ' * (1 / 2 - C) - θ'))‖ < 1 := by
        have c : ‖(f.d : C7) - ((1 : ℕ) : C7)‖ < 1 := cg_nat e2'
        have e : (1 - d) - (1 - a) * ((θ' * (1 / 2 - C) - θ') * (θ' * (1 / 2 - C) - θ')) =
            -((d - (f.d : C7)) + ((f.d : C7) - ((1 : ℕ) : C7))) -
              (1 - a) * ((θ' * (1 / 2 - C) - θ') * (θ' * (1 / 2 - C) - θ')) := by
          push_cast
          ring
        rw [e]
        exact small_sub (small_neg (FlatExtra.nlt_add cd c))
          (small_mul_int ia' (small_mul_int suJ.le suJ))
      rcases P1_core hfib qa' qb' qd' qC' qr' qθ' ia' ca' hβ hθ' hθB' s1J s2J s3J suJ
          (placeJ P) (placeJ P') (hΩJ P) (hΩJ P') with ⟨hXX, hYY⟩ | ⟨hex, -⟩
      · exact Or.inl (back hXX hYY)
      · exact Or.inr (hcurve P hex)
    · -- `D₂ = J(P₂)`: `v ≡ -1`
      have e1' : (f.b + f.a) % 7 = 0 := by
        rw [hv] at e1
        omega
      have e2' : f.d % 7 = f.a % 7 := by
        rw [hv] at e2
        omega
      have hv1 : ‖θ * C + 1‖ < 1 := by
        have h := cv
        rw [hv] at h
        have e : θ * C + 1 = (θ * C - ((6 : ℕ) : C7)) + ((7 : ℕ) : C7) := by
          push_cast
          ring
        rw [e]
        exact FlatExtra.nlt_add h (small_nat (by norm_num))
      have suJ : ‖θ' * (1 / 2 - C) + 1‖ < 1 := by
        refine small_of_mul_unit hk (P := θ - (θ * C + 1)) ?_ ?_
        · linear_combination (1 / 2 - C) * hθk
        · exact small_sub hθ1 hv1
      have s1J : ‖-b - (1 - (1 - a) + (1 - a) * (θ' * (1 / 2 - C) + 1))‖ < 1 := by
        have c : ‖b + a‖ < 1 := by
          have e : b + a = (b - (f.b : C7)) + (a - (f.a : C7)) + ((f.b + f.a : ℕ) : C7) := by
            push_cast
            ring
          rw [e]
          exact FlatExtra.nlt_add (FlatExtra.nlt_add cb ca) (small_nat e1')
        have e : -b - (1 - (1 - a) + (1 - a) * (θ' * (1 / 2 - C) + 1)) =
            -(b + a) - (1 - a) * (θ' * (1 / 2 - C) + 1) := by ring
        rw [e]
        exact small_sub (small_neg c) (small_mul_int ia' suJ)
      have s2J : ‖(1 - d) - (1 - a) * ((θ' * (1 / 2 - C) + 1 - 1) *
          (θ' * (1 / 2 - C) + 1 - 1))‖ < 1 := by
        have c : ‖(f.d : C7) - (f.a : C7)‖ < 1 := cg_nat e2'
        have i2' : ‖θ' * (1 / 2 - C) + 1 - 2‖ ≤ 1 := by
          rw [sub_eq_add_neg]
          exact FlatExtra.nle_add suJ.le (by rw [norm_neg]; exact norm_two_le)
        have e : (1 - d) - (1 - a) * ((θ' * (1 / 2 - C) + 1 - 1) * (θ' * (1 / 2 - C) + 1 - 1)) =
            ((a - (f.a : C7)) - (d - (f.d : C7)) - ((f.d : C7) - (f.a : C7))) -
              (1 - a) * ((θ' * (1 / 2 - C) + 1) * (θ' * (1 / 2 - C) + 1 - 2)) := by ring
        rw [e]
        exact small_sub (small_sub (small_sub ca cd) c)
          (small_mul_int ia' (small_mul_int' suJ i2'))
      rcases P2_core hfib qa' qb' qd' qC' qr' qθ' ia' ca' hβ hθ' hθB' s1J s2J s3J suJ
          (placeJ P) (placeJ P') (hΩJ P) (hΩJ P') with ⟨hXX, hYY⟩ | ⟨hex, -⟩
      · exact Or.inl (back hXX hYY)
      · exact Or.inr (hcurve P hex)

end NahmDR.Pair23
