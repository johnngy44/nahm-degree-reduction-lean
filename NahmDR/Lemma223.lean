import NahmDR.Norm22Fam
import NahmDR.Unit22
import NahmDR.UCapFacts

/-!
# Lemma 22.3: the determinant-unit contribution is at most one

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 22.4-22.5:

> Lemma 22.3. For a regular matrix with a shift pole and the first five coefficient conditions,
> the total determinant-unit contribution to `[K : ℚ]` is at most one.

The matrix `(a b; b d)` and the shifts `B, C` are rational, `a, b, d` are integral at `7` with
residues `a₀, b₀, d₀`, the residue matrix is regular (`Cen22.regular`), and the shift has a pole:
`max(‖B‖, ‖C‖) ≥ 7`. The coefficient conditions are `λ₁ = r` (rational) and `λ₂ = … = λ₅ = 0`.

`det_unit_embeddings_le_one`: `K = ℚ(x, y)` has at most one embedding into `ℚ̄₇` at which
`x, 1 - x, y, 1 - y` and `D` are units.

Proof. All data of the chart are rational, so they are the same at every place:

* `θ = 1/B` (if `‖C‖ ≤ ‖B‖`) or `θ = 1/C`; the direction `(θB, θC)` has the residue `(1, v₀)` or
  `(0, 1)`; `ρ = θ² r` is integral (`rho_int`) with residue `r₀`.
* If the fibre `(a₀, b₀, d₀, u₀, v₀, r₀)` is not a curve fibre, the leading census
  (`Cen22.leading_point`) gives one residue point `(X, Y)`.
* A curve fibre has `u₀ = 1` and lies on the sum, product or dual-sum family, and `E₀` is the
  curve of the family modulo `7` (`Norm22Data.curveChk_ok`). The normal coordinates are rational
  and small; `select_dir` chooses the first one of largest norm as the scale, and the residues of
  the quotients are a normalized direction. The normal census (`Norm22.sum_point`,
  `prod_point`, `dual_point`) gives the residue `t₀` of `T`, the same at all places; the
  transverse coordinate `Ω` is small, so the residue of `Y` is determined too
  (`sum_pair`, `prod_pair`, `dual_pair`).

So any two determinant-unit places have the same residues of `X` and `Y` (`place_pair`), and
`Unit22.unit_embeddings_le_one` (uniqueness of the lift from the Nahm equations) finishes.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.Norm22

namespace NahmDR.Lemma223

/-- Close an identity between casts of natural-number expressions. -/
macro "cast_ring" : tactic => `(tactic| first | (push_cast; ring) | push_cast)

/-! ## Congruences modulo the maximal ideal -/

theorem cg_refl (x : C7) : ‖x - x‖ < 1 := by
  rw [sub_self, norm_zero]
  exact zero_lt_one

theorem cg_symm {x y : C7} (h : ‖x - y‖ < 1) : ‖y - x‖ < 1 := by
  rw [norm_sub_rev]
  exact h

theorem cg_trans {x y z : C7} (h1 : ‖x - y‖ < 1) (h2 : ‖y - z‖ < 1) : ‖x - z‖ < 1 := by
  have e : x - z = (x - y) + (y - z) := by ring
  rw [e]
  exact FlatExtra.nlt_add h1 h2

theorem cg_add {x x' y y' : C7} (h1 : ‖x - x'‖ < 1) (h2 : ‖y - y'‖ < 1) :
    ‖(x + y) - (x' + y')‖ < 1 := by
  have e : (x + y) - (x' + y') = (x - x') + (y - y') := by ring
  rw [e]
  exact FlatExtra.nlt_add h1 h2

theorem int_mul {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg x) hy).trans hx

theorem cg_mul {x x' y y' : C7} (h1 : ‖x - x'‖ < 1) (h2 : ‖y - y'‖ < 1) (ix : ‖x‖ ≤ 1)
    (iy : ‖y'‖ ≤ 1) : ‖x * y - x' * y'‖ < 1 := by
  have e : x * y - x' * y' = x * (y - y') + (x - x') * y' := by ring
  rw [e]
  refine FlatExtra.nlt_add ?_ ?_
  · rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ix) h2
  · rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) iy) h1

theorem norm_two_le : ‖(2 : C7)‖ ≤ 1 := by
  have h := TPoint.norm_nat_le_one 2
  simpa using h

/-- Two natural numbers congruent modulo `7` are congruent in `ℂ₇`. -/
theorem cg_nat {p q : ℕ} (h : p % 7 = q % 7) : ‖(p : C7) - (q : C7)‖ < 1 := by
  have hd : ((7 : ℕ) : ℤ) ∣ (q : ℤ) - (p : ℤ) := (Nat.modEq_iff_dvd).mp h
  obtain ⟨k, hk⟩ := hd
  have e : (q : C7) - (p : C7) = 7 * (k : C7) := by
    have e1 := congrArg (Int.cast : ℤ → C7) hk
    push_cast at e1
    exact e1
  rw [norm_sub_rev, e]
  exact lt_of_le_of_lt (FlatExtra.norm_seven_mul_le (k : C7) (FlatExtra.norm_int_le k))
    (by norm_num)

/-- The same, for an element given in any shape. -/
theorem nat_cg {p q : ℕ} (h : p % 7 = q % 7) {z : C7} (hz : z = (p : C7) - (q : C7)) :
    ‖z‖ < 1 := by
  rw [hz]
  exact cg_nat h

theorem inv_cg {x y : C7} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ‖x - y‖ < 1) :
    ‖x⁻¹ - y⁻¹‖ < 1 := by
  have hx0 : x ≠ 0 := by
    intro e
    rw [e, norm_zero] at hx
    exact absurd hx zero_ne_one
  have hy0 : y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hy
    exact absurd hy zero_ne_one
  have e : x⁻¹ - y⁻¹ = x⁻¹ * y⁻¹ * (y - x) := by
    rw [mul_sub, mul_assoc, inv_mul_cancel₀ hy0, mul_one, mul_comm x⁻¹ y⁻¹, mul_assoc,
      inv_mul_cancel₀ hx0, mul_one]
  rw [e, norm_mul, norm_mul, norm_inv, norm_inv, hx, hy, inv_one, one_mul, one_mul,
    norm_sub_rev]
  exact h

theorem same_pt {α : Type} {o : Option α} {t t' : α} (h : o = some t) (h' : o = some t') :
    t = t' :=
  Option.some.inj (h.symm.trans h')

theorem mem_of_contains {l : List (ℕ × ℕ)} {x : ℕ × ℕ} (h : l.contains x = true) : x ∈ l :=
  List.contains_iff_mem.mp h

/-! ## Rational elements -/

/-- An element of `ℂ₇` that is a rational number. -/
def IsRat (z : C7) : Prop := ∃ q : ℚ, (q : C7) = z

theorem isRat_rat (q : ℚ) : IsRat (q : C7) := ⟨q, rfl⟩

theorem isRat_one : IsRat (1 : C7) := ⟨1, Rat.cast_one⟩

theorem isRat_two : IsRat (2 : C7) := by
  refine ⟨2, ?_⟩
  simp

theorem IsRat.add {x y : C7} (hx : IsRat x) (hy : IsRat y) : IsRat (x + y) := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  exact ⟨p + q, Rat.cast_add p q⟩

theorem IsRat.sub {x y : C7} (hx : IsRat x) (hy : IsRat y) : IsRat (x - y) := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  exact ⟨p - q, Rat.cast_sub p q⟩

theorem IsRat.mul {x y : C7} (hx : IsRat x) (hy : IsRat y) : IsRat (x * y) := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  exact ⟨p * q, Rat.cast_mul p q⟩

theorem IsRat.inv {x : C7} (hx : IsRat x) : IsRat x⁻¹ := by
  obtain ⟨p, rfl⟩ := hx
  exact ⟨p⁻¹, Rat.cast_inv p⟩

theorem IsRat.pow {x : C7} (hx : IsRat x) (n : ℕ) : IsRat (x ^ n) := by
  obtain ⟨p, rfl⟩ := hx
  exact ⟨p ^ n, Rat.cast_pow p n⟩

/-- The residue of an integral rational element. -/
theorem res_rat {z : C7} (hz : IsRat z) (h : ‖z‖ ≤ 1) : ∃ n : ℕ, n < 7 ∧ ‖z - (n : C7)‖ < 1 := by
  obtain ⟨q, rfl⟩ := hz
  exact UCap.exists_res h

/-- The residue of a quotient of rational elements. -/
theorem res_div {p q : C7} (hp : IsRat p) (hq : IsRat q) (hq0 : q ≠ 0) (h : ‖p‖ ≤ ‖q‖) :
    ∃ n : ℕ, n < 7 ∧ ‖p / q - (n : C7)‖ < 1 := by
  refine res_rat ?_ ?_
  · obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' / q', Rat.cast_div p' q'⟩
  · rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hq0)).mpr h

theorem res_zero {p q : C7} (h : ‖p‖ < ‖q‖) : ‖p / q - ((0 : ℕ) : C7)‖ < 1 := by
  have hq : 0 < ‖q‖ := lt_of_le_of_lt (norm_nonneg p) h
  rw [Nat.cast_zero, sub_zero, norm_div]
  exact (div_lt_one hq).mpr h

theorem res_one {q : C7} (hq : q ≠ 0) : ‖q / q - ((1 : ℕ) : C7)‖ < 1 := by
  rw [div_self hq, Nat.cast_one, sub_self, norm_zero]
  exact zero_lt_one

/-! ## The scale and the direction -/

/-- The first of four real numbers that is largest. -/
theorem four_cases (p q r s : ℝ) :
    (q ≤ p ∧ r ≤ p ∧ s ≤ p) ∨ (p < q ∧ r ≤ q ∧ s ≤ q) ∨ (p < r ∧ q < r ∧ s ≤ r) ∨
      (p < s ∧ q < s ∧ r < s) := by
  by_cases hA : q ≤ p ∧ r ≤ p ∧ s ≤ p
  · exact Or.inl hA
  by_cases hB : p < q ∧ r ≤ q ∧ s ≤ q
  · exact Or.inr (Or.inl hB)
  by_cases hC : p < r ∧ q < r ∧ s ≤ r
  · exact Or.inr (Or.inr (Or.inl hC))
  refine Or.inr (Or.inr (Or.inr ?_))
  have hA' : p < q ∨ p < r ∨ p < s := by
    by_contra hcon
    exact hA ⟨not_lt.mp (fun h => hcon (Or.inl h)),
      not_lt.mp (fun h => hcon (Or.inr (Or.inl h))),
      not_lt.mp (fun h => hcon (Or.inr (Or.inr h)))⟩
  have hB' : q ≤ p ∨ q < r ∨ q < s := by
    by_contra hcon
    exact hB ⟨not_le.mp (fun h => hcon (Or.inl h)),
      not_lt.mp (fun h => hcon (Or.inr (Or.inl h))),
      not_lt.mp (fun h => hcon (Or.inr (Or.inr h)))⟩
  have hC' : r ≤ p ∨ r ≤ q ∨ r < s := by
    by_contra hcon
    exact hC ⟨not_le.mp (fun h => hcon (Or.inl h)),
      not_le.mp (fun h => hcon (Or.inr (Or.inl h))),
      not_lt.mp (fun h => hcon (Or.inr (Or.inr h)))⟩
  rcases hA' with h | h | h <;> rcases hB' with h' | h' | h' <;>
    rcases hC' with h'' | h'' | h'' <;>
    exact ⟨by linarith, by linarith, by linarith⟩

theorem isDir1 {c2 c3 c4 : ℕ} (h2 : c2 < 7) (h3 : c3 < 7) (h4 : c4 < 7) : IsDir 1 c2 c3 c4 := by
  unfold IsDir
  exact Or.inl ⟨rfl, h2, h3, h4⟩

theorem isDir2 {c3 c4 : ℕ} (h3 : c3 < 7) (h4 : c4 < 7) : IsDir 0 1 c3 c4 := by
  unfold IsDir
  exact Or.inr (Or.inl ⟨rfl, rfl, h3, h4⟩)

theorem isDir3 {c4 : ℕ} (h4 : c4 < 7) : IsDir 0 0 1 c4 := by
  unfold IsDir
  exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h4⟩))

theorem isDir4 : IsDir 0 0 0 1 := by
  unfold IsDir
  exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))

/-- **The scale and the direction.** Four small rational numbers, the last one nonzero: the first
one of largest norm is a scale `s`, and the residues of the quotients by `s` are a normalized
direction. -/
theorem select_dir {n1 n2 n3 n4 : C7} (q1 : IsRat n1) (q2 : IsRat n2) (q3 : IsRat n3)
    (q4 : IsRat n4) (h40 : n4 ≠ 0) (s1 : ‖n1‖ < 1) (s2 : ‖n2‖ < 1) (s3 : ‖n3‖ < 1)
    (s4 : ‖n4‖ < 1) :
    ∃ (s : C7) (c1 c2 c3 c4 : ℕ), s ≠ 0 ∧ ‖s‖ < 1 ∧ ‖n1‖ ≤ ‖s‖ ∧ ‖n2‖ ≤ ‖s‖ ∧ ‖n3‖ ≤ ‖s‖ ∧
      ‖n4‖ ≤ ‖s‖ ∧ ‖n1 / s - (c1 : C7)‖ < 1 ∧ ‖n2 / s - (c2 : C7)‖ < 1 ∧
      ‖n3 / s - (c3 : C7)‖ < 1 ∧ ‖n4 / s - (c4 : C7)‖ < 1 ∧ IsDir c1 c2 c3 c4 := by
  have p4 : 0 < ‖n4‖ := norm_pos_iff.mpr h40
  rcases four_cases ‖n1‖ ‖n2‖ ‖n3‖ ‖n4‖ with ⟨a2, a3, a4⟩ | ⟨a1, a3, a4⟩ | ⟨a1, a2, a4⟩ |
    ⟨a1, a2, a3⟩
  · have h0 : n1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le p4 a4)
    obtain ⟨c2, hc2, k2⟩ := res_div q2 q1 h0 a2
    obtain ⟨c3, hc3, k3⟩ := res_div q3 q1 h0 a3
    obtain ⟨c4, hc4, k4⟩ := res_div q4 q1 h0 a4
    exact ⟨n1, 1, c2, c3, c4, h0, s1, le_refl _, a2, a3, a4, res_one h0, k2, k3, k4,
      isDir1 hc2 hc3 hc4⟩
  · have h0 : n2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le p4 a4)
    obtain ⟨c3, hc3, k3⟩ := res_div q3 q2 h0 a3
    obtain ⟨c4, hc4, k4⟩ := res_div q4 q2 h0 a4
    exact ⟨n2, 0, 1, c3, c4, h0, s2, a1.le, le_refl _, a3, a4, res_zero a1, res_one h0, k3, k4,
      isDir2 hc3 hc4⟩
  · have h0 : n3 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le p4 a4)
    obtain ⟨c4, hc4, k4⟩ := res_div q4 q3 h0 a4
    exact ⟨n3, 0, 0, 1, c4, h0, s3, a1.le, a2.le, le_refl _, a4, res_zero a1, res_zero a2,
      res_one h0, k4, isDir3 hc4⟩
  · exact ⟨n4, 0, 0, 0, 1, h40, s4, a1.le, a2.le, a3.le, le_refl _, res_zero a1, res_zero a2,
      res_zero a3, res_one h40, isDir4⟩

/-! ## The scalar `ρ = θ² r` is integral -/

/-- **`ρ` is integral at a determinant-unit place**: the first coefficient has shift degree at
most two (`Lead5.top_one_le`), and its leading part is an integral polynomial. -/
theorem rho_int {a b d B C X Y θ r : C7} {β : ℝ} (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1)
    (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β)
    (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (iu : ‖θ * B‖ ≤ 1) (iv : ‖θ * C‖ ≤ 1)
    (h1 : lam a b d B C X Y 1 = r) : ‖θ ^ 2 * r‖ ≤ 1 := by
  have hβ1 : 1 < β := by linarith
  have hθ1 : ‖θ‖ < 1 := theta_lt_one hβ1 hθ
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  have t1 := Lead5.top_one_le ia ib idd hX.le hY.le hD0 hβ1 hθ hB hC h1
  have m1 : (1 : ℕ) ∈ [1, 2, 3] := by simp
  have e1 : hessDet a b d X Y ^ (1 + 1) * (θ ^ 2 * r * hessDet a b d X Y) =
      θ ^ 2 * (hessDet a b d X Y ^ 3 * r) := by ring
  have q1 : ‖eval (uval5 a b d (θ * B) (θ * C) X Y) (get tops 1) -
      hessDet a b d X Y ^ (1 + 1) * (θ ^ 2 * r * hessDet a b d X Y)‖ < 1 := by
    rw [e1]
    exact lt_of_le_of_lt t1 hθ1
  have s1 := small_chart_low (rho := (0 : C7)) m1 hD q1
  obtain ⟨-, -, -, -, -, -, -, hiQ⟩ := chart_facts
  have hw : ∀ i, ‖wC a b d (θ * B) (θ * C) 0 X Y i‖ ≤ 1 :=
    wC_le ia ib idd iu iv (by rw [norm_zero]; exact zero_le_one) hX.le hY.le
  obtain ⟨Q, hQd⟩ : ∃ Q : C7, Q = eval (wC a b d (θ * B) (θ * C) 0 X Y) cQ1 := ⟨_, rfl⟩
  have hQ : ‖Q‖ ≤ 1 := by
    rw [hQd]
    exact norm_eval_int hw cQ1 hiQ
  have s1' : ‖Q - θ ^ 2 * r * hessDet a b d X Y‖ < 1 := by
    rw [hQd, cQ1]
    exact s1
  have h3 : ‖θ ^ 2 * r * hessDet a b d X Y‖ ≤ 1 := by
    have e2 : θ ^ 2 * r * hessDet a b d X Y =
        Q + -(Q - θ ^ 2 * r * hessDet a b d X Y) := by ring
    rw [e2]
    exact FlatExtra.nle_add hQ (by rw [norm_neg]; exact s1'.le)
  rw [norm_mul, hD, mul_one] at h3
  exact h3

/-! ## A determinant-unit place -/

/-- The hypotheses at a determinant-unit place: `X, 1 + X, Y, 1 + Y, D` are units, `λ₁ = r` and
`λ₂ = … = λ₅ = 0`. -/
structure PlaceHyp (a b d B C r X Y : C7) : Prop where
  hX : ‖X‖ = 1
  hX1 : ‖1 + X‖ = 1
  hY : ‖Y‖ = 1
  hY1 : ‖1 + Y‖ = 1
  hD : ‖hessDet a b d X Y‖ = 1
  h1 : lam a b d B C X Y 1 = r
  h2 : lam a b d B C X Y 2 = 0
  h3 : lam a b d B C X Y 3 = 0
  h4 : lam a b d B C X Y 4 = 0
  h5 : lam a b d B C X Y 5 = 0

/-! ## The three families: two places have the same residues -/

/-- **The sum family.** Two determinant-unit places of a curve fibre of the sum family have the
same residues of `X` and `Y`. -/
theorem sum_pair {a b d B C r θ : C7} {β : ℝ} {f : Fib} (hon : onSum f = true)
    (hcv : curveE0 f 0 = true) (hu1 : f.u = 1) (qa : IsRat a) (qb : IsRat b) (qd : IsRat d)
    (qC : IsRat C) (qr : IsRat r) (qθ : IsRat θ) (ca : ‖a - (f.a : C7)‖ < 1)
    (cb : ‖b - (f.b : C7)‖ < 1) (cd : ‖d - (f.d : C7)‖ < 1) (hθB : θ * B = 1)
    (cv : ‖θ * C - (f.v : C7)‖ < 1) (cr : ‖θ ^ 2 * r - (f.rho : C7)‖ < 1) (hβ : 7 ≤ β)
    (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) {X Y X' Y' : C7}
    (P : PlaceHyp a b d B C r X Y) (P' : PlaceHyp a b d B C r X' Y') :
    ‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1 := by
  have ia := int_of_cong ca
  have ib := int_of_cong cb
  have idd := int_of_cong cd
  have i2 := norm_two_le
  -- the fibre
  have h := hon
  unfold onSum at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e1 : (f.d + f.a) % 7 = (1 + 2 * f.b) % 7 := of_decide_eq_true h1
  have ev : f.v = 1 := eq_of_beq h2
  have er : f.rho = 0 := eq_of_beq h3
  have hm : (f.a, f.b) ∈ sumFibs := mem_of_contains h4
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
  -- the scale and the direction
  obtain ⟨s, c1, c2, c3, c4, hs0, hs, b1, b2, b3, b4, k1, k2, k3, k4, hdir⟩ :=
    select_dir (qd.sub ((isRat_one.add (isRat_two.mul qb)).sub qa))
      ((qθ.mul qC).sub isRat_one) ((qθ.pow 2).mul qr) qθ hθ0 s1 s2 s3 hθ1
  -- the transverse coordinate
  have hΩ : ∀ {U V : C7}, PlaceHyp a b d B C r U V → ‖V + 1 + U‖ < 1 := by
    intro U V Q
    have hE := E0_res_small ca cb cd hu cv cr Q.hX Q.hY Q.hD hβ hθ hB hC Q.h1 Q.h2 Q.h3
    have hc := curve_small hcv Q.hX.le Q.hY.le hE
    rw [eval_curve0, wC0, wC1] at hc
    exact Om_sum hc
  -- the point
  obtain ⟨t0, e0, hT⟩ := sum_point hm ia ib idd P.hX P.hX1 P.hY.le P.hD hβ hθ hB hC hθB P.h1
    P.h2 P.h3 P.h4 P.h5 ca cb hs0 hs (hΩ P) b1 b2 b3 b4 k1 k2 k3 k4 hdir
  obtain ⟨t0', e0', hT'⟩ := sum_point hm ia ib idd P'.hX P'.hX1 P'.hY.le P'.hD hβ hθ hB hC hθB
    P'.h1 P'.h2 P'.h3 P'.h4 P'.h5 ca cb hs0 hs (hΩ P') b1 b2 b3 b4 k1 k2 k3 k4 hdir
  have et : t0 = t0' := same_pt e0 e0'
  rw [← et] at hT'
  have hXX : ‖X - X'‖ < 1 := cg_trans hT (cg_symm hT')
  refine ⟨hXX, ?_⟩
  have e : Y - Y' = (Y + 1 + X) + -(Y' + 1 + X') + -(X - X') := by ring
  rw [e]
  exact FlatExtra.nlt_add (FlatExtra.nlt_add (hΩ P) (by rw [norm_neg]; exact hΩ P'))
    (by rw [norm_neg]; exact hXX)

/-- **The product family.** Two determinant-unit places of a curve fibre of the product family
have the same residues of `X` and `Y`. -/
theorem prod_pair {a b d B C r θ : C7} {β : ℝ} {f : Fib} (hon : onProd f = true)
    (hcv : curveE0 f 1 = true) (hu1 : f.u = 1) (qa : IsRat a) (qb : IsRat b) (qd : IsRat d)
    (qC : IsRat C) (qr : IsRat r) (qθ : IsRat θ) (ca : ‖a - (f.a : C7)‖ < 1)
    (cb : ‖b - (f.b : C7)‖ < 1) (cd : ‖d - (f.d : C7)‖ < 1) (hθB : θ * B = 1)
    (cv : ‖θ * C - (f.v : C7)‖ < 1) (cr : ‖θ ^ 2 * r - (f.rho : C7)‖ < 1) (hβ : 7 ≤ β)
    (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) {X Y X' Y' : C7}
    (P : PlaceHyp a b d B C r X Y) (P' : PlaceHyp a b d B C r X' Y') :
    ‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1 := by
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
  unfold onProd at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e1 : f.b % 7 = (1 + f.a * f.v) % 7 := of_decide_eq_true h1
  have e2 : f.d % 7 = (f.a * f.v * f.v) % 7 := of_decide_eq_true h2
  have e3 : (2 * f.a * f.rho) % 7 = 1 := of_decide_eq_true h3
  have e3' : (2 * f.a * f.rho) % 7 = 1 % 7 := e3.trans (by decide)
  have hm : (f.a, f.v) ∈ prodFibs := mem_of_contains h4
  have hu : ‖θ * B - (f.u : C7)‖ < 1 := by
    rw [hθB, hu1, Nat.cast_one, sub_self, norm_zero]
    exact zero_lt_one
  have hβ1 : 1 < β := by linarith
  have hθ1 : ‖θ‖ < 1 := theta_lt_one hβ1 hθ
  have hθ0 : θ ≠ 0 := left_ne_zero_of_mul_eq_one hθB
  -- the normal coordinates are small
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
  have s3 : ‖2 * a * (θ ^ 2 * r) - 1‖ < 1 := by
    have c2 : ‖2 * a * (θ ^ 2 * r) - 2 * (f.a : C7) * (f.rho : C7)‖ < 1 :=
      cg_mul (cg_mul (cg_refl 2) ca i2 na) cr (int_mul i2 ia) nr
    have c3 : ‖2 * (f.a : C7) * (f.rho : C7) - 1‖ < 1 := nat_cg e3' (by cast_ring)
    have e : 2 * a * (θ ^ 2 * r) - 1 =
        (2 * a * (θ ^ 2 * r) - 2 * (f.a : C7) * (f.rho : C7)) +
        (2 * (f.a : C7) * (f.rho : C7) - 1) := by ring
    rw [e]
    exact FlatExtra.nlt_add c2 c3
  -- the scale and the direction
  obtain ⟨s, c1, c2, c3, c4, hs0, hs, b1, b2, b3, b4, k1, k2, k3, k4, hdir⟩ :=
    select_dir (qb.sub (isRat_one.add (qa.mul (qθ.mul qC))))
      (qd.sub (qa.mul ((qθ.mul qC).mul (qθ.mul qC))))
      (((isRat_two.mul qa).mul ((qθ.pow 2).mul qr)).sub isRat_one) qθ hθ0 s1 s2 s3 hθ1
  -- the transverse coordinate
  have hΩ : ∀ {U V : C7}, PlaceHyp a b d B C r U V → ‖V - U⁻¹‖ < 1 := by
    intro U V Q
    have hE := E0_res_small ca cb cd hu cv cr Q.hX Q.hY Q.hD hβ hθ hB hC Q.h1 Q.h2 Q.h3
    have hc := curve_small hcv Q.hX.le Q.hY.le hE
    rw [eval_curve1, wC0, wC1] at hc
    exact Om_prod Q.hX hc
  -- the point
  obtain ⟨t0, e0, hT⟩ := prod_point hm ia ib idd P.hX P.hX1 P.hY.le P.hD hβ hθ hB hC hθB P.h1
    P.h2 P.h3 P.h4 P.h5 ca cv hs0 hs (hΩ P) b1 b2 b3 b4 k1 k2 k3 k4 hdir
  obtain ⟨t0', e0', hT'⟩ := prod_point hm ia ib idd P'.hX P'.hX1 P'.hY.le P'.hD hβ hθ hB hC hθB
    P'.h1 P'.h2 P'.h3 P'.h4 P'.h5 ca cv hs0 hs (hΩ P') b1 b2 b3 b4 k1 k2 k3 k4 hdir
  have et : t0 = t0' := same_pt e0 e0'
  rw [← et] at hT'
  have hXX : ‖X - X'‖ < 1 := cg_trans hT (cg_symm hT')
  refine ⟨hXX, ?_⟩
  have hinv : ‖X⁻¹ - X'⁻¹‖ < 1 := inv_cg P.hX P'.hX hXX
  have e : Y - Y' = (Y - X⁻¹) + -(Y' - X'⁻¹) + (X⁻¹ - X'⁻¹) := by ring
  rw [e]
  exact FlatExtra.nlt_add (FlatExtra.nlt_add (hΩ P) (by rw [norm_neg]; exact hΩ P')) hinv

/-- **The dual-sum family.** Two determinant-unit places of a curve fibre of the dual-sum family
have the same residues of `X` and `Y`. -/
theorem dual_pair {a b d B C r θ : C7} {β : ℝ} {f : Fib} (hon : onDual f = true)
    (hcv : curveE0 f 2 = true) (hu1 : f.u = 1) (qa : IsRat a) (qb : IsRat b) (qd : IsRat d)
    (qC : IsRat C) (qr : IsRat r) (qθ : IsRat θ) (ca : ‖a - (f.a : C7)‖ < 1)
    (cb : ‖b - (f.b : C7)‖ < 1) (cd : ‖d - (f.d : C7)‖ < 1) (hθB : θ * B = 1)
    (cv : ‖θ * C - (f.v : C7)‖ < 1) (cr : ‖θ ^ 2 * r - (f.rho : C7)‖ < 1) (hβ : 7 ≤ β)
    (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) {X Y X' Y' : C7}
    (P : PlaceHyp a b d B C r X Y) (P' : PlaceHyp a b d B C r X' Y') :
    ‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1 := by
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
  unfold onDual at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e1 : (f.b + 1 + f.v) % 7 = (f.v * f.a) % 7 := of_decide_eq_true h1
  have e2 : (f.d + f.v * f.v) % 7 = (1 + f.v * f.v * f.a) % 7 := of_decide_eq_true h2
  have e3 : (2 * f.a * f.rho) % 7 = (1 + 2 * f.rho) % 7 := of_decide_eq_true h3
  have hm : (f.a, f.v) ∈ dualFibs := mem_of_contains h4
  have hu : ‖θ * B - (f.u : C7)‖ < 1 := by
    rw [hθB, hu1, Nat.cast_one, sub_self, norm_zero]
    exact zero_lt_one
  have hβ1 : 1 < β := by linarith
  have hθ1 : ‖θ‖ < 1 := theta_lt_one hβ1 hθ
  have hθ0 : θ ≠ 0 := left_ne_zero_of_mul_eq_one hθB
  have cvv : ‖θ * C * (θ * C) - (f.v : C7) * (f.v : C7)‖ < 1 := cg_mul cv cv iv nv
  -- the normal coordinates are small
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
        -((1 + θ * C * (θ * C) * a) - (1 + (f.v : C7) * (f.v : C7) * (f.a : C7))) := by ring
    rw [e]
    exact FlatExtra.nlt_add (FlatExtra.nlt_add c1 c3) (by rw [norm_neg]; exact c2)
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
  -- the scale and the direction
  obtain ⟨s, c1, c2, c3, c4, hs0, hs, b1, b2, b3, b4, k1, k2, k3, k4, hdir⟩ :=
    select_dir (qb.sub (((qθ.mul qC).mul (qa.sub isRat_one)).sub isRat_one))
      (qd.sub (isRat_one.add (((qθ.mul qC).mul (qθ.mul qC)).mul (qa.sub isRat_one))))
      (((isRat_two.mul (qa.sub isRat_one)).mul ((qθ.pow 2).mul qr)).sub isRat_one) qθ hθ0
      s1 s2 s3 hθ1
  -- the transverse coordinate
  have hΩ : ∀ {U V : C7}, PlaceHyp a b d B C r U V → ‖V - ((U + 1)⁻¹ - 1)‖ < 1 := by
    intro U V Q
    have hE := E0_res_small ca cb cd hu cv cr Q.hX Q.hY Q.hD hβ hθ hB hC Q.h1 Q.h2 Q.h3
    have hc := curve_small hcv Q.hX.le Q.hY.le hE
    rw [eval_curve2, wC0, wC1] at hc
    exact Om_dual Q.hX1 hc
  -- the point
  obtain ⟨t0, e0, hT⟩ := dual_point hm ia ib idd P.hX P.hX1 P.hY.le P.hD hβ hθ hB hC hθB P.h1
    P.h2 P.h3 P.h4 P.h5 ca cv hs0 hs (hΩ P) b1 b2 b3 b4 k1 k2 k3 k4 hdir
  obtain ⟨t0', e0', hT'⟩ := dual_point hm ia ib idd P'.hX P'.hX1 P'.hY.le P'.hD hβ hθ hB hC hθB
    P'.h1 P'.h2 P'.h3 P'.h4 P'.h5 ca cv hs0 hs (hΩ P') b1 b2 b3 b4 k1 k2 k3 k4 hdir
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
  exact FlatExtra.nlt_add (FlatExtra.nlt_add (hΩ P) (by rw [norm_neg]; exact hΩ P')) hinv

/-! ## Two places have the same residues -/

theorem dirs_one : ∀ v : ℕ, v < 7 → (1, v) ∈ dirs := by decide

theorem dirs_zero : ((0 : ℕ), (1 : ℕ)) ∈ dirs := by decide

/-- **Any two determinant-unit places have the same residues of `X` and `Y`.** The matrix and
the shifts are rational, the residue matrix is regular, and the shift has a pole. -/
theorem place_pair {a b d B C r : C7} (qa : IsRat a) (qb : IsRat b) (qd : IsRat d)
    (qB : IsRat B) (qC : IsRat C) (qr : IsRat r) {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7)
    (hd0 : d0 < 7) (ca : ‖a - (a0 : C7)‖ < 1) (cb : ‖b - (b0 : C7)‖ < 1)
    (cd : ‖d - (d0 : C7)‖ < 1)
    (hreg : regular (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hpole : 7 ≤ max ‖B‖ ‖C‖) {X Y X' Y' : C7} (P : PlaceHyp a b d B C r X Y)
    (P' : PlaceHyp a b d B C r X' Y') : ‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1 := by
  have ia := int_of_cong ca
  have ib := int_of_cong cb
  have idd := int_of_cong cd
  by_cases hBC : ‖C‖ ≤ ‖B‖
  · -- `θ = 1/B`, direction `(1 : v)`
    have hβ : 7 ≤ ‖B‖ := by
      rw [max_eq_left hBC] at hpole
      exact hpole
    have hBpos : 0 < ‖B‖ := lt_of_lt_of_le (by norm_num) hβ
    have hB0 : B ≠ 0 := norm_pos_iff.mp hBpos
    obtain ⟨θ, hθd⟩ : ∃ θ : C7, θ = B⁻¹ := ⟨_, rfl⟩
    have hθB : θ * B = 1 := by
      rw [hθd]
      exact inv_mul_cancel₀ hB0
    have hθ : ‖θ‖ * ‖B‖ = 1 := by rw [← norm_mul, hθB, norm_one]
    have qθ : IsRat θ := by
      rw [hθd]
      exact qB.inv
    have iu : ‖θ * B‖ ≤ 1 := by
      rw [hθB]
      exact le_of_eq norm_one
    have iv : ‖θ * C‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hBC (norm_nonneg θ)).trans hθ.le
    obtain ⟨v0, hv0, cv⟩ := res_rat (qθ.mul qC) iv
    have hu : ‖θ * B - ((1 : ℕ) : C7)‖ < 1 := by
      rw [hθB, Nat.cast_one, sub_self, norm_zero]
      exact zero_lt_one
    have iρ : ‖θ ^ 2 * r‖ ≤ 1 :=
      rho_int ia ib idd P.hX P.hY P.hD hβ hθ le_rfl hBC iu iv P.h1
    obtain ⟨r0, hr0, cr⟩ := res_rat ((qθ.pow 2).mul qr) iρ
    by_cases hc : isCurve ⟨a0, b0, d0, 1, v0, r0⟩ = true
    · -- a curve fibre: one of the three families
      have hok := curveOK_of_isCurve hc
      unfold curveOK at hok
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
      obtain ⟨-, (⟨hon, hcv⟩ | ⟨hon, hcv⟩) | ⟨hon, hcv⟩⟩ := hok
      · exact sum_pair hon hcv rfl qa qb qd qC qr qθ ca cb cd hθB cv cr hβ hθ le_rfl hBC P P'
      · exact prod_pair hon hcv rfl qa qb qd qC qr qθ ca cb cd hθB cv cr hβ hθ le_rfl hBC P P'
      · exact dual_pair hon hcv rfl qa qb qd qC qr qθ ca cb cd hθB cv cr hβ hθ le_rfl hBC P P'
    · -- the leading census
      have hnc : isCurve ⟨a0, b0, d0, 1, v0, r0⟩ = false := Bool.eq_false_iff.mpr hc
      obtain ⟨xy, hpt, hx, hy⟩ := leading_point ha0 hb0 hd0 (dirs_one v0 hv0) hr0 hreg hnc ca
        cb cd hu cv cr P.hX P.hX1 P.hY P.hY1 P.hD hβ hθ le_rfl hBC P.h1 P.h2 P.h3
      obtain ⟨xy', hpt', hx', hy'⟩ := leading_point ha0 hb0 hd0 (dirs_one v0 hv0) hr0 hreg hnc
        ca cb cd hu cv cr P'.hX P'.hX1 P'.hY P'.hY1 P'.hD hβ hθ le_rfl hBC P'.h1 P'.h2 P'.h3
      have e : xy = xy' := same_pt hpt hpt'
      rw [← e] at hx' hy'
      exact ⟨cg_trans hx (cg_symm hx'), cg_trans hy (cg_symm hy')⟩
  · -- `θ = 1/C`, direction `(0 : 1)`: never a curve fibre
    have hlt : ‖B‖ < ‖C‖ := not_le.mp hBC
    have hβ : 7 ≤ ‖C‖ := by
      rw [max_eq_right hlt.le] at hpole
      exact hpole
    have hCpos : 0 < ‖C‖ := lt_of_lt_of_le (by norm_num) hβ
    have hC0 : C ≠ 0 := norm_pos_iff.mp hCpos
    obtain ⟨θ, hθd⟩ : ∃ θ : C7, θ = C⁻¹ := ⟨_, rfl⟩
    have hθC : θ * C = 1 := by
      rw [hθd]
      exact inv_mul_cancel₀ hC0
    have hθ : ‖θ‖ * ‖C‖ = 1 := by rw [← norm_mul, hθC, norm_one]
    have qθ : IsRat θ := by
      rw [hθd]
      exact qC.inv
    have hθpos : 0 < ‖θ‖ := norm_pos_iff.mpr (left_ne_zero_of_mul_eq_one hθC)
    have hu : ‖θ * B - ((0 : ℕ) : C7)‖ < 1 := by
      rw [Nat.cast_zero, sub_zero, norm_mul]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt hθpos) hθ.le
    have cv : ‖θ * C - ((1 : ℕ) : C7)‖ < 1 := by
      rw [hθC, Nat.cast_one, sub_self, norm_zero]
      exact zero_lt_one
    have iρ : ‖θ ^ 2 * r‖ ≤ 1 :=
      rho_int ia ib idd P.hX P.hY P.hD hβ hθ hlt.le le_rfl (int_of_cong hu) (int_of_cong cv) P.h1
    obtain ⟨r0, hr0, cr⟩ := res_rat ((qθ.pow 2).mul qr) iρ
    have hnc : isCurve ⟨a0, b0, d0, 0, 1, r0⟩ = false := by
      cases hcase : isCurve ⟨a0, b0, d0, 0, 1, r0⟩ with
      | false => rfl
      | true =>
        exfalso
        have hok := curveOK_of_isCurve hcase
        unfold curveOK at hok
        rw [Bool.and_eq_true] at hok
        have h01 : (0 : ℕ) = 1 := eq_of_beq hok.1
        exact absurd h01 (by decide)
    obtain ⟨xy, hpt, hx, hy⟩ := leading_point ha0 hb0 hd0 dirs_zero hr0 hreg hnc ca cb cd hu cv
      cr P.hX P.hX1 P.hY P.hY1 P.hD hβ hθ hlt.le le_rfl P.h1 P.h2 P.h3
    obtain ⟨xy', hpt', hx', hy'⟩ := leading_point ha0 hb0 hd0 dirs_zero hr0 hreg hnc ca cb cd hu
      cv cr P'.hX P'.hX1 P'.hY P'.hY1 P'.hD hβ hθ hlt.le le_rfl P'.h1 P'.h2 P'.h3
    have e : xy = xy' := same_pt hpt hpt'
    rw [← e] at hx' hy'
    exact ⟨cg_trans hx (cg_symm hx'), cg_trans hy (cg_symm hy')⟩

/-! ## Over embeddings -/

variable {K : Type*} [Field K] [CharZero K]

/-- The hypotheses at a determinant-unit embedding. -/
theorem place_of (aq bq dq Bq Cq rq : ℚ) {x y : K} (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (σ : K →ₐ[ℚ] PadicAlgCl 7)
    (hσ : ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
      ‖emb σ (hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ = 1) :
    PlaceHyp (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7)
      (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) := by
  obtain ⟨hUx, hU1x, hUy, hU1y, hUD⟩ := hσ
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have l2 := hl 2 (by simp)
  have l3 := hl 3 (by simp)
  have l4 := hl 4 (by simp)
  have l5 := hl 5 (by simp)
  obtain ⟨X, hXd⟩ : ∃ X : K, X = x / (1 - x) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : K, Y = y / (1 - y) := ⟨_, rfl⟩
  rw [← hXd, ← hYd] at hl1 l2 l3 l4 l5 hUD
  rw [← hXd, ← hYd]
  have hXx : X * (1 - x) = x := by
    rw [hXd]
    exact div_mul_cancel₀ x h1x
  have hYy : Y * (1 - y) = y := by
    rw [hYd]
    exact div_mul_cancel₀ y h1y
  have h1X1 : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have h1Y1 : (1 + Y) * (1 - y) = 1 := by linear_combination hYy
  have nX : ‖emb σ X‖ = 1 := by
    have e := congrArg (fun z => ‖emb σ z‖) hXx
    simp only [map_mul, norm_mul, hU1x, hUx, mul_one] at e
    exact e
  have n1X : ‖1 + emb σ X‖ = 1 := by
    have e := congrArg (fun z => ‖emb σ z‖) h1X1
    simp only [map_mul, map_add, map_one, norm_mul, norm_one, hU1x, mul_one] at e
    exact e
  have nY : ‖emb σ Y‖ = 1 := by
    have e := congrArg (fun z => ‖emb σ z‖) hYy
    simp only [map_mul, norm_mul, hU1y, hUy, mul_one] at e
    exact e
  have n1Y : ‖1 + emb σ Y‖ = 1 := by
    have e := congrArg (fun z => ‖emb σ z‖) h1Y1
    simp only [map_mul, map_add, map_one, norm_mul, norm_one, hU1y, mul_one] at e
    exact e
  have nD : ‖hessDet (aq : C7) (bq : C7) (dq : C7) (emb σ X) (emb σ Y)‖ = 1 := by
    rw [map_hessDet (emb σ), map_ratCast (emb σ), map_ratCast (emb σ),
      map_ratCast (emb σ)] at hUD
    exact hUD
  have L : ∀ j : ℕ, emb σ (lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) X Y j) =
      lam (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (emb σ X) (emb σ Y) j := by
    intro j
    rw [map_lam (emb σ)]
    rw [map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ),
      map_ratCast (emb σ)]
  refine ⟨nX, n1X, nY, n1Y, nD, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← L, hl1, map_ratCast (emb σ)]
  · rw [← L, l2, map_zero]
  · rw [← L, l3, map_zero]
  · rw [← L, l4, map_zero]
  · rw [← L, l5, map_zero]

variable [FiniteDimensional ℚ K]

/-- **Lemma 22.3.** For a regular matrix with a shift pole and the first five coefficient
conditions, `K = ℚ(x, y)` has at most one determinant-unit place over `7`.

`a = α/m`, `b = β/m`, `d = δ/m` with `m` prime to `7`; `a₀, b₀, d₀` are the residues of
`a, b, d`; the Nahm equations are `(1 - x)^m = x^α y^β`, `(1 - y)^m = x^β y^δ`. -/
theorem det_unit_embeddings_le_one {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
    (hreg : regular (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hpole : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖emb σ x‖ = 1 ∧
      ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
      ‖emb σ (hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ = 1).card ≤
      1 := by
  classical
  refine Unit22.unit_embeddings_le_one hm aq bq dq haq hbq hdq hgen hx1 hy1 E1 E2 ?_
  intro σ σ' hσ hσ'
  exact place_pair (isRat_rat aq) (isRat_rat bq) (isRat_rat dq) (isRat_rat Bq) (isRat_rat Cq)
    (isRat_rat rq) ha0 hb0 hd0 ca cb cd hreg hpole
    (place_of aq bq dq Bq Cq rq hx1 hy1 hl1 hl σ hσ)
    (place_of aq bq dq Bq Cq rq hx1 hy1 hl1 hl σ' hσ')

end NahmDR.Lemma223
