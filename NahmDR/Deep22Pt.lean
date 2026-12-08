import NahmDR.Deep22
import NahmDR.Wt22Data

/-!
# Lemma 22.2 (deep nonsoft places): the statement at a point

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.3. Let
`(a, b; b, d)`, the shifts `B, C` and the point `(X, Y)` be in `ℂ₇`, with `b`, `X`, `1 + X` and
`h = a + X` units, `Y` integral and `D = (a + X)(d + Y) - b² ≠ 0`. Let `‖B‖, ‖C‖ ≤ β`,
`β ≥ 7`, `‖θ‖ β = 1`, and let the point be *nonsoft*: `S = b(θB) - h(θC)` is a unit.

`deep_chart`: if `Ψ₂ = Ψ₃ = Ψ₄ = 0`, then `‖D‖ β < 1` (that is `v(D) > k`) is impossible,
provided that `q'(h)` is a unit whenever `q(h)` is small (the cubic `q` has simple roots modulo
`7`), and provided the bound `r4` for the fourth error term on the ramified boundary.
`deep_chart49`: for `β ≥ 49` the bound `r4` holds.

The file first writes the weighted identity of `Wt22.lean` in terms of the point alone
(`Lof`, `Tof`, `Wof`, `ptOf`, `weighted_pt`), then computes the norms of `L, T, W` and applies
`Deep22.deep_abs`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.Wt22

namespace NahmDR.Deep22

/-! ## The chart at a point -/

section Chart

variable {F : Type*} [Field F] [CharZero F]

/-- `Y₀ = Y - D/h`: the value of `Y` on the conic `D = 0`. -/
def Y0of (a b d X Y : F) : F := Y - hessDet a b d X Y * (a + X)⁻¹

/-- `q(h)`. -/
def qof (a b d X Y : F) : F := qW b (a + X) X (Y0of a b d X Y)

/-- `L = h(bU - hV)`, with `U = DB`, `V = DC`. -/
def Lof (a b d B C X Y : F) : F :=
  (a + X) * (b * (hessDet a b d X Y * B) - (a + X) * (hessDet a b d X Y * C))

/-- `T = q/6`. -/
def Tof (a b d X Y : F) : F := qof a b d X Y / 6

/-- `W = HD`. -/
def Wof (a b d X Y : F) : F := HW b (a + X) X (Y0of a b d X Y) * hessDet a b d X Y

/-- The point of the chart. -/
def ptOf (a b d B C X Y : F) : ℕ → F :=
  ptW (a + X) (a + X)⁻¹ (qof a b d X Y) b X (Y0of a b d X Y) (hessDet a b d X Y)
    (hessDet a b d X Y * B) (hessDet a b d X Y * C)

theorem wpt_of {a b d B C X Y : F} (hh : a + X ≠ 0) (hD : hessDet a b d X Y ≠ 0) :
    WPt a b d B C X Y (a + X) (a + X)⁻¹ (Y0of a b d X Y) (hessDet a b d X Y)
      (hessDet a b d X Y * B) (hessDet a b d X Y * C) (qof a b d X Y) := by
  refine ⟨rfl, mul_inv_cancel₀ hh, rfl, hD, ?_, rfl, rfl, rfl⟩
  unfold Y0of
  ring

/-- **The weighted identity at a point**: `h^{3j} Ψⱼ = Cⱼ(L, T, W) + Eⱼ`. -/
theorem weighted_pt {a b d B C X Y : F} (hh : a + X ≠ 0) (hD : hessDet a b d X Y ≠ 0) {j : ℕ}
    (hj : j ∈ [1, 2, 3, 4]) :
    (a + X) ^ (3 * j) * Psi a b d B C X Y j =
      cVal j (Lof a b d B C X Y) (Tof a b d X Y) (Wof a b d X Y) +
        eval (ptOf a b d B C X Y) (errN j) := by
  unfold Lof Tof Wof ptOf
  exact Wt22.weighted (wpt_of hh hD) baseW_ok hj (wtChk_ok hj)

end Chart

/-! ## Norms -/

theorem u6 : ‖(6 : C7)‖ = 1 := by simpa using unit_nat (n := 6) (by decide)

theorem u24 : ‖(24 : C7)‖ = 1 := by simpa using unit_nat (n := 24) (by decide)

theorem i2 : ‖(2 : C7)‖ ≤ 1 := by simpa using i_nat 2

theorem i3 : ‖(3 : C7)‖ ≤ 1 := by simpa using i_nat 3

theorem i1 : ‖(1 : C7)‖ ≤ 1 := le_of_eq norm_one

theorem int_Y0 {a b d X Y : C7} (uh : ‖a + X‖ = 1) (iY : ‖Y‖ ≤ 1)
    (iD : ‖hessDet a b d X Y‖ ≤ 1) : ‖Y0of a b d X Y‖ ≤ 1 := by
  unfold Y0of
  exact i_sub iY (i_mul iD (le_of_eq (by rw [norm_inv, uh, inv_one])))

theorem int_q {b h X Y0 : C7} (ib : ‖b‖ ≤ 1) (ih : ‖h‖ ≤ 1) (iX : ‖X‖ ≤ 1) (iY0 : ‖Y0‖ ≤ 1) :
    ‖qW b h X Y0‖ ≤ 1 := by
  unfold qW
  exact i_sub (i_mul (i_pow ih 3) (i_mul iY0 (i_add i1 iY0)))
    (i_mul (i_pow ib 3) (i_mul iX (i_add i1 iX)))

theorem int_dq {b h X Y0 : C7} (ib : ‖b‖ ≤ 1) (ih : ‖h‖ ≤ 1) (iX : ‖X‖ ≤ 1) (iY0 : ‖Y0‖ ≤ 1) :
    ‖dqW b h X Y0‖ ≤ 1 := by
  have is : ‖b * b - h * Y0‖ ≤ 1 := i_sub (i_mul ib ib) (i_mul ih iY0)
  unfold dqW
  exact i_add
    (i_sub (i_mul i3 (i_mul is (i_sub is ih)))
      (i_mul i2 (i_mul (i_mul ib ib) (i_sub (i_add (i_mul ib ih) (i_mul i2 is)) ih))))
    (i_mul (i_pow ib 3) (i_add (i_sub (i_mul i2 (i_sub ih iX)) i1) ib))

/-- `‖H‖ = ‖q'(h)‖`. -/
theorem norm_HW {b h X Y0 : C7} (ub : ‖b‖ = 1) (uX : ‖X‖ = 1) (uX1 : ‖1 + X‖ = 1)
    (uh : ‖h‖ = 1) : ‖HW b h X Y0‖ = ‖dqW b h X Y0‖ := by
  unfold HW
  simp only [norm_mul, norm_div, norm_one, u24, ub, uX, uX1, uh]
  ring

theorem norm_Tof (a b d X Y : C7) : ‖Tof a b d X Y‖ = ‖qof a b d X Y‖ := by
  unfold Tof
  rw [norm_div, u6, div_one]

/-- At a nonsoft point `‖L‖ = ‖D‖ β`. -/
theorem norm_Lof {a b d B C X Y θ : C7} {β : ℝ} (uh : ‖a + X‖ = 1) (hθ : ‖θ‖ * β = 1)
    (hS : ‖b * (θ * B) - (a + X) * (θ * C)‖ = 1) :
    ‖Lof a b d B C X Y‖ = ‖hessDet a b d X Y‖ * β := by
  have e : Lof a b d B C X Y = (a + X) * hessDet a b d X Y * (b * B - (a + X) * C) := by
    unfold Lof
    ring
  have e2 : θ * (b * B - (a + X) * C) = b * (θ * B) - (a + X) * (θ * C) := by ring
  have h1 : ‖θ‖ * ‖b * B - (a + X) * C‖ = 1 := by rw [← norm_mul, e2, hS]
  have hθ0 : ‖θ‖ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hθ
    exact zero_ne_one hθ
  have h2 : ‖b * B - (a + X) * C‖ = β := mul_left_cancel₀ hθ0 (h1.trans hθ.symm)
  rw [e, norm_mul, norm_mul, uh, one_mul, h2]

theorem norm_DB {D B : C7} {β : ℝ} (hB : ‖B‖ ≤ β) : ‖D * B‖ ≤ ‖D‖ * β := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hB (norm_nonneg _)

/-! ## The deep nonsoft places -/

/-- **Lemma 22.2 at a point** (nonsoft, `v(D) > k`), given the bound `r4` for `E₄` on the
ramified boundary. -/
theorem deep_chart {a b d B C X Y θ : C7} {β : ℝ} (ub : ‖b‖ = 1) (uh : ‖a + X‖ = 1)
    (uX : ‖X‖ = 1) (uX1 : ‖1 + X‖ = 1) (iY : ‖Y‖ ≤ 1) (hD0 : hessDet a b d X Y ≠ 0)
    (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β)
    (hS : ‖b * (θ * B) - (a + X) * (θ * C)‖ = 1) (hdeep : ‖hessDet a b d X Y‖ * β < 1)
    (hreg : ‖qof a b d X Y‖ < 1 → ‖dqW b (a + X) X (Y0of a b d X Y)‖ = 1)
    (hP : ∀ j ∈ [2, 3, 4], Psi a b d B C X Y j = 0)
    (r4 : ‖Tof a b d X Y‖ ^ 2 = ‖Wof a b d X Y‖ → ‖Lof a b d B C X Y‖ < ‖Tof a b d X Y‖ →
      ‖Wof a b d X Y / Tof a b d X Y ^ 2 - 1‖ < 1 →
      ‖eval (ptOf a b d B C X Y) (errN 4)‖ * 7 < ‖Tof a b d X Y‖ ^ 7 * ‖Lof a b d B C X Y‖) :
    False := by
  have hh : a + X ≠ 0 := by
    intro h
    rw [h, norm_zero] at uh
    exact zero_ne_one uh
  have hβ0 : (0 : ℝ) < β := by linarith
  have iD1 : ‖hessDet a b d X Y‖ < 1 := by
    have h1 := mul_le_mul_of_nonneg_left hβ (norm_nonneg (hessDet a b d X Y))
    linarith [norm_nonneg (hessDet a b d X Y)]
  have ib : ‖b‖ ≤ 1 := le_of_eq ub
  have ih : ‖a + X‖ ≤ 1 := le_of_eq uh
  have ihi : ‖(a + X)⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, uh, inv_one])
  have iX : ‖X‖ ≤ 1 := le_of_eq uX
  have iY0 : ‖Y0of a b d X Y‖ ≤ 1 := int_Y0 uh iY iD1.le
  have iq : ‖qof a b d X Y‖ ≤ 1 := int_q ib ih iX iY0
  have nT : ‖Tof a b d X Y‖ = ‖qof a b d X Y‖ := norm_Tof a b d X Y
  have nL : ‖Lof a b d B C X Y‖ = ‖hessDet a b d X Y‖ * β := norm_Lof uh hθ hS
  have sL : ‖Lof a b d B C X Y‖ < 1 := by
    rw [nL]
    exact hdeep
  have hLpos : 0 < ‖Lof a b d B C X Y‖ := by
    rw [nL]
    exact mul_pos (norm_pos_iff.mpr hD0) hβ0
  have hL0 : Lof a b d B C X Y ≠ 0 := norm_pos_iff.mp hLpos
  have iU : ‖hessDet a b d X Y * B‖ ≤ ‖Lof a b d B C X Y‖ := by
    rw [nL]
    exact norm_DB hB
  have iV : ‖hessDet a b d X Y * C‖ ≤ ‖Lof a b d B C X Y‖ := by
    rw [nL]
    exact norm_DB hC
  have idq : ‖dqW b (a + X) X (Y0of a b d X Y)‖ ≤ 1 := int_dq ib ih iX iY0
  have nW : ‖Wof a b d X Y‖ =
      ‖dqW b (a + X) X (Y0of a b d X Y)‖ * ‖hessDet a b d X Y‖ := by
    unfold Wof
    rw [norm_mul, norm_HW ub uX uX1 uh]
  have mem : ∀ j ∈ [2, 3, 4], j ∈ [1, 2, 3, 4] := by
    intro j hj
    have hc : j = 2 ∨ j = 3 ∨ j = 4 := by simpa using hj
    rcases hc with h | h | h <;> simp [h]
  -- the equations
  have eqn : ∀ j ∈ [2, 3, 4], cVal j (Lof a b d B C X Y) (Tof a b d X Y) (Wof a b d X Y) +
      eval (ptOf a b d B C X Y) (errN j) = 0 := by
    intro j hj
    have h := weighted_pt (B := B) (C := C) hh hD0 (mem j hj)
    rw [hP j hj, mul_zero] at h
    exact h.symm
  -- the size of the errors
  have err : ∀ j ∈ [2, 3, 4], ∀ M : ℝ,
      (∀ n1 n2 n3 : ℕ, n2 ≤ j + 1 → 1 ≤ n3 → 2 * j + 1 ≤ n1 + n2 + 2 * n3 →
        ‖qof a b d X Y‖ ^ n1 * ‖Lof a b d B C X Y‖ ^ n2 * ‖hessDet a b d X Y‖ ^ n3 ≤ M) →
      ‖eval (ptOf a b d B C X Y) (errN j)‖ ≤ M := by
    intro j hj M hM
    exact Wt22.err_le (wtChk_ok (mem j hj)) ih ihi iq ib iX iY0 iD1.le iU iV hM
  rcases lt_or_eq_of_le iq with hq1 | hq1
  · -- a cubic point: `q` is small, `H` is a unit
    have udq := hreg hq1
    have nW' : ‖Wof a b d X Y‖ = ‖hessDet a b d X Y‖ := by rw [nW, udq, one_mul]
    have hW0 : Wof a b d X Y ≠ 0 := by
      apply norm_pos_iff.mp
      rw [nW']
      exact norm_pos_iff.mpr hD0
    have hWL : ‖Wof a b d X Y‖ * β = ‖Lof a b d B C X Y‖ := by rw [nW', nL]
    have hT1 : ‖Tof a b d X Y‖ < 1 := by
      rw [nT]
      exact hq1
    have bnd : ∀ j ∈ [2, 3, 4], ∀ N : ℕ, N + 2 = 2 * j + 1 → ∀ m : ℝ, ‖Tof a b d X Y‖ ≤ m →
        ‖Lof a b d B C X Y‖ ≤ m → ‖Wof a b d X Y‖ ≤ m ^ 2 → m ≤ 1 →
        ‖eval (ptOf a b d B C X Y) (errN j)‖ ≤ ‖Wof a b d X Y‖ * m ^ N := by
      intro j hj N hN m h1 h2 h3 h4
      rw [nT] at h1
      rw [nW'] at h3 ⊢
      refine err j hj _ fun n1 n2 n3 _ hn3 hw => ?_
      exact prof_le (norm_nonneg _) h1 (norm_nonneg _) h2 (norm_nonneg _) h3 h4 hn3 (by omega)
    exact deep_abs hβ (eqn 2 (by decide)) (eqn 3 (by decide)) (eqn 4 (by decide)) hL0 sL hW0 hWL
      hT1 (bnd 2 (by decide) 3 rfl) (bnd 3 (by decide) 5 rfl) (bnd 4 (by decide) 7 rfl) r4
  · -- a noncubic point: `T` is a unit
    have uT : ‖Tof a b d X Y‖ = 1 := by rw [nT, hq1]
    have hT0 : Tof a b d X Y ≠ 0 := by
      apply norm_pos_iff.mp
      rw [uT]
      exact zero_lt_one
    have hW1 : ‖Wof a b d X Y‖ < 1 := by
      rw [nW]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) idq) iD1
    have hE : ‖eval (ptOf a b d B C X Y) (errN 2)‖ ≤ ‖hessDet a b d X Y‖ := by
      refine err 2 (by decide) _ fun n1 n2 n3 _ hn3 hw => ?_
      have h := prof_le (m := 1) (N := 0) (norm_nonneg _) iq (norm_nonneg _) sL.le
        (norm_nonneg (hessDet a b d X Y)) (by rw [one_pow]; exact iD1.le) le_rfl hn3
        (n1 := n1) (n2 := n2) (by omega)
      rw [pow_zero, mul_one] at h
      exact h
    refine T_dom (eqn 2 (by decide)) hT0 ?_ ?_ ?_
    · rw [uT]
      exact sL
    · rw [uT, one_pow]
      exact hW1
    · rw [uT, one_pow]
      exact lt_of_le_of_lt hE iD1

/-- **Lemma 22.2 at a point, for `k ≥ 2`** (`β ≥ 49`): there is no nonsoft point with
`v(D) > k`. -/
theorem deep_chart49 {a b d B C X Y θ : C7} {β : ℝ} (ub : ‖b‖ = 1) (uh : ‖a + X‖ = 1)
    (uX : ‖X‖ = 1) (uX1 : ‖1 + X‖ = 1) (iY : ‖Y‖ ≤ 1) (hD0 : hessDet a b d X Y ≠ 0)
    (hβ : 49 ≤ β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β)
    (hS : ‖b * (θ * B) - (a + X) * (θ * C)‖ = 1) (hdeep : ‖hessDet a b d X Y‖ * β < 1)
    (hreg : ‖qof a b d X Y‖ < 1 → ‖dqW b (a + X) X (Y0of a b d X Y)‖ = 1)
    (hP : ∀ j ∈ [2, 3, 4], Psi a b d B C X Y j = 0) : False := by
  have hβ7 : (7 : ℝ) ≤ β := by linarith
  have hβ0 : (0 : ℝ) < β := by linarith
  refine deep_chart ub uh uX uX1 iY hD0 hβ7 hθ hB hC hS hdeep hreg hP fun heq hLT _ => ?_
  -- the pieces again
  have hh : a + X ≠ 0 := by
    intro h
    rw [h, norm_zero] at uh
    exact zero_ne_one uh
  have iD1 : ‖hessDet a b d X Y‖ < 1 := by
    have h1 := mul_le_mul_of_nonneg_left hβ7 (norm_nonneg (hessDet a b d X Y))
    linarith [norm_nonneg (hessDet a b d X Y)]
  have ib : ‖b‖ ≤ 1 := le_of_eq ub
  have ih : ‖a + X‖ ≤ 1 := le_of_eq uh
  have ihi : ‖(a + X)⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, uh, inv_one])
  have iX : ‖X‖ ≤ 1 := le_of_eq uX
  have iY0 : ‖Y0of a b d X Y‖ ≤ 1 := int_Y0 uh iY iD1.le
  have iq : ‖qof a b d X Y‖ ≤ 1 := int_q ib ih iX iY0
  have nT : ‖Tof a b d X Y‖ = ‖qof a b d X Y‖ := norm_Tof a b d X Y
  have nL : ‖Lof a b d B C X Y‖ = ‖hessDet a b d X Y‖ * β := norm_Lof uh hθ hS
  have iU : ‖hessDet a b d X Y * B‖ ≤ ‖Lof a b d B C X Y‖ := by
    rw [nL]
    exact norm_DB hB
  have iV : ‖hessDet a b d X Y * C‖ ≤ ‖Lof a b d B C X Y‖ := by
    rw [nL]
    exact norm_DB hC
  have idq : ‖dqW b (a + X) X (Y0of a b d X Y)‖ ≤ 1 := int_dq ib ih iX iY0
  have nW : ‖Wof a b d X Y‖ =
      ‖dqW b (a + X) X (Y0of a b d X Y)‖ * ‖hessDet a b d X Y‖ := by
    unfold Wof
    rw [norm_mul, norm_HW ub uX uX1 uh]
  have hDpos : 0 < ‖hessDet a b d X Y‖ := norm_pos_iff.mpr hD0
  have hTpos : 0 < ‖Tof a b d X Y‖ := lt_of_le_of_lt (norm_nonneg _) hLT
  have hT1 : ‖Tof a b d X Y‖ ≤ 1 := by
    rw [nT]
    exact iq
  -- on the boundary `T` is small, so the point is cubic and `‖W‖ = ‖D‖`
  have hW1 : ‖Wof a b d X Y‖ < 1 := by
    rw [nW]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) idq) iD1
  have hTlt : ‖Tof a b d X Y‖ < 1 :=
    lt_of_sq_lt zero_le_one (by rw [heq, one_pow]; exact hW1)
  have udq := hreg (by rw [← nT]; exact hTlt)
  have nW' : ‖Wof a b d X Y‖ = ‖hessDet a b d X Y‖ := by rw [nW, udq, one_mul]
  have hym : ‖hessDet a b d X Y‖ ≤ ‖Tof a b d X Y‖ ^ 2 := le_of_eq (by rw [heq, nW'])
  -- `‖E₄‖ ≤ ‖D‖ ‖T‖⁷`
  have hE : ‖eval (ptOf a b d B C X Y) (errN 4)‖ ≤
      ‖hessDet a b d X Y‖ * ‖Tof a b d X Y‖ ^ 7 := by
    refine Wt22.err_le (wtChk_ok (by decide)) ih ihi iq ib iX iY0 iD1.le iU iV
      fun n1 n2 n3 _ hn3 hw => ?_
    exact prof_le (norm_nonneg _) (le_of_eq nT.symm) (norm_nonneg _) hLT.le (norm_nonneg _) hym
      hT1 hn3 (by omega)
  -- `‖L‖ = ‖D‖ β ≥ 49 ‖D‖`
  rw [nL]
  have h1 : ‖eval (ptOf a b d B C X Y) (errN 4)‖ * 7 ≤
      ‖hessDet a b d X Y‖ * ‖Tof a b d X Y‖ ^ 7 * 7 :=
    mul_le_mul_of_nonneg_right hE (by norm_num)
  have hpos : 0 < ‖hessDet a b d X Y‖ * ‖Tof a b d X Y‖ ^ 7 := mul_pos hDpos (pow_pos hTpos 7)
  have h2 : ‖hessDet a b d X Y‖ * ‖Tof a b d X Y‖ ^ 7 * 7 <
      ‖hessDet a b d X Y‖ * ‖Tof a b d X Y‖ ^ 7 * β :=
    mul_lt_mul_of_pos_left (by linarith) hpos
  have e : ‖Tof a b d X Y‖ ^ 7 * (‖hessDet a b d X Y‖ * β) =
      ‖hessDet a b d X Y‖ * ‖Tof a b d X Y‖ ^ 7 * β := by ring
  rw [e]
  exact lt_of_le_of_lt h1 h2

end NahmDR.Deep22
