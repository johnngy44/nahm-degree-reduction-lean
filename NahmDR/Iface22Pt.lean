import NahmDR.Iface22

/-!
# The shallow and interface places: the statements at a point

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.2,
"Shallow and interface places". Let `(a, b; b, d)`, the shifts `B, C` and the point `(X, Y)` be
in `ℂ₇`, with `a, d` integral, `b`, `X`, `1 + X`, `h = a + X` units, `Y` integral and
`D = (a + X)(d + Y) - b²` small and nonzero. Let `‖B‖, ‖C‖ ≤ β`, `‖θ‖ β = 1`, and let the point
be nonsoft: `S = b(θB) - h(θC)` is a unit. Let the discriminant of the cubic `q` be a unit.

* `qof_eq`, `dq_eq`: in the chart of `Wt22.lean`, `q` and `q'` are the cubic `q(h)` of
  `Cubic22.lean` and its derivative; `hreg_of_disc`: its roots are simple.
* `shallow_chart`: `Ψ₂ = Ψ₃ = 0` is impossible if `1 < ‖D‖ β` (that is `0 < v(D) < k`).
* `iface_point`: if `‖D‖ β = 1` (`v(D) = k`), `Ψ₁ = D³ r` and `Ψ₂ = Ψ₃ = Ψ₄ = 0`, then the point
  is cubic (`q(h)` is small, `q'(h)` a unit) and `‖r‖ ‖θ‖³ = 1`, that is `v₇(r) = -3k`.
* `iface_unique`: two such points with the same residue of `h` are equal.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.Wt22 NahmDR.Deep22

open NahmDR.Cubic22 (qcub dqcub discQ)

namespace NahmDR.Iface22

/-- The facts at a nonsoft interface point. -/
structure IfaceFacts (a b d B C θ r X Y : C7) : Prop where
  nD : ‖hessDet a b d X Y‖ = ‖θ‖
  sθ : ‖θ‖ < 1
  hθ0 : θ ≠ 0
  uw : ‖hessDet a b d X Y / θ‖ = 1
  uℓ : ‖(a + X) * (b * (θ * B) - (a + X) * (θ * C))‖ = 1
  eL : Lof a b d B C X Y =
    hessDet a b d X Y / θ * ((a + X) * (b * (θ * B) - (a + X) * (θ * C)))
  sq : ‖qcub a b d (a + X)‖ < 1
  udq : ‖dqcub a b d (a + X)‖ = 1
  eT : Tof a b d X Y = qcub a b d (a + X) / 6
  sT : ‖Tof a b d X Y‖ < 1
  sW : ‖Wof a b d X Y‖ ≤ ‖θ‖
  sE1 : ‖eval (ptOf a b d B C X Y) (errN 1)‖ ≤ ‖θ‖
  uρ : ‖r * θ ^ 3‖ = 1
  e1 : cVal 1 (Lof a b d B C X Y) (Tof a b d X Y) (Wof a b d X Y) +
      eval (ptOf a b d B C X Y) (errN 1) =
    r * θ ^ 3 * (a + X) ^ 3 * (hessDet a b d X Y / θ) ^ 3
  e2 : cVal 2 (Lof a b d B C X Y) (Tof a b d X Y) (Wof a b d X Y) +
      eval (ptOf a b d B C X Y) (errN 2) = 0
  ipt : ∀ i, ‖ptOf a b d B C X Y i‖ ≤ 1

variable {a b d B C θ r X Y X' Y' : C7} {β : ℝ}

/-! ## The cubic in the chart -/

/-- `h Y₀ = b² - d h`. -/
theorem Y0_mul (hh : a + X ≠ 0) : (a + X) * Y0of a b d X Y = b ^ 2 - d * (a + X) := by
  have hinv : (a + X) * (a + X)⁻¹ = 1 := mul_inv_cancel₀ hh
  unfold Y0of hessDet
  linear_combination (-((a + X) * (d + Y) - b ^ 2)) * hinv

/-- The `q` of the chart is the cubic `q(h)`. -/
theorem qof_eq (hh : a + X ≠ 0) : qof a b d X Y = qcub a b d (a + X) := by
  have e0 := Y0_mul (b := b) (d := d) (Y := Y) hh
  unfold qof qW qcub
  linear_combination
    ((a + X) * ((a + X) + (a + X) * Y0of a b d X Y + (b ^ 2 - d * (a + X)))) * e0

/-- The `q'` of the chart is the derivative of the cubic. -/
theorem dq_eq (hh : a + X ≠ 0) :
    dqW b (a + X) X (Y0of a b d X Y) = dqcub a b d (a + X) := by
  have e0 := Y0_mul (b := b) (d := d) (Y := Y) hh
  unfold dqW dqcub
  linear_combination
    (3 * ((a + X) * Y0of a b d X Y) + 3 * (b ^ 2 - d * (a + X)) + 3 * (a + X) - 2 * b ^ 2) * e0

/-- `Y₀ = b²/h - d`. -/
theorem Y0_eq (hh : a + X ≠ 0) : Y0of a b d X Y = b ^ 2 * (a + X)⁻¹ - d := by
  have hinv : (a + X) * (a + X)⁻¹ = 1 := mul_inv_cancel₀ hh
  have e0 := Y0_mul (b := b) (d := d) (Y := Y) hh
  linear_combination (a + X)⁻¹ * e0 - (Y0of a b d X Y + d) * hinv

/-- **Simple roots in the chart**: if the discriminant of `q` is a unit and `q(h)` is small,
then `q'(h)` is a unit. -/
theorem hreg_of_disc (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (id : ‖d‖ ≤ 1) (uh : ‖a + X‖ = 1)
    (hdisc : ‖discQ a b d‖ = 1) :
    ‖qof a b d X Y‖ < 1 → ‖dqW b (a + X) X (Y0of a b d X Y)‖ = 1 := by
  intro hq
  have hh := ne_of_unit uh
  rw [qof_eq hh] at hq
  rw [dq_eq hh]
  exact Cubic22.simple_root_q ia ib id (le_of_eq uh) hdisc hq

/-- `W` is the value of the polynomial `wW` at the point of the chart. -/
theorem Wof_eval : eval (ptOf a b d B C X Y) wW = Wof a b d X Y := by
  rw [eval_wW]
  unfold ptOf Wof
  rw [pt30, pt0, pt31, pt32, pt33]

/-- At a determinant-nonunit point `h = a + X` is a unit. -/
theorem unit_h (ia : ‖a‖ ≤ 1) (ub : ‖b‖ = 1) (id : ‖d‖ ≤ 1) (iX : ‖X‖ ≤ 1) (iY : ‖Y‖ ≤ 1)
    (sD : ‖hessDet a b d X Y‖ < 1) : ‖a + X‖ = 1 := by
  have ih : ‖a + X‖ ≤ 1 := i_add ia iX
  have idY : ‖d + Y‖ ≤ 1 := i_add id iY
  have hprod : ‖(a + X) * (d + Y)‖ = 1 := by
    have e : (a + X) * (d + Y) = b ^ 2 + hessDet a b d X Y := by
      unfold hessDet
      ring
    have hlt : ‖hessDet a b d X Y‖ < ‖b ^ 2‖ := by
      rw [norm_pow, ub, one_pow]
      exact sD
    rw [e, ultra_norm_add_of_lt hlt, norm_pow, ub, one_pow]
  rw [norm_mul] at hprod
  by_contra hne
  have hlt : ‖a + X‖ < 1 := lt_of_le_of_ne ih hne
  have h1 : ‖a + X‖ * ‖d + Y‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) idY) hlt
  rw [hprod] at h1
  exact lt_irrefl _ h1

/-! ## The standing facts at a nonsoft point -/

/-- The sizes of the quantities of the chart at a nonsoft point with small determinant. -/
theorem ns_facts (ub : ‖b‖ = 1) (uh : ‖a + X‖ = 1) (uX : ‖X‖ = 1) (uX1 : ‖1 + X‖ = 1)
    (iY : ‖Y‖ ≤ 1) (sD : ‖hessDet a b d X Y‖ < 1) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β)
    (hC : ‖C‖ ≤ β) (hS : ‖b * (θ * B) - (a + X) * (θ * C)‖ = 1) :
    ‖(a + X)⁻¹‖ ≤ 1 ∧ ‖Y0of a b d X Y‖ ≤ 1 ∧ ‖qof a b d X Y‖ ≤ 1 ∧
      ‖Tof a b d X Y‖ = ‖qof a b d X Y‖ ∧
      ‖Lof a b d B C X Y‖ = ‖hessDet a b d X Y‖ * β ∧
      ‖hessDet a b d X Y * B‖ ≤ ‖Lof a b d B C X Y‖ ∧
      ‖hessDet a b d X Y * C‖ ≤ ‖Lof a b d B C X Y‖ ∧
      ‖Wof a b d X Y‖ = ‖dqW b (a + X) X (Y0of a b d X Y)‖ * ‖hessDet a b d X Y‖ ∧
      ‖dqW b (a + X) X (Y0of a b d X Y)‖ ≤ 1 := by
  have ib : ‖b‖ ≤ 1 := le_of_eq ub
  have ih : ‖a + X‖ ≤ 1 := le_of_eq uh
  have ihi : ‖(a + X)⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, uh, inv_one])
  have iX : ‖X‖ ≤ 1 := le_of_eq uX
  have iY0 : ‖Y0of a b d X Y‖ ≤ 1 := int_Y0 uh iY sD.le
  have iq : ‖qof a b d X Y‖ ≤ 1 := int_q ib ih iX iY0
  have nL : ‖Lof a b d B C X Y‖ = ‖hessDet a b d X Y‖ * β := norm_Lof uh hθ hS
  have iU : ‖hessDet a b d X Y * B‖ ≤ ‖Lof a b d B C X Y‖ := by
    rw [nL]
    exact norm_DB hB
  have iV : ‖hessDet a b d X Y * C‖ ≤ ‖Lof a b d B C X Y‖ := by
    rw [nL]
    exact norm_DB hC
  have nW : ‖Wof a b d X Y‖ =
      ‖dqW b (a + X) X (Y0of a b d X Y)‖ * ‖hessDet a b d X Y‖ := by
    unfold Wof
    rw [norm_mul, norm_HW ub uX uX1 uh]
  exact ⟨ihi, iY0, iq, norm_Tof a b d X Y, nL, iU, iV, nW, int_dq ib ih iX iY0⟩

/-! ## The shallow places -/

/-- **No shallow nonsoft point**: `0 < v(D) < k` is impossible. -/
theorem shallow_chart (ia : ‖a‖ ≤ 1) (ub : ‖b‖ = 1) (id : ‖d‖ ≤ 1) (uh : ‖a + X‖ = 1)
    (uX : ‖X‖ = 1) (uX1 : ‖1 + X‖ = 1) (iY : ‖Y‖ ≤ 1) (hD0 : hessDet a b d X Y ≠ 0)
    (sD : ‖hessDet a b d X Y‖ < 1) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β)
    (hS : ‖b * (θ * B) - (a + X) * (θ * C)‖ = 1) (hsh : 1 < ‖hessDet a b d X Y‖ * β)
    (hdisc : ‖discQ a b d‖ = 1) (hP : ∀ j ∈ [2, 3], Psi a b d B C X Y j = 0) : False := by
  have hh : a + X ≠ 0 := ne_of_unit uh
  have ib : ‖b‖ ≤ 1 := le_of_eq ub
  have ih : ‖a + X‖ ≤ 1 := le_of_eq uh
  have iX : ‖X‖ ≤ 1 := le_of_eq uX
  obtain ⟨ihi, iY0, iq, nT, nL, iU, iV, nW, idq⟩ :=
    ns_facts (d := d) (B := B) (C := C) ub uh uX uX1 iY sD hθ hB hC hS
  have hDpos : 0 < ‖hessDet a b d X Y‖ := norm_pos_iff.mpr hD0
  have hR : 1 < ‖Lof a b d B C X Y‖ := by
    rw [nL]
    exact hsh
  have mem : ∀ j ∈ [2, 3], j ∈ [1, 2, 3, 4] := by
    intro j hj
    have hc : j = 2 ∨ j = 3 := by simpa using hj
    rcases hc with h | h <;> simp [h]
  have eqn : ∀ j ∈ [2, 3], cVal j (Lof a b d B C X Y) (Tof a b d X Y) (Wof a b d X Y) +
      eval (ptOf a b d B C X Y) (errN j) = 0 := by
    intro j hj
    have h := weighted_pt (B := B) (C := C) hh hD0 (mem j hj)
    rw [hP j hj, mul_zero] at h
    exact h.symm
  have err : ∀ j ∈ [2, 3], ∀ M : ℝ,
      (∀ n1 n2 n3 : ℕ, n2 ≤ j + 1 → 1 ≤ n3 → 2 * j + 1 ≤ n1 + n2 + 2 * n3 →
        ‖qof a b d X Y‖ ^ n1 * ‖Lof a b d B C X Y‖ ^ n2 * ‖hessDet a b d X Y‖ ^ n3 ≤ M) →
      ‖eval (ptOf a b d B C X Y) (errN j)‖ ≤ M := by
    intro j hj M hM
    exact Wt22.err_le (wtChk_ok (mem j hj)) ih ihi iq ib iX iY0 sD.le iU iV hM
  refine shallow_abs (δ := ‖hessDet a b d X Y‖) (eqn 2 (by decide)) (eqn 3 (by decide)) hR ?_
    hDpos sD ?_ ?_ ?_ ?_
  · rw [nT]
    exact iq
  · rw [nW]
    exact mul_le_of_le_one_left (norm_nonneg _) idq
  · intro hT
    rw [nT] at hT
    rw [nW, hreg_of_disc ia ib id uh hdisc hT, one_mul]
  · refine err 2 (by decide) _ fun n1 n2 n3 h2 h3 _ => ?_
    exact prof_one (norm_nonneg _) iq hR.le (norm_nonneg _) sD.le (by omega) h3
  · intro hT
    rw [nT] at hT
    refine err 3 (by decide) _ fun n1 n2 n3 h2 h3 hw => ?_
    exact prof_two (norm_nonneg _) hT hR.le sD.le (by omega) (by omega)

/-! ## The interface -/

/-- **A nonsoft interface point** (`v(D) = k`) is cubic, and `v₇(r) = -3k`. -/
theorem iface_point (ia : ‖a‖ ≤ 1) (ub : ‖b‖ = 1) (id : ‖d‖ ≤ 1) (uh : ‖a + X‖ = 1)
    (uX : ‖X‖ = 1) (uX1 : ‖1 + X‖ = 1) (iY : ‖Y‖ ≤ 1) (hD0 : hessDet a b d X Y ≠ 0)
    (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β)
    (hS : ‖b * (θ * B) - (a + X) * (θ * C)‖ = 1) (hint : ‖hessDet a b d X Y‖ * β = 1)
    (hdisc : ‖discQ a b d‖ = 1)
    (h1 : Psi a b d B C X Y 1 = hessDet a b d X Y ^ 3 * r)
    (hP : ∀ j ∈ [2, 3, 4], Psi a b d B C X Y j = 0) : IfaceFacts a b d B C θ r X Y := by
  have hβ0 : (0 : ℝ) < β := by linarith
  have hh : a + X ≠ 0 := ne_of_unit uh
  have ib : ‖b‖ ≤ 1 := le_of_eq ub
  have ih : ‖a + X‖ ≤ 1 := le_of_eq uh
  have iX : ‖X‖ ≤ 1 := le_of_eq uX
  have nD : ‖hessDet a b d X Y‖ = ‖θ‖ := mul_right_cancel₀ hβ0.ne' (hint.trans hθ.symm)
  have sθ : ‖θ‖ < 1 := by
    have h7 := mul_le_mul_of_nonneg_left hβ (norm_nonneg θ)
    linarith [norm_nonneg θ]
  have hθn : ‖θ‖ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hθ
    exact zero_ne_one hθ
  have hθ0 : θ ≠ 0 := fun h0 => hθn (by rw [h0, norm_zero])
  have sD : ‖hessDet a b d X Y‖ < 1 := by
    rw [nD]
    exact sθ
  obtain ⟨ihi, iY0, iq, nT, nL, iU, iV, nW, idq⟩ :=
    ns_facts (d := d) (B := B) (C := C) ub uh uX uX1 iY sD hθ hB hC hS
  have nL1 : ‖Lof a b d B C X Y‖ = 1 := by
    rw [nL]
    exact hint
  have iU1 : ‖hessDet a b d X Y * B‖ ≤ 1 := le_of_le_of_eq iU nL1
  have iV1 : ‖hessDet a b d X Y * C‖ ≤ 1 := le_of_le_of_eq iV nL1
  have mem : ∀ j ∈ [2, 3, 4], j ∈ [1, 2, 3, 4] := by
    intro j hj
    have hc : j = 2 ∨ j = 3 ∨ j = 4 := by simpa using hj
    rcases hc with h | h | h <;> simp [h]
  -- the errors are at most `‖D‖`
  have err : ∀ j ∈ [1, 2, 3, 4],
      ‖eval (ptOf a b d B C X Y) (errN j)‖ ≤ ‖hessDet a b d X Y‖ := by
    intro j hj
    refine Wt22.err_le (wtChk_ok hj) ih ihi iq ib iX iY0 sD.le iU iV fun n1 n2 n3 _ h3 _ => ?_
    have h := prof_one (norm_nonneg (qof a b d X Y)) iq (le_of_eq nL1.symm)
      (norm_nonneg (hessDet a b d X Y)) sD.le (le_refl n2) h3 (n1 := n1)
    exact le_trans h (le_of_eq (by rw [nL1, one_pow, one_mul]))
  have errlt : ∀ j ∈ [1, 2, 3, 4], ‖eval (ptOf a b d B C X Y) (errN j)‖ < 1 := fun j hj =>
    lt_of_le_of_lt (err j hj) sD
  -- the equations
  have eqn : ∀ j ∈ [2, 3, 4], cVal j (Lof a b d B C X Y) (Tof a b d X Y) (Wof a b d X Y) +
      eval (ptOf a b d B C X Y) (errN j) = 0 := by
    intro j hj
    have h := weighted_pt (B := B) (C := C) hh hD0 (mem j hj)
    rw [hP j hj, mul_zero] at h
    exact h.symm
  have iT : ‖Tof a b d X Y‖ ≤ 1 := by
    rw [nT]
    exact iq
  have iW : ‖Wof a b d X Y‖ ≤ 1 := by
    rw [nW]
    exact mul_le_one₀ idq (norm_nonneg _) sD.le
  -- the point is cubic
  have sT : ‖Tof a b d X Y‖ < 1 :=
    iface_cubic_abs (eqn 2 (by decide)) (eqn 3 (by decide)) (eqn 4 (by decide)) nL1 iT iW
      (errlt 2 (by decide)) (errlt 3 (by decide)) (errlt 4 (by decide))
  have sqof : ‖qof a b d X Y‖ < 1 := by
    rw [← nT]
    exact sT
  have sq : ‖qcub a b d (a + X)‖ < 1 := by
    rw [← qof_eq (b := b) (d := d) (Y := Y) hh]
    exact sqof
  have udq : ‖dqcub a b d (a + X)‖ = 1 := Cubic22.simple_root_q ia ib id ih hdisc sq
  have nW' : ‖Wof a b d X Y‖ = ‖hessDet a b d X Y‖ := by
    rw [nW, dq_eq hh, udq, one_mul]
  have sW1 : ‖Wof a b d X Y‖ < 1 := by
    rw [nW']
    exact sD
  -- the first coefficient
  have w1 := weighted_pt (B := B) (C := C) hh hD0 (j := 1) (by decide)
  have u1 : ‖cVal 1 (Lof a b d B C X Y) (Tof a b d X Y) (Wof a b d X Y) +
      eval (ptOf a b d B C X Y) (errN 1)‖ = 1 :=
    iface_one_abs nL1 sT sW1 (errlt 1 (by decide))
  have uρ : ‖r * θ ^ 3‖ = 1 := by
    rw [← w1, h1, norm_mul, norm_pow, uh, one_pow, one_mul, norm_mul, norm_pow, nD] at u1
    rw [norm_mul, norm_pow, mul_comm]
    exact u1
  have hwθ : hessDet a b d X Y / θ * θ = hessDet a b d X Y := div_mul_cancel₀ _ hθ0
  have hw3 : (hessDet a b d X Y / θ) ^ 3 * θ ^ 3 = hessDet a b d X Y ^ 3 := by
    rw [← mul_pow, hwθ]
  refine ⟨nD, sθ, hθ0, ?_, ?_, ?_, sq, udq, ?_, sT, le_of_eq (nW'.trans nD),
    le_of_le_of_eq (err 1 (by decide)) nD, uρ, ?_, eqn 2 (by decide), ?_⟩
  · rw [norm_div, nD, div_self hθn]
  · rw [norm_mul, uh, hS, one_mul]
  · unfold Lof
    linear_combination (-((a + X) * (b * B - (a + X) * C))) * hwθ
  · unfold Tof
    rw [qof_eq hh]
  · rw [← w1, h1]
    linear_combination (-((a + X) ^ 3 * r)) * hw3
  · unfold ptOf
    exact fun i => ptW_le_all ih ihi iq ib iX iY0 sD.le iU1 iV1 i

/-- The coordinates of the chart at two interface points. -/
theorem ptOf_sub (ia : ‖a‖ ≤ 1) (ub : ‖b‖ = 1) (id : ‖d‖ ≤ 1) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (uh : ‖a + X‖ = 1) (uh' : ‖a + X'‖ = 1)
    (F : IfaceFacts a b d B C θ r X Y) {ε : ℝ} (hhε : ‖(a + X) - (a + X')‖ ≤ ε)
    (hwε : ‖hessDet a b d X Y / θ - hessDet a b d X' Y' / θ‖ ≤ ε) :
    (∀ i, ‖ptOf a b d B C X Y i - ptOf a b d B C X' Y' i‖ ≤ ε) ∧
      ‖ptOf a b d B C X Y 33 - ptOf a b d B C X' Y' 33‖ ≤ ‖θ‖ * ε := by
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg _) hhε
  have hh0 : a + X ≠ 0 := ne_of_unit uh
  have hh0' : a + X' ≠ 0 := ne_of_unit uh'
  have hinv : (a + X) * (a + X)⁻¹ = 1 := mul_inv_cancel₀ hh0
  have hinv' : (a + X') * (a + X')⁻¹ = 1 := mul_inv_cancel₀ hh0'
  have ib : ‖b‖ ≤ 1 := le_of_eq ub
  have ih : ‖a + X‖ ≤ 1 := le_of_eq uh
  have ih' : ‖a + X'‖ ≤ 1 := le_of_eq uh'
  have ihi : ‖(a + X)⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, uh, inv_one])
  have ihi' : ‖(a + X')⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, uh', inv_one])
  obtain ⟨i3, i2', i1', -⟩ := Cubic22.norm_k ia ib id
  have iu : ‖θ * B‖ ≤ 1 := by
    rw [norm_mul]
    exact le_trans (mul_le_mul_of_nonneg_left hB (norm_nonneg θ)) (le_of_eq hθ)
  have iv : ‖θ * C‖ ≤ 1 := by
    rw [norm_mul]
    exact le_trans (mul_le_mul_of_nonneg_left hC (norm_nonneg θ)) (le_of_eq hθ)
  have hwθ : hessDet a b d X Y / θ * θ = hessDet a b d X Y := div_mul_cancel₀ _ F.hθ0
  have hwθ' : hessDet a b d X' Y' / θ * θ = hessDet a b d X' Y' := div_mul_cancel₀ _ F.hθ0
  -- the coordinates
  have d2 : ‖qof a b d X Y - qof a b d X' Y'‖ ≤ ε := by
    have e : qcub a b d (a + X) - qcub a b d (a + X') =
        ((a + X) - (a + X')) *
          (Cubic22.k3 d * ((a + X) ^ 2 + (a + X) * (a + X') + (a + X') ^ 2) +
            Cubic22.k2 b d * ((a + X) + (a + X')) + Cubic22.k1 a b) := by
      rw [Cubic22.qcub_eq, Cubic22.qcub_eq]
      ring
    rw [qof_eq hh0, qof_eq hh0', e]
    exact nm_le' hhε
      (i_add
        (i_add (i_mul i3 (i_add (i_add (i_pow ih 2) (i_mul ih ih')) (i_pow ih' 2)))
          (i_mul i2' (i_add ih ih')))
        i1')
  have d26 : ‖(a + X)⁻¹ - (a + X')⁻¹‖ ≤ ε := by
    have e : (a + X)⁻¹ - (a + X')⁻¹ = -(((a + X) - (a + X')) * (a + X)⁻¹ * (a + X')⁻¹) := by
      linear_combination (-(a + X)⁻¹) * hinv' + (a + X')⁻¹ * hinv
    rw [e, norm_neg]
    exact nm_le' (nm_le' hhε ihi) ihi'
  have d31 : ‖X - X'‖ ≤ ε := by
    have e : X - X' = (a + X) - (a + X') := by ring
    rw [e]
    exact hhε
  have d32 : ‖Y0of a b d X Y - Y0of a b d X' Y'‖ ≤ ε := by
    have e : b ^ 2 * (a + X)⁻¹ - d - (b ^ 2 * (a + X')⁻¹ - d) =
        b ^ 2 * ((a + X)⁻¹ - (a + X')⁻¹) := by ring
    rw [Y0_eq hh0, Y0_eq hh0', e]
    exact nm_le (i_pow ib 2) d26
  have d33 : ‖hessDet a b d X Y - hessDet a b d X' Y'‖ ≤ ‖θ‖ * ε := by
    have e : hessDet a b d X Y - hessDet a b d X' Y' =
        θ * (hessDet a b d X Y / θ - hessDet a b d X' Y' / θ) := by
      linear_combination (-1 : C7) * hwθ + hwθ'
    rw [e, norm_mul]
    exact mul_le_mul_of_nonneg_left hwε (norm_nonneg θ)
  have d33' : ‖hessDet a b d X Y - hessDet a b d X' Y'‖ ≤ ε :=
    le_trans d33 (mul_le_of_le_one_left hε0 (le_of_lt F.sθ))
  have d34 : ‖hessDet a b d X Y * B - hessDet a b d X' Y' * B‖ ≤ ε := by
    have e : hessDet a b d X Y * B - hessDet a b d X' Y' * B =
        (hessDet a b d X Y / θ - hessDet a b d X' Y' / θ) * (θ * B) := by
      linear_combination (-B) * hwθ + B * hwθ'
    rw [e]
    exact nm_le' hwε iu
  have d35 : ‖hessDet a b d X Y * C - hessDet a b d X' Y' * C‖ ≤ ε := by
    have e : hessDet a b d X Y * C - hessDet a b d X' Y' * C =
        (hessDet a b d X Y / θ - hessDet a b d X' Y' / θ) * (θ * C) := by
      linear_combination (-C) * hwθ + C * hwθ'
    rw [e]
    exact nm_le' hwε iv
  unfold ptOf
  refine ⟨fun i => ptW_sub_le hε0 hhε d2 d26 d31 d32 d33' d34 d35 i, ?_⟩
  rw [pt33, pt33]
  exact d33

/-- **Uniqueness on the interface**: two nonsoft interface points with the same residue of
`h = a + X` are equal. -/
theorem iface_unique (ia : ‖a‖ ≤ 1) (ub : ‖b‖ = 1) (id : ‖d‖ ≤ 1) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (uh : ‖a + X‖ = 1) (uh' : ‖a + X'‖ = 1)
    (F : IfaceFacts a b d B C θ r X Y) (F' : IfaceFacts a b d B C θ r X' Y')
    (hclose : ‖(a + X) - (a + X')‖ < 1) : X = X' ∧ Y = Y' := by
  have ib : ‖b‖ ≤ 1 := le_of_eq ub
  have ih : ‖a + X‖ ≤ 1 := le_of_eq uh
  have ih' : ‖a + X'‖ ≤ 1 := le_of_eq uh'
  have hh0 : a + X ≠ 0 := ne_of_unit uh
  obtain ⟨i3, i2', i1', -⟩ := Cubic22.norm_k ia ib id
  have iu : ‖θ * B‖ ≤ 1 := by
    rw [norm_mul]
    exact le_trans (mul_le_mul_of_nonneg_left hB (norm_nonneg θ)) (le_of_eq hθ)
  have iv : ‖θ * C‖ ≤ 1 := by
    rw [norm_mul]
    exact le_trans (mul_le_mul_of_nonneg_left hC (norm_nonneg θ)) (le_of_eq hθ)
  -- the constant `σ`
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = max ‖θ‖ (max ‖Tof a b d X Y‖ ‖Tof a b d X' Y'‖) := ⟨_, rfl⟩
  have hσ1 : σ < 1 := by
    rw [hσ]
    exact max_lt F.sθ (max_lt F.sT F'.sT)
  have hθσ : ‖θ‖ ≤ σ := by
    rw [hσ]
    exact le_max_left _ _
  have sT : ‖Tof a b d X Y‖ ≤ σ := by
    rw [hσ]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have sT' : ‖Tof a b d X' Y'‖ ≤ σ := by
    rw [hσ]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  -- the divided difference of `q`
  obtain ⟨qd, hqd⟩ : ∃ qd : C7,
      qd = Cubic22.k3 d * ((a + X) ^ 2 + (a + X) * (a + X') + (a + X') ^ 2) +
        Cubic22.k2 b d * ((a + X) + (a + X')) + Cubic22.k1 a b := ⟨_, rfl⟩
  have uqd : ‖qd‖ = 1 := by
    have e : qd = dqcub a b d (a + X) +
        -(((a + X) - (a + X')) * (Cubic22.k3 d * (2 * (a + X) + (a + X')) + Cubic22.k2 b d)) := by
      rw [hqd, Cubic22.dqcub_eq]
      ring
    have hlt : ‖-(((a + X) - (a + X')) *
        (Cubic22.k3 d * (2 * (a + X) + (a + X')) + Cubic22.k2 b d))‖ <
        ‖dqcub a b d (a + X)‖ := by
      rw [F.udq, norm_neg]
      exact lt_of_le_of_lt
        (nm_le' le_rfl (i_add (i_mul i3 (i_add (i_mul i2 ih) ih')) i2')) hclose
    rw [e, ultra_norm_add_of_lt hlt, F.udq]
  have uτ : ‖qd / 6‖ = 1 := by rw [norm_div, uqd, u6, div_one]
  have eT : Tof a b d X Y - Tof a b d X' Y' = qd / 6 * ((a + X) - (a + X')) := by
    rw [F.eT, F'.eT, hqd, Cubic22.qcub_eq, Cubic22.qcub_eq]
    ring
  have eℓ : (a + X) * (b * (θ * B) - (a + X) * (θ * C)) -
      (a + X') * (b * (θ * B) - (a + X') * (θ * C)) =
      (b * (θ * B) - θ * C * ((a + X) + (a + X'))) * ((a + X) - (a + X')) := by ring
  have iℓt : ‖b * (θ * B) - θ * C * ((a + X) + (a + X'))‖ ≤ 1 :=
    i_sub (i_mul ib iu) (i_mul iv (i_add ih ih'))
  -- the Lipschitz bounds
  have hhε : ‖(a + X) - (a + X')‖ ≤
      max ‖(a + X) - (a + X')‖ ‖hessDet a b d X Y / θ - hessDet a b d X' Y' / θ‖ :=
    le_max_left _ _
  have hwε : ‖hessDet a b d X Y / θ - hessDet a b d X' Y' / θ‖ ≤
      max ‖(a + X) - (a + X')‖ ‖hessDet a b d X Y / θ - hessDet a b d X' Y' / θ‖ :=
    le_max_right _ _
  have hε0 : 0 ≤ max ‖(a + X) - (a + X')‖ ‖hessDet a b d X Y / θ - hessDet a b d X' Y' / θ‖ :=
    le_trans (norm_nonneg _) hhε
  obtain ⟨hd, hdD⟩ := ptOf_sub (Y := Y) (Y' := Y') ia ub id hθ hB hC uh uh' F hhε hwε
  have s33 : ‖ptOf a b d B C X Y 33‖ ≤ ‖θ‖ := by
    unfold ptOf
    rw [pt33]
    exact le_of_eq F.nD
  have lip : ∀ p : QPoly, intOK p = true → hasV 33 p = true →
      ‖eval (ptOf a b d B C X Y) p - eval (ptOf a b d B C X' Y') p‖ ≤
        σ * max ‖(a + X) - (a + X')‖ ‖hessDet a b d X Y / θ - hessDet a b d X' Y' / θ‖ :=
    fun p hp hD => le_trans (lipD hε0 F.ipt F'.ipt hd hp hD s33 hdD)
      (mul_le_mul_of_nonneg_right hθσ hε0)
  have lW : ‖Wof a b d X Y - Wof a b d X' Y'‖ ≤
      σ * max ‖(a + X) - (a + X')‖ ‖hessDet a b d X Y / θ - hessDet a b d X' Y' / θ‖ := by
    rw [← Wof_eval (a := a) (b := b) (d := d) (B := B) (C := C) (X := X) (Y := Y),
      ← Wof_eval (a := a) (b := b) (d := d) (B := B) (C := C) (X := X') (Y := Y')]
    exact lip wW chkWD_ok.1 chkWD_ok.2
  obtain ⟨-, -, int1, -, hD1, -⟩ := wt_facts (wtChk_ok (j := 1) (by decide))
  obtain ⟨-, -, int2, -, hD2, -⟩ := wt_facts (wtChk_ok (j := 2) (by decide))
  have lE1 := lip (errN 1) int1 hD1
  have lE2 := lip (errN 2) int2 hD2
  -- the abstract statement
  obtain ⟨e, ew⟩ := uniq_abs hσ1 uh uh' F.uw F'.uw F.uℓ F'.uℓ iℓt uτ F.uρ F.eL F'.eL eℓ eT sT sT'
    (le_trans F.sW hθσ) (le_trans F'.sW hθσ) (le_trans F.sE1 hθσ) (le_trans F'.sE1 hθσ) lW lE1
    lE2 F.e1 F'.e1 F.e2 F'.e2 hclose
  have eX : X = X' := add_left_cancel e
  have eD : hessDet a b d X Y = hessDet a b d X' Y' := (div_left_inj' F.hθ0).mp ew
  refine ⟨eX, ?_⟩
  rw [← eX] at eD
  unfold hessDet at eD
  have e2 : (a + X) * (d + Y) = (a + X) * (d + Y') := by linear_combination eD
  exact add_left_cancel (mul_left_cancel₀ hh0 e2)

end NahmDR.Iface22
