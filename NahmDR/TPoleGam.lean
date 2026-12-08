import NahmDR.TPoleGamSem
import NahmDR.TPoleGamOn
import NahmDR.Sec161HS

/-!
# Theorem 11.16: the gamma fibres at a place

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.26. At
the inverse residue `(1, 0, 0)` and a gamma fibre `(J̄, K̄, R̄) = (0, 4, R̄)`, `R̄ ≠ 3`, put
`α = 2 - 24 r₀` (a unit) and `T = α (X + 1) - 1`. The residue point of a determinant-unit place
lies on `T Y = X + 1` (`on_curveG`). In the rows `E1b.n.tpole` the inverse matrix has
`‖a - 1‖ < ‖7‖` and `‖b‖ < ‖7‖`, so the direction of the six normal coordinates divided by `7`
is `(0, c₂, c₃, c₅, 0)`, the same at all places; by `Sec16.place_rootG` the residue of `T` is a
root of the radical `rad` of this direction, of degree at most `2`, and different places have
different residues of `T` (`pair_G`, `Unit22.unit_unique`). If the degree is `2` and there are two
places, the residues of `T` are the two roots, and Vieta turns the two norm conditions
`∏ X ≡ ±1`, `∏ (1 + Y) ≡ ±1` into `normBad3 = true` (`norm_bad_pair`), which the census excludes.
Hence there is at most one determinant-unit place (`card_Gam`).

* `on_curveG`: the residue point lies on the curve.
* `rep_Gam`: the family `famGam αn` at the point `wH` (`Ω = Y - (1 + W)/α`).
* `unit_TG`, `om_G`, `pair_G`: `T` is a unit; the transverse coordinate; two places with the
  same residue of `T`.
* `norm_bad_pair`: Vieta and the two norms, in the residue field.
* `card_Gam`: at most one place.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.FPoly

namespace NahmDR.Sec16

/-! ## Residues -/

/-- An integral element has one residue. -/
theorem rkG_unique {z z' : Kap14.κ7} {c : C7} (h : Kap14.RK z c) (h' : Kap14.RK z' c) :
    z = z' := by
  have h2 := h.sub h'
  rw [sub_self] at h2
  exact sub_eq_zero.mp (h2.eq_zero_iff.mpr (by rw [norm_zero]; exact zero_lt_one))

/-- A list of length three. -/
theorem len3 {l : FPoly.FP} (h : l.length = 3) : ∃ r0 r1 r2, l = [r0, r1, r2] := by
  rcases l with _ | ⟨r0, l⟩
  · exact absurd h (by simp)
  rcases l with _ | ⟨r1, l⟩
  · exact absurd h (by simp)
  rcases l with _ | ⟨r2, l⟩
  · exact absurd h (by simp)
  rcases l with _ | ⟨r3, l⟩
  · exact ⟨r0, r1, r2, rfl⟩
  · exfalso
    simp only [List.length_cons] at h
    omega

/-! ## The residue point lies on the curve -/

theorem ev2_uT_gam (c : ZMod 7) (x y : Kap14.κ7) :
    BPoly.ev2 Kap14.φκ x y (TPoleCur.uT c) = Kap14.φκ c * y ^ 2 * ((1 + x) * (1 + x)) := by
  rw [TPoleCur.uT, TPoleCur.oneX, BPoly.ev2_bmul, BPoly.ev2_bmul, BPoly.ev2_badd,
    DU14.ev2_monXY, DU14.ev2_monXY, DU14.ev2_monXY, map_one]
  ring

theorem ev2_gG (α : ZMod 7) (x y : Kap14.κ7) :
    BPoly.ev2 Kap14.φκ x y (TPoleCur.gG α) = (Kap14.φκ α * (x + 1) - 1) * y - (x + 1) := by
  rw [TPoleCur.gG, BPoly.ev2_badd, BPoly.ev2_badd, BPoly.ev2_badd, DU14.ev2_monXY,
    DU14.ev2_monXY, DU14.ev2_monXY, DU14.ev2_monXY]
  simp only [map_sub, map_neg, map_one]
  ring

/-- **The residue point of a determinant-unit place lies on `T Y = X + 1`**,
`T = α (X + 1) - 1`, when `F₀ ≡ c Y² (1 + X)² (ᾱ XY + (ᾱ - 1) Y - X - 1)` at the fibre
`(1, 0, 0, 0, 4, r₀)`. -/
theorem on_curveG {r0 αn : ℕ} {c : ZMod 7} (hc : c ≠ 0)
    (hchk : TPoleCur.onCurveG r0 αn c = true) {a b d B C r X Y : C7} (ca : ‖a - 1‖ < 1)
    (cb : ‖b‖ < 1) (cd : ‖d‖ < 1) (cB : ‖B‖ < 1) (cC : ‖C - ((4 : ℕ) : C7)‖ < 1)
    (cr : ‖r - (r0 : C7)‖ < 1) (nX : ‖X‖ = 1) (n1X : ‖1 + X‖ = 1) (nY : ‖Y‖ = 1)
    (n1Y : ‖1 + Y‖ = 1) (nD : ‖hessDet a b d X Y‖ = 1) (h1 : lam a b d B C X Y 1 = r)
    (hl : ∀ j ∈ [2, 3, 4, 5], lam a b d B C X Y j = 0) :
    ‖((αn : C7) * (X + 1) - 1) * Y - (X + 1)‖ < 1 := by
  have z0 : ∀ z : C7, ‖z‖ < 1 → ‖z - ((0 : ℕ) : C7)‖ < 1 := by
    intro z hz
    rw [Nat.cast_zero, sub_zero]
    exact hz
  have ca' : ‖a - ((1 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_one]
    exact ca
  have rX := Kap14.RK_res nX.le
  have rY := Kap14.RK_res nY.le
  have pf := DU14.point_facts ca' (z0 b cb) (z0 d cd) (z0 B cB) cC cr nX n1X nY
    n1Y nD (Asm22.Psi_one h1) (Asm22.Psi_zero (hl 2 (by decide)))
    (Asm22.Psi_zero (hl 3 (by decide))) (Asm22.Psi_zero (hl 4 (by decide))) rX rY
  have hF : BPoly.ev2 Kap14.φκ (Kap14.res X) (Kap14.res Y) (DU14.F1 (DU14.stage2
      ((0 : ℕ) : ZMod 7) ((4 : ℕ) : ZMod 7) (DU14.stage1 ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7)
        ((0 : ℕ) : ZMod 7) DU14.cR)) (DU14.Dbp ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7)
      ((0 : ℕ) : ZMod 7)) ((r0 : ℕ) : ZMod 7)) = 0 := pf.1
  have hz := BPoly.ev2_of_bzero Kap14.φκ (Kap14.res X) (Kap14.res Y) hchk
  rw [BPoly.ev2_bsub, hF, zero_sub, neg_eq_zero, BPoly.ev2_bmul, ev2_uT_gam, ev2_gG] at hz
  have hy0 : Kap14.res Y ≠ 0 := rY.ne_zero nY
  have h1x : (1 : Kap14.κ7) + Kap14.res X ≠ 0 := (Kap14.RK.one.add rX).ne_zero n1X
  have hc0 : Kap14.φκ c ≠ 0 := by
    intro h
    exact hc ((ZMod.castHom_injective Kap14.κ7) (h.trans (map_zero Kap14.φκ).symm))
  have hG0 : (Kap14.φκ ((αn : ℕ) : ZMod 7) * (Kap14.res X + 1) - 1) * Kap14.res Y -
      (Kap14.res X + 1) = 0 := by
    rcases mul_eq_zero.mp hz with h | h
    · exfalso
      exact mul_ne_zero (mul_ne_zero hc0 (pow_ne_zero 2 hy0)) (mul_ne_zero h1x h1x) h
    · exact h
  have rA : Kap14.RK (Kap14.φκ ((αn : ℕ) : ZMod 7)) ((αn : ℕ) : C7) := Kap14.RK.φnat αn
  have hR := (((rA.mul (rX.add Kap14.RK.one)).sub Kap14.RK.one).mul rY).sub
    (rX.add Kap14.RK.one)
  exact hR.eq_zero_iff.mp hG0

/-! ## The family at a place -/

theorem famGam_X (αn : ℕ) :
    (famGam αn).X = sub (smul (1 / (αn : ℚ)) (add Norm22.yT (cC 1))) (cC 1) := by
  unfold famGam
  with_reducible rfl

theorem famGam_Yc (αn : ℕ) :
    (famGam αn).Yc = smul (1 / (αn : ℚ)) (add (cC 1) Norm22.yW) := by
  unfold famGam
  with_reducible rfl

theorem famGam_a (αn : ℕ) : (famGam αn).a = add (cC 1) Norm22.yA := by
  unfold famGam
  with_reducible rfl

theorem famGam_b (αn : ℕ) : (famGam αn).b = Norm22.y1 := by
  unfold famGam
  with_reducible rfl

theorem famGam_d (αn : ℕ) : (famGam αn).d = Norm22.y2 := by
  unfold famGam
  with_reducible rfl

theorem famGam_B (αn : ℕ) : (famGam αn).B = Norm22.y3 := by
  unfold famGam
  with_reducible rfl

theorem famGam_C (αn : ℕ) : (famGam αn).C = add (const nvC (1 / 2)) Norm22.yF := by
  unfold famGam
  with_reducible rfl

theorem famGam_c1 (αn : ℕ) : (famGam αn).c1 = cC 1 := by
  unfold famGam
  with_reducible rfl

theorem famGam_c1r (αn : ℕ) :
    (famGam αn).c1r = add (const nvC ((2 - (αn : ℚ)) / 24)) Norm22.y4 := by
  unfold famGam
  with_reducible rfl

/-- **A gamma family at a place**: `T = α (X + 1) - 1` with `α = αn`, the six parameters minus
the base point `(1, 0, 0, 0, 1/2, (2 - α)/24)` as normal coordinates, `Ω = Y - (1 + W)/α`. -/
theorem rep_Gam {αn : ℕ} (hα0 : (αn : C7) ≠ 0)
    (X Y W sc z1 z2 z3 z4 z5 z6 z7 u a b d B C r : C7) :
    ChartRep16 (famGam αn) (wH ((αn : C7) * (X + 1) - 1) W sc z1 z2 z3 z4
      (r - (2 - (αn : C7)) / 24) (a - 1) (C - 1 / 2) (Y - (1 + W) / (αn : C7)) b d B z5 z6 z7 u)
      a b d B C r X Y := by
  have hA : algebraMap ℚ C7 (1 / (αn : ℚ)) = 1 / (αn : C7) := by
    rw [map_div₀, map_one, map_natCast]
  have hR : algebraMap ℚ C7 ((2 - (αn : ℚ)) / 24) = (2 - (αn : C7)) / 24 := by
    simp only [map_div₀, map_sub, map_natCast, map_ofNat]
  have eX : 1 / (αn : C7) * ((αn : C7) * (X + 1) - 1 + 1) - 1 = X := by
    rw [sub_add_cancel, one_div, ← mul_assoc, inv_mul_cancel₀ hα0, one_mul,
      add_sub_cancel_right]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [famGam_X, eval_sub, eval_smul, eval_add, evH_yT, Norm22.eval_cC, Nat.cast_one, hA]
    exact eX
  · rw [famY, famGam_Yc, eval_add, eval_smul, eval_add, Norm22.eval_cC, evH_yW, evH_yO,
      Nat.cast_one, hA]
    ring
  · rw [famGam_a, eval_add, Norm22.eval_cC, evH_yA, Nat.cast_one]
    ring
  · rw [famGam_b, evH_y1]
  · rw [famGam_d, evH_y2]
  · rw [famGam_B, evH_y3]
  · rw [famGam_C, eval_add, eval_const, evH_yF, amXhalf]
    ring
  · rw [famGam_c1r, famGam_c1, eval_add, eval_const, evH_y4, Norm22.eval_cC, Nat.cast_one, hR]
    ring

/-! ## The curve `T Y = X + 1` -/

/-- On `T Y ≡ X + 1` (`1 + X`, `Y` units), `T = α (X + 1) - 1` is a unit. -/
theorem unit_TG {α X Y : C7} (h1X : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1)
    (hG : ‖(α * (X + 1) - 1) * Y - (X + 1)‖ < 1) : ‖α * (X + 1) - 1‖ = 1 := by
  have hX1 : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact h1X
  have hlt : ‖(α * (X + 1) - 1) * Y - (X + 1)‖ < ‖X + 1‖ := by
    rw [hX1]
    exact hG
  have e : (α * (X + 1) - 1) * Y = (X + 1) + ((α * (X + 1) - 1) * Y - (X + 1)) := by ring
  have h : ‖(α * (X + 1) - 1) * Y‖ = 1 := by
    rw [e, nadd_of_lt hlt, hX1]
  rw [norm_mul, hY, mul_one] at h
  exact h

/-- The transverse coordinate on `T Y = X + 1`: `Y - (1 + W)/α = W (T Y - (X + 1))`. -/
theorem om_G {α X Y T W : C7} (hα0 : α ≠ 0) (hTW : T * W = 1) (hTX : T + 1 = α * (X + 1))
    (hW : ‖W‖ = 1) : ‖Y - (1 + W) / α‖ = ‖T * Y - (X + 1)‖ := by
  have hTW' : W * T = 1 := by
    rw [mul_comm]
    exact hTW
  have e1 : (1 + W) / α = W * (X + 1) := by
    rw [div_eq_iff hα0]
    linear_combination (-1 : C7) * hTW' + W * hTX
  have e : Y - (1 + W) / α = W * (T * Y - (X + 1)) := by
    rw [e1]
    linear_combination (-Y) * hTW'
  rw [e, norm_mul, hW, one_mul]

/-- On `T Y ≡ X + 1`, two places with congruent `T = α (X + 1) - 1` have close `X` and `Y`. -/
theorem pair_G {α X Y X' Y' : C7} (hα : ‖α‖ = 1) (hT : ‖α * (X + 1) - 1‖ = 1)
    (hT' : ‖α * (X' + 1) - 1‖ = 1) (h1X' : ‖1 + X'‖ = 1)
    (hG : ‖(α * (X + 1) - 1) * Y - (X + 1)‖ < 1)
    (hG' : ‖(α * (X' + 1) - 1) * Y' - (X' + 1)‖ < 1)
    (hTT : ‖(α * (X + 1) - 1) - (α * (X' + 1) - 1)‖ < 1) : ‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1 := by
  have hXX : ‖X - X'‖ < 1 := by
    have e' : (α * (X + 1) - 1) - (α * (X' + 1) - 1) = α * (X - X') := by ring
    have h := hTT
    rw [e', norm_mul, hα, one_mul] at h
    exact h
  refine ⟨hXX, ?_⟩
  have hX1' : ‖X' + 1‖ = 1 := by
    rw [add_comm]
    exact h1X'
  obtain ⟨T, hTd⟩ : ∃ T : C7, T = α * (X + 1) - 1 := ⟨_, rfl⟩
  obtain ⟨T', hTd'⟩ : ∃ T' : C7, T' = α * (X' + 1) - 1 := ⟨_, rfl⟩
  rw [← hTd] at hT hG hTT
  rw [← hTd'] at hT' hG' hTT
  have hT0 : T ≠ 0 := by
    intro h
    rw [h, norm_zero] at hT
    exact zero_ne_one hT
  have hT0' : T' ≠ 0 := by
    intro h
    rw [h, norm_zero] at hT'
    exact zero_ne_one hT'
  have hiT : T⁻¹ * T = 1 := inv_mul_cancel₀ hT0
  have hiT' : T'⁻¹ * T' = 1 := inv_mul_cancel₀ hT0'
  have nT : ‖T⁻¹‖ = 1 := by rw [norm_inv, hT, inv_one]
  have nT' : ‖T'⁻¹‖ = 1 := by rw [norm_inv, hT', inv_one]
  have hO : ‖Y - T⁻¹ * (X + 1)‖ < 1 := by
    have e : Y - T⁻¹ * (X + 1) = T⁻¹ * (T * Y - (X + 1)) := by
      linear_combination (-Y) * hiT
    rw [e, norm_mul, nT, one_mul]
    exact hG
  have hO' : ‖Y' - T'⁻¹ * (X' + 1)‖ < 1 := by
    have e : Y' - T'⁻¹ * (X' + 1) = T'⁻¹ * (T' * Y' - (X' + 1)) := by
      linear_combination (-Y') * hiT'
    rw [e, norm_mul, nT', one_mul]
    exact hG'
  have hinv : ‖T⁻¹ - T'⁻¹‖ < 1 := Lemma223.inv_cg hT hT' hTT
  have hW : ‖T⁻¹ * (X + 1) - T'⁻¹ * (X' + 1)‖ < 1 := by
    have e : T⁻¹ * (X + 1) - T'⁻¹ * (X' + 1) =
        T⁻¹ * (X - X') + (T⁻¹ - T'⁻¹) * (X' + 1) := by ring
    rw [e]
    refine nlt_add ?_ ?_
    · rw [norm_mul, nT, one_mul]
      exact hXX
    · rw [norm_mul, hX1', mul_one]
      exact hinv
  have e2 : Y - Y' = (Y - T⁻¹ * (X + 1)) + -(Y' - T'⁻¹ * (X' + 1)) +
      (T⁻¹ * (X + 1) - T'⁻¹ * (X' + 1)) := by ring
  rw [e2]
  exact nlt_add (nlt_add hO (by rw [norm_neg]; exact hO')) hW

/-! ## Vieta and the two norms -/

/-- **Two places on a radical of degree two.** In the residue field: `t₁ ≠ t₂` are roots of
`r₀ + r₁ T + r₂ T²`, with `tᵢ = α (xᵢ + 1) - 1` and `tᵢ yᵢ = xᵢ + 1`. If `x₁ x₂ = ±1` and
`(1 + y₁)(1 + y₂) = ±1`, then `normBad3` holds. -/
theorem norm_bad_pair {al r0 r1 r2 : ZMod 7} {t1 t2 x1 x2 y1 y2 : Kap14.κ7} (hne : t1 ≠ t2)
    (h1 : BPoly.ev1 Kap14.φκ t1 [r0, r1, r2] = 0) (h2 : BPoly.ev1 Kap14.φκ t2 [r0, r1, r2] = 0)
    (ht1 : t1 = Kap14.φκ al * (x1 + 1) - 1) (ht2 : t2 = Kap14.φκ al * (x2 + 1) - 1)
    (hy1 : t1 * y1 = x1 + 1) (hy2 : t2 * y2 = x2 + 1)
    (hx : x1 * x2 = 1 ∨ x1 * x2 = -1)
    (hy : (1 + y1) * (1 + y2) = 1 ∨ (1 + y1) * (1 + y2) = -1) :
    normBad3 al r0 r1 r2 = true := by
  have hinj : Function.Injective Kap14.φκ := ZMod.castHom_injective Kap14.κ7
  obtain ⟨a, had⟩ : ∃ a : Kap14.κ7, a = Kap14.φκ al := ⟨_, rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ A0 : Kap14.κ7, A0 = Kap14.φκ r0 := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ A1 : Kap14.κ7, A1 = Kap14.φκ r1 := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2 : Kap14.κ7, A2 = Kap14.φκ r2 := ⟨_, rfl⟩
  rw [BPoly.ev1_cons, BPoly.ev1_cons, BPoly.ev1_cons, BPoly.ev1_nil, ← hA0, ← hA1, ← hA2] at h1
  rw [BPoly.ev1_cons, BPoly.ev1_cons, BPoly.ev1_cons, BPoly.ev1_nil, ← hA0, ← hA1, ← hA2] at h2
  rw [← had] at ht1 ht2
  -- Vieta
  have hS' : (t1 - t2) * (A2 * (t1 + t2) + A1) = 0 := by linear_combination h1 - h2
  have hS : A2 * (t1 + t2) + A1 = 0 := by
    rcases mul_eq_zero.mp hS' with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact h
  have hP : A2 * t1 * t2 = A0 := by linear_combination t1 * hS - h1
  -- the images of the two numbers
  have eNX : Kap14.φκ (r0 - (1 - al) * r1 + (1 - al) ^ 2 * r2) =
      A0 - (1 - a) * A1 + (1 - a) ^ 2 * A2 := by
    rw [hA0, hA1, hA2, had]
    simp only [map_sub, map_add, map_mul, map_pow, map_one]
  have eNY : Kap14.φκ ((al + 1) ^ 2 * r0 - (al + 1) * r1 + r2) =
      (a + 1) ^ 2 * A0 - (a + 1) * A1 + A2 := by
    rw [hA0, hA1, hA2, had]
    simp only [map_sub, map_add, map_mul, map_pow, map_one]
  have eX2 : Kap14.φκ (al ^ 2 * r2) = a ^ 2 * A2 := by
    rw [hA2, had, map_mul, map_pow]
  have eX2n : Kap14.φκ (-(al ^ 2 * r2)) = -(a ^ 2 * A2) := by
    rw [map_neg, eX2]
  have eY0 : Kap14.φκ (al ^ 2 * r0) = a ^ 2 * A0 := by
    rw [hA0, had, map_mul, map_pow]
  have eY0n : Kap14.φκ (-(al ^ 2 * r0)) = -(a ^ 2 * A0) := by
    rw [map_neg, eY0]
  have hNX : r0 - (1 - al) * r1 + (1 - al) ^ 2 * r2 = al ^ 2 * r2 ∨
      r0 - (1 - al) * r1 + (1 - al) ^ 2 * r2 = -(al ^ 2 * r2) := by
    rcases hx with hx | hx
    · left
      apply hinj
      rw [eNX, eX2]
      linear_combination (-1 : Kap14.κ7) * hP + (-(1 - a)) * hS + A2 * (t2 + 1 - a) * ht1 +
        A2 * a * x1 * ht2 + A2 * a ^ 2 * hx
    · right
      apply hinj
      rw [eNX, eX2n]
      linear_combination (-1 : Kap14.κ7) * hP + (-(1 - a)) * hS + A2 * (t2 + 1 - a) * ht1 +
        A2 * a * x1 * ht2 + A2 * a ^ 2 * hx
  have hNY : (al + 1) ^ 2 * r0 - (al + 1) * r1 + r2 = al ^ 2 * r0 ∨
      (al + 1) ^ 2 * r0 - (al + 1) * r1 + r2 = -(al ^ 2 * r0) := by
    rcases hy with hy | hy
    · left
      apply hinj
      rw [eNY, eY0]
      linear_combination (-(a + 1) ^ 2 + a ^ 2) * hP + (-(a + 1)) * hS +
        a ^ 2 * A2 * t1 * t2 * hy + A2 * ((a + 1) * t2 + 1) * ht1 -
        A2 * ((a + 1) * t2 + 1) * a * hy1 + A2 * a * t1 * (1 + y1) * ht2 -
        A2 * a * t1 * (1 + y1) * a * hy2
    · right
      apply hinj
      rw [eNY, eY0n]
      linear_combination (-(a + 1) ^ 2 - a ^ 2) * hP + (-(a + 1)) * hS +
        a ^ 2 * A2 * t1 * t2 * hy + A2 * ((a + 1) * t2 + 1) * ht1 -
        A2 * ((a + 1) * t2 + 1) * a * hy1 + A2 * a * t1 * (1 + y1) * ht2 -
        A2 * a * t1 * (1 + y1) * a * hy2
  unfold normBad3
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨hNX, hNY⟩

/-! ## The count -/

/-- **At most one determinant-unit place on a gamma fibre** (Theorem 11.16). The parameters:
`‖a - 1‖ < ‖7‖`, `‖b‖ < ‖7‖`, `d, B` small, `C ≡ 1/2`, `r ≡ rn ≡ (2 - αn)/24`; the products of
`X` and of `1 + Y` over the places are congruent to `±1` (the norms of the global units `X` and
`1 + Y` on the unit places). -/
theorem card_Gam {αn rn : ℕ} (hαn : Nat.Coprime 7 αn) (hall : famAllG 7 false αn = true)
    (hon : TPoleCur.onCurveG rn αn ((5 : ℕ) : ZMod 7) = true)
    (hrn : ‖(rn : C7) - (2 - (αn : C7)) / 24‖ < 1)
    {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r : C7} (qd : Lemma223.IsRat d) (qB : Lemma223.IsRat B)
    (qC : Lemma223.IsRat C) (qr : Lemma223.IsRat r)
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    (ca : ‖a - 1‖ < ‖((7 : ℕ) : C7)‖) (cb : ‖b‖ < ‖((7 : ℕ) : C7)‖) (cd : ‖d‖ < 1)
    (cB : ‖B‖ < 1) (cC : ‖C - 1 / 2‖ < 1) (cr : ‖r - (rn : C7)‖ < 1) (x y X Y : ι → C7)
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1)
    (hprodX : ‖∏ i, X i - 1‖ < 1 ∨ ‖∏ i, X i + 1‖ < 1)
    (hprodY : ‖∏ i, (1 + Y i) - 1‖ < 1 ∨ ‖∏ i, (1 + Y i) + 1‖ < 1) :
    Fintype.card ι ≤ 1 := by
  classical
  have hchk := famChkU_of_allG hall
  obtain ⟨hph, v1, v2, v3, vD, hdirs⟩ := fibChkG_facts (fibChkG_of_allG hall)
  -- `α` is a unit
  have hα1 : ‖(αn : C7)‖ = 1 := C7.norm_natCast_eq_one hαn
  have hα0 : (αn : C7) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hα1
    exact zero_ne_one hα1
  have ca1 : ‖a - 1‖ < 1 := lt_trans ca seven_lt
  have cb1 : ‖b‖ < 1 := lt_trans cb seven_lt
  have cC4 : ‖C - ((4 : ℕ) : C7)‖ < 1 := by
    have e : C - ((4 : ℕ) : C7) = (C - 1 / 2) + -(((4 : ℕ) : C7) - 1 / 2) := by ring
    rw [e]
    exact nlt_add cC (by rw [norm_neg]; exact four_half)
  -- the residue point lies on the curve, and `T` is a unit
  have h5ne : ((5 : ℕ) : ZMod 7) ≠ 0 := by decide
  have hG : ∀ i, ‖((αn : C7) * (X i + 1) - 1) * Y i - (X i + 1)‖ < 1 := fun i =>
    on_curveG h5ne hon ca1 cb1 cd cB cC4 cr (hpt i).uX (hpt i).uX1 (hpt i).uY (hpt i).uY1
      (hDu i) (hpt i).h1 (hpt i).hl
  have hTu : ∀ i, ‖(αn : C7) * (X i + 1) - 1‖ = 1 := fun i =>
    unit_TG (hpt i).uX1 (hpt i).uY (hG i)
  -- the normal coordinates, their bounds and residues
  have qh : Lemma223.IsRat (1 / 2 : C7) := ⟨1 / 2, by norm_num⟩
  have qr0 : Lemma223.IsRat ((2 - (αn : C7)) / 24) :=
    ⟨(2 - (αn : ℚ)) / 24, by first | norm_num | (push_cast; ring) | push_cast⟩
  have sr : ‖r - (2 - (αn : C7)) / 24‖ < 1 := lt_of_two cr hrn
  obtain ⟨b2, c2, hc2, k2⟩ := scaled_res qd cd
  obtain ⟨b3, c3, hc3, k3⟩ := scaled_res qB cB
  obtain ⟨b4, -⟩ := scaled_res (qr.sub qr0) sr
  obtain ⟨b5, c5, hc5, k5⟩ := scaled_res (qC.sub qh) cC
  have k1 : ‖b / ((7 : ℕ) : C7) - ((0 : ℕ) : C7)‖ < 1 := sub0_lt (div_small seven_ne cb)
  have k6 : ‖(a - 1) / ((7 : ℕ) : C7) - ((0 : ℕ) : C7)‖ < 1 :=
    sub0_lt (div_small seven_ne ca)
  obtain ⟨hchkd, hend⟩ := dirsG_spec hdirs hc2 hc3 hc5
  -- the census at each place
  have hpl : ∀ i, ∃ rad : FPoly.FP, finH false 7 (famGam αn) [0, c2, c3, c5, 0] = some rad ∧
      rad.length ≤ 2 + 1 ∧ fzero rad = false ∧
      ‖hornerC ((αn : C7) * (X i + 1) - 1) rad‖ < 1 := by
    intro i
    have P := hpt i
    have hT := hTu i
    have hT0 : (αn : C7) * (X i + 1) - 1 ≠ 0 := by
      intro h
      rw [h, norm_zero] at hT
      exact zero_ne_one hT
    have hTW : ((αn : C7) * (X i + 1) - 1) * ((αn : C7) * (X i + 1) - 1)⁻¹ = 1 :=
      mul_inv_cancel₀ hT0
    have hW : ‖((αn : C7) * (X i + 1) - 1)⁻¹‖ = 1 := by
      rw [norm_inv, hT, inv_one]
    have hTX : ((αn : C7) * (X i + 1) - 1) + 1 = (αn : C7) * (X i + 1) := by ring
    have hOmE := om_G (Y := Y i) hα0 hTW hTX hW
    have hOm : ‖Y i - (1 + ((αn : C7) * (X i + 1) - 1)⁻¹) / (αn : C7)‖ < 1 := by
      rw [hOmE]
      exact hG i
    have hU : ∀ v : ℕ → C7, v 0 = (αn : C7) * (X i + 1) - 1 →
        ‖eval v (Norm22.unit1 false)‖ = 1 := by
      intro v hv
      have hX1 : ‖X i + 1‖ = 1 := by
        rw [add_comm]
        exact P.uX1
      rw [Norm22.eval_unit1_false, hv, sub_add_cancel, norm_mul, hα1, one_mul]
      exact hX1
    obtain ⟨hP1, hPj⟩ := psi_eqsX P
    exact place_rootG (dual := false) (uv := 7) (by norm_num) seven_lt hchk hph v1 v2 v3 vD
      (fun s w1 w2 w3 w4 w5 w6 w7 =>
        rep_Gam hα0 (X i) (Y i) ((αn : C7) * (X i + 1) - 1)⁻¹ s w1 w2 w3 w4 w5 w6 w7
          ((7 : ℕ) : C7) a b d B C r)
      hTW hT hU hOm cb.le b2 b3 b4 b5 ca.le k1 k2 k3 k5 k6 hchkd (hDu i) hP1 hPj
  -- the count
  by_cases hι : Nonempty ι
  · obtain ⟨i0⟩ := hι
    obtain ⟨rad, hrad, hlen, hz, -⟩ := hpl i0
    have hroot : ∀ i,
        BPoly.ev1 Kap14.φκ (Kap14.res ((αn : C7) * (X i + 1) - 1)) rad = 0 := by
      intro i
      obtain ⟨rad', hrad', -, -, hsm'⟩ := hpl i
      have e : rad' = rad := Option.some.inj (hrad'.symm.trans hrad)
      rw [e] at hsm'
      exact root_of_small (hTu i).le hsm'
    have hres : Function.Injective fun i => Kap14.res ((αn : C7) * (X i + 1) - 1) := by
      intro i j hij
      have P := hpt i
      have Q := hpt j
      have hTT : ‖((αn : C7) * (X j + 1) - 1) - ((αn : C7) * (X i + 1) - 1)‖ < 1 :=
        Kap14.close_of_res (hTu j).le (hTu i).le hij.symm
      obtain ⟨nXX, nYY⟩ := pair_G hα1 (hTu j) (hTu i) P.uX1 (hG j) (hG i) hTT
      have dx : x j - x i = (X j - X i) * (1 - x i) * (1 - x j) := by
        linear_combination (-(1 - x i)) * Q.hXx + (1 - x j) * P.hXx
      have dy : y j - y i = (Y j - Y i) * (1 - y i) * (1 - y j) := by
        linear_combination (-(1 - y i)) * Q.hYy + (1 - y j) * P.hYy
      have ndx : ‖x j - x i‖ < 1 := by
        rw [dx, norm_mul, norm_mul, P.u1x, Q.u1x, mul_one, mul_one]
        exact nXX
      have ndy : ‖y j - y i‖ < 1 := by
        rw [dy, norm_mul, norm_mul, P.u1y, Q.u1y, mul_one, mul_one]
        exact nYY
      obtain ⟨ex, ey⟩ := Unit22.unit_unique hm ha hb hd P.ux P.u1x P.uy P.u1y P.hXx P.hYy
        P.E1 P.E2 Q.E1 Q.E2 (hDu i) ndx ndy
      exact (hinj j i ex ey).symm
    have hcard : Fintype.card ι ≤ rad.length - 1 := by
      rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hres]
      exact card_le_roots hz _ fun t ht => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
        exact hroot i
    -- the end of the derivation of the direction
    have hend0 : endG αn (finH false 7 (famGam αn) [0, c2, c3, c5, 0]) = true := hend
    rw [hrad] at hend0
    have hcases : rad.length ≤ 2 ∨ (rad.length = 3 ∧
        normBad3 ((αn : ℕ) : ZMod 7) (rad.getD 0 0) (rad.getD 1 0) (rad.getD 2 0) = false) := by
      have h3 : (decide (rad.length ≤ 2) || (decide (rad.length = 3) &&
          !normBad3 ((αn : ℕ) : ZMod 7) (rad.getD 0 0) (rad.getD 1 0) (rad.getD 2 0))) =
            true := hend0
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h3
      exact h3
    rcases hcases with hle | ⟨hlen3, hnb⟩
    · omega
    · -- two places would satisfy the two norm conditions
      by_contra hgt
      have h2 : Fintype.card ι = 2 := by omega
      obtain ⟨r0, r1, r2, hr⟩ := len3 hlen3
      rw [hr] at hroot hnb
      have hnb' : normBad3 ((αn : ℕ) : ZMod 7) r0 r1 r2 = false := by
        first
          | exact hnb
          | simpa using hnb
      have hu : (Finset.univ : Finset ι).card = 2 := by
        rw [Finset.card_univ]
        exact h2
      obtain ⟨i, j, hij, hU2⟩ := Finset.card_eq_two.mp hu
      rw [hU2, Finset.prod_pair hij] at hprodX hprodY
      have Pi := hpt i
      have Pj := hpt j
      have rXi := Kap14.RK_res Pi.uX.le
      have rXj := Kap14.RK_res Pj.uX.le
      have rYi := Kap14.RK_res Pi.uY.le
      have rYj := Kap14.RK_res Pj.uY.le
      have rTi := Kap14.RK_res (hTu i).le
      have rTj := Kap14.RK_res (hTu j).le
      have rA : Kap14.RK (Kap14.φκ ((αn : ℕ) : ZMod 7)) ((αn : ℕ) : C7) := Kap14.RK.φnat αn
      have hne : Kap14.res ((αn : C7) * (X i + 1) - 1) ≠
          Kap14.res ((αn : C7) * (X j + 1) - 1) := fun e => hij (hres e)
      have hti : Kap14.res ((αn : C7) * (X i + 1) - 1) =
          Kap14.φκ ((αn : ℕ) : ZMod 7) * (Kap14.res (X i) + 1) - 1 :=
        rkG_unique rTi ((rA.mul (rXi.add Kap14.RK.one)).sub Kap14.RK.one)
      have htj : Kap14.res ((αn : C7) * (X j + 1) - 1) =
          Kap14.φκ ((αn : ℕ) : ZMod 7) * (Kap14.res (X j) + 1) - 1 :=
        rkG_unique rTj ((rA.mul (rXj.add Kap14.RK.one)).sub Kap14.RK.one)
      have hyi : Kap14.res ((αn : C7) * (X i + 1) - 1) * Kap14.res (Y i) =
          Kap14.res (X i) + 1 :=
        sub_eq_zero.mp (((rTi.mul rYi).sub (rXi.add Kap14.RK.one)).eq_zero_iff.mpr (hG i))
      have hyj : Kap14.res ((αn : C7) * (X j + 1) - 1) * Kap14.res (Y j) =
          Kap14.res (X j) + 1 :=
        sub_eq_zero.mp (((rTj.mul rYj).sub (rXj.add Kap14.RK.one)).eq_zero_iff.mpr (hG j))
      have hx : Kap14.res (X i) * Kap14.res (X j) = 1 ∨
          Kap14.res (X i) * Kap14.res (X j) = -1 := by
        rcases hprodX with h | h
        · left
          exact sub_eq_zero.mp (((rXi.mul rXj).sub Kap14.RK.one).eq_zero_iff.mpr h)
        · right
          exact eq_neg_of_add_eq_zero_left
            (((rXi.mul rXj).add Kap14.RK.one).eq_zero_iff.mpr h)
      have hy : (1 + Kap14.res (Y i)) * (1 + Kap14.res (Y j)) = 1 ∨
          (1 + Kap14.res (Y i)) * (1 + Kap14.res (Y j)) = -1 := by
        rcases hprodY with h | h
        · left
          exact sub_eq_zero.mp ((((Kap14.RK.one.add rYi).mul (Kap14.RK.one.add rYj)).sub
            Kap14.RK.one).eq_zero_iff.mpr h)
        · right
          exact eq_neg_of_add_eq_zero_left ((((Kap14.RK.one.add rYi).mul
            (Kap14.RK.one.add rYj)).add Kap14.RK.one).eq_zero_iff.mpr h)
      have hbad := norm_bad_pair hne (hroot i) (hroot j) hti htj hyi hyj hx hy
      rw [hbad] at hnb'
      exact Bool.noConfusion hnb'
  · rw [not_nonempty_iff] at hι
    have h0 : Fintype.card ι = 0 := Fintype.card_eq_zero
    omega

end NahmDR.Sec16
