import NahmDR.Sec16HPlace
import NahmDR.Sec16XRep
import NahmDR.DU14

/-!
# The half-shift families at a place

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 16.1 and
16.3.

* `rep_HS`: `famHS r₀` at the point `wH` (`T = 1 + αX`, `α = 24 r₀ - 2`, `Ω = Y - (W - 1)/α`).
* `rep_HS3`: `famHS3` at the point `wH` (`T = X`, `Ω = Y - (-X + 7 z X²)`).
* `rat_small_le`: a rational number of norm `< 1` has norm `≤ ‖7‖`.
* `onCurveH`, `on_curveA`: if `F₀ ≡ c X² Y² (ᾱ XY + X + Y)` modulo `7` at the residues, the
  residue point of every determinant-unit place lies on `ᾱ XY + X + Y = 0`.
* `pair_A`: two places on the curve with the same residue of `T = 1 + αX` have close `X`, `Y`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.FPoly

namespace NahmDR.Sec16

/-! ## The polynomials of the chart at the point `wH` -/

section CoordH

variable (T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u : C7)

theorem evH_yT : eval (wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u) Norm22.yT = T := by
  rw [Norm22.yT, evH, wH0]

theorem evH_yW : eval (wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u) Norm22.yW = W := by
  rw [Norm22.yW, evH, wH1]

theorem evH_yA : eval (wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u) Norm22.yA = a := by
  rw [Norm22.yA, evH, wH30]

theorem evH_yF : eval (wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u) Norm22.yF = f := by
  rw [Norm22.yF, evH, wH31]

theorem evH_yO : eval (wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u) Norm22.yO = Om := by
  rw [Norm22.yO, evH, wH32]

theorem evH_y1 : eval (wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u) Norm22.y1 = n1 := by
  rw [Norm22.y1, evH, wH33]

theorem evH_y2 : eval (wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u) Norm22.y2 = n2 := by
  rw [Norm22.y2, evH, wH34]

theorem evH_y3 : eval (wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u) Norm22.y3 = n3 := by
  rw [Norm22.y3, evH, wH35]

theorem evH_y4 : eval (wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u) Norm22.y4 = th := by
  rw [Norm22.y4, evH, wH29]

end CoordH

/-! ## The families -/

theorem famHS_X (r0 : ℚ) : (famHS r0).X = smul (1 / (24 * r0 - 2)) (sub Norm22.yT (cC 1)) := by
  unfold famHS
  with_reducible rfl

theorem famHS_Yc (r0 : ℚ) :
    (famHS r0).Yc = smul (1 / (24 * r0 - 2)) (sub Norm22.yW (cC 1)) := by
  unfold famHS
  with_reducible rfl

theorem famHS_a (r0 : ℚ) : (famHS r0).a = Norm22.yA := by
  unfold famHS
  with_reducible rfl

theorem famHS_b (r0 : ℚ) : (famHS r0).b = Norm22.y1 := by
  unfold famHS
  with_reducible rfl

theorem famHS_d (r0 : ℚ) : (famHS r0).d = Norm22.y2 := by
  unfold famHS
  with_reducible rfl

theorem famHS_B (r0 : ℚ) : (famHS r0).B = add (const nvC (1 / 2)) Norm22.y3 := by
  unfold famHS
  with_reducible rfl

theorem famHS_C (r0 : ℚ) : (famHS r0).C = add (const nvC (1 / 2)) Norm22.yF := by
  unfold famHS
  with_reducible rfl

theorem famHS_c1 (r0 : ℚ) : (famHS r0).c1 = cC 1 := by
  unfold famHS
  with_reducible rfl

theorem famHS_c1r (r0 : ℚ) : (famHS r0).c1r = add (const nvC r0) Norm22.y4 := by
  unfold famHS
  with_reducible rfl

theorem famHS3_X (ea eb ed eB eC er z : ℕ) : (famHS3 ea eb ed eB eC er z).X = Norm22.yT := by
  unfold famHS3
  with_reducible rfl

theorem famHS3_Yc (ea eb ed eB eC er z : ℕ) : (famHS3 ea eb ed eB eC er z).Yc =
    add (neg Norm22.yT) (smul (7 * (z : ℚ)) (pow nvC Norm22.yT 2)) := by
  unfold famHS3
  with_reducible rfl

theorem famHS3_a (ea eb ed eB eC er z : ℕ) :
    (famHS3 ea eb ed eB eC er z).a = add (cC (7 * ea)) Norm22.yA := by
  unfold famHS3
  with_reducible rfl

theorem famHS3_b (ea eb ed eB eC er z : ℕ) :
    (famHS3 ea eb ed eB eC er z).b = add (cC (7 * eb)) Norm22.y1 := by
  unfold famHS3
  with_reducible rfl

theorem famHS3_d (ea eb ed eB eC er z : ℕ) :
    (famHS3 ea eb ed eB eC er z).d = add (cC (7 * ed)) Norm22.y2 := by
  unfold famHS3
  with_reducible rfl

theorem famHS3_B (ea eb ed eB eC er z : ℕ) :
    (famHS3 ea eb ed eB eC er z).B = add (const nvC (1 / 2 + 7 * (eB : ℚ))) Norm22.y3 := by
  unfold famHS3
  with_reducible rfl

theorem famHS3_C (ea eb ed eB eC er z : ℕ) :
    (famHS3 ea eb ed eB eC er z).C = add (const nvC (1 / 2 + 7 * (eC : ℚ))) Norm22.yF := by
  unfold famHS3
  with_reducible rfl

theorem famHS3_c1 (ea eb ed eB eC er z : ℕ) : (famHS3 ea eb ed eB eC er z).c1 = cC 1 := by
  unfold famHS3
  with_reducible rfl

theorem famHS3_c1r (ea eb ed eB eC er z : ℕ) :
    (famHS3 ea eb ed eB eC er z).c1r = add (const nvC (1 / 12 + 7 * (er : ℚ))) Norm22.y4 := by
  unfold famHS3
  with_reducible rfl

/-! ## The places in the chart -/

/-- **A half-shift family at a place**: `T = 1 + αX` with `α = 24 r₀ - 2`, the six parameters
minus the base point as normal coordinates, `Ω = Y - (W - 1)/α`. -/
theorem rep_HS {r0 : ℚ} {r0c αc : C7} (hr0 : algebraMap ℚ C7 r0 = r0c)
    (hα : 24 * r0c - 2 = αc) (hα0 : αc ≠ 0)
    (X Y W sc z1 z2 z3 z4 z5 z6 z7 u a b d B C r : C7) :
    ChartRep16 (famHS r0) (wH (1 + αc * X) W sc z1 z2 z3 z4 (r - r0c) a (C - 1 / 2)
      (Y - (W - 1) / αc) b d (B - 1 / 2) z5 z6 z7 u) a b d B C r X Y := by
  have hA : algebraMap ℚ C7 (1 / (24 * r0 - 2)) = 1 / αc := by
    simp only [map_div₀, map_one, map_sub, map_mul, map_ofNat, hr0, hα]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [famHS_X, eval_smul, eval_sub, evH_yT, Norm22.eval_cC, Nat.cast_one, hA,
      add_sub_cancel_left, ← mul_assoc, one_div, inv_mul_cancel₀ hα0, one_mul]
  · rw [famY, famHS_Yc, eval_add, eval_smul, eval_sub, evH_yW, Norm22.eval_cC, evH_yO,
      Nat.cast_one, hA]
    ring
  · rw [famHS_a, evH_yA]
  · rw [famHS_b, evH_y1]
  · rw [famHS_d, evH_y2]
  · rw [famHS_B, eval_add, eval_const, evH_y3, amXhalf]
    ring
  · rw [famHS_C, eval_add, eval_const, evH_yF, amXhalf]
    ring
  · rw [famHS_c1r, famHS_c1, eval_add, eval_const, evH_y4, Norm22.eval_cC, Nat.cast_one, hr0]
    ring

/-- **The half-shift family on `X + Y = 0` at a place**: `T = X`, the parameters minus the base
point `(7 e_a, 7 e_b, 7 e_d, 1/2 + 7 e_B, 1/2 + 7 e_C, 1/12 + 7 e_r)` as normal coordinates,
`Ω = Y - (-X + 7 z X²)`. -/
theorem rep_HS3 (ea eb ed eB eC er z : ℕ) (X Y W sc z1 z2 z3 z4 z5 z6 z7 u a b d B C r : C7) :
    ChartRep16 (famHS3 ea eb ed eB eC er z)
      (wH X W sc z1 z2 z3 z4 (r - algebraMap ℚ C7 (1 / 12 + 7 * (er : ℚ))) (a - 7 * ea)
        (C - algebraMap ℚ C7 (1 / 2 + 7 * (eC : ℚ))) (Y - (-X + 7 * z * X ^ 2)) (b - 7 * eb)
        (d - 7 * ed) (B - algebraMap ℚ C7 (1 / 2 + 7 * (eB : ℚ))) z5 z6 z7 u)
      a b d B C r X Y := by
  have hz : algebraMap ℚ C7 (7 * (z : ℚ)) = 7 * (z : C7) := by
    rw [map_mul, map_natCast, map_ofNat]
  have hc : ∀ (w : ℕ → C7) (e : ℕ), eval w (cC (7 * e)) = 7 * (e : C7) := by
    intro w e
    rw [Norm22.eval_cC, Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [famHS3_X, evH_yT]
  · rw [famY, famHS3_Yc, eval_add, eval_add, eval_neg, eval_smul, eval_pow, evH_yT, evH_yO, hz]
    ring
  · rw [famHS3_a, eval_add, hc, evH_yA]
    ring
  · rw [famHS3_b, eval_add, hc, evH_y1]
    ring
  · rw [famHS3_d, eval_add, hc, evH_y2]
    ring
  · rw [famHS3_B, eval_add, eval_const, evH_y3]
    ring
  · rw [famHS3_C, eval_add, eval_const, evH_yF]
    ring
  · rw [famHS3_c1r, famHS3_c1, eval_add, eval_const, evH_y4, Norm22.eval_cC, Nat.cast_one]
    ring

/-! ## Rational numbers -/

/-- **A rational number of norm `< 1` has norm `≤ ‖7‖`.** -/
theorem rat_small_le {z : C7} (hz : Lemma223.IsRat z) (h : ‖z‖ < 1) :
    ‖z‖ ≤ ‖((7 : ℕ) : C7)‖ := by
  obtain ⟨q, rfl⟩ := hz
  have nR : ‖(q : C7)‖ = ‖(q : ℚ_[7])‖ := by rw [← map_ratCast ιQ, norm_ιQ]
  have h' : ‖(q : ℚ_[7])‖ ≤ 1 := by
    rw [← nR]
    exact h.le
  obtain ⟨b, hb⟩ : ∃ b : ℤ_[7], (b : ℚ_[7]) = q := ⟨⟨q, h'⟩, rfl⟩
  have nb : ‖b‖ = ‖(q : C7)‖ := by
    rw [nR, ← hb]
    rfl
  have hb1 : ‖b‖ < 1 := by
    rw [nb]
    exact h
  obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd b).mp hb1
  have h7C : ‖((7 : ℕ) : C7)‖ = 7⁻¹ := by rw [Nat.cast_ofNat, C7.norm_seven]
  rw [h7C, ← nb, hc, norm_mul, PadicInt.norm_p]
  have hc1 := PadicInt.norm_le_one c
  have h7 : (0 : ℝ) ≤ ((7 : ℕ) : ℝ)⁻¹ := by positivity
  calc ((7 : ℕ) : ℝ)⁻¹ * ‖c‖ ≤ ((7 : ℕ) : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hc1 h7
    _ = 7⁻¹ := by norm_num

theorem isRat_nat (n : ℕ) : Lemma223.IsRat ((n : ℕ) : C7) := ⟨n, by simp⟩

theorem seven_ne : ((7 : ℕ) : C7) ≠ 0 := Nat.cast_ne_zero.mpr (by norm_num)

theorem seven_lt : ‖((7 : ℕ) : C7)‖ < 1 := by
  rw [Nat.cast_ofNat, C7.norm_seven]
  norm_num

/-- The scaled value of a small rational number and its residue. -/
theorem scaled_res {z : C7} (hz : Lemma223.IsRat z) (h : ‖z‖ < 1) :
    ‖z‖ ≤ ‖((7 : ℕ) : C7)‖ ∧ ∃ c : ℕ, c < 7 ∧ ‖z / ((7 : ℕ) : C7) - (c : C7)‖ < 1 := by
  have hle := rat_small_le hz h
  exact ⟨hle, Lemma223.res_div hz (isRat_nat 7) seven_ne hle⟩

/-! ## The residue point lies on the curve -/

/-- The curve `ᾱ XY + X + Y` over `𝔽₇`. -/
def gA (α : ZMod 7) : BPoly.BP :=
  BPoly.badd (DU14.monXY α 1 1) (BPoly.badd (DU14.monXY 1 1 0) (DU14.monXY 1 0 1))

theorem ev2_gA (α : ZMod 7) (x y : Kap14.κ7) :
    BPoly.ev2 Kap14.φκ x y (gA α) = Kap14.φκ α * x * y + x + y := by
  rw [gA, BPoly.ev2_badd, BPoly.ev2_badd, DU14.ev2_monXY, DU14.ev2_monXY, DU14.ev2_monXY,
    map_one]
  ring

/-- `F₀ = c X² Y² G` modulo `7` at `(0, 0, 0, B₀, C₀, r₀)`. -/
def onCurveH (B0 C0 r0 : ℕ) (c : ZMod 7) (G : BPoly.BP) : Bool :=
  BPoly.bzero (BPoly.bsub (DU14.F1 (DU14.stage2 (B0 : ZMod 7) (C0 : ZMod 7)
    (DU14.stage1 ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) DU14.cR))
    (DU14.Dbp ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7)) (r0 : ZMod 7))
    (BPoly.bmul (DU14.monXY c 2 2) G))

/-- **The residue point of a determinant-unit place lies on `ᾱ XY + X + Y = 0`** when
`F₀ ≡ c X² Y² (ᾱ XY + X + Y)`; with a lift `αc` of `ᾱ`, `‖αc XY + X + Y‖ < 1`. -/
theorem on_curveA {B0 C0 r0 αn : ℕ} {c : ZMod 7} (hc : c ≠ 0)
    (hchk : onCurveH B0 C0 r0 c (gA (αn : ZMod 7)) = true) {αc : C7}
    (hα : ‖αc - (αn : C7)‖ < 1) {a b d B C r X Y : C7} (ca : ‖a‖ < 1)
    (cb : ‖b‖ < 1) (cd : ‖d‖ < 1) (cB : ‖B - B0‖ < 1) (cC : ‖C - C0‖ < 1)
    (cr : ‖r - r0‖ < 1) (nX : ‖X‖ = 1) (n1X : ‖1 + X‖ = 1) (nY : ‖Y‖ = 1) (n1Y : ‖1 + Y‖ = 1)
    (nD : ‖hessDet a b d X Y‖ = 1) (h1 : lam a b d B C X Y 1 = r)
    (hl : ∀ j ∈ [2, 3, 4, 5], lam a b d B C X Y j = 0) :
    ‖αc * X * Y + X + Y‖ < 1 := by
  have z0 : ∀ z : C7, ‖z‖ < 1 → ‖z - ((0 : ℕ) : C7)‖ < 1 := by
    intro z hz
    rw [Nat.cast_zero, sub_zero]
    exact hz
  have rX := Kap14.RK_res nX.le
  have rY := Kap14.RK_res nY.le
  have pf := DU14.point_facts (z0 a ca) (z0 b cb) (z0 d cd) cB cC cr nX n1X nY
    n1Y nD (Asm22.Psi_one h1) (Asm22.Psi_zero (hl 2 (by decide)))
    (Asm22.Psi_zero (hl 3 (by decide))) (Asm22.Psi_zero (hl 4 (by decide))) rX rY
  have hF : BPoly.ev2 Kap14.φκ (Kap14.res X) (Kap14.res Y) (DU14.F1 (DU14.stage2 (B0 : ZMod 7)
      (C0 : ZMod 7) (DU14.stage1 ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7)
        DU14.cR)) (DU14.Dbp ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7))
      (r0 : ZMod 7)) = 0 := pf.1
  have hz := BPoly.ev2_of_bzero Kap14.φκ (Kap14.res X) (Kap14.res Y) hchk
  rw [BPoly.ev2_bsub, hF, zero_sub, neg_eq_zero, BPoly.ev2_bmul, DU14.ev2_monXY,
    ev2_gA] at hz
  have hx0 : Kap14.res X ≠ 0 := rX.ne_zero nX
  have hy0 : Kap14.res Y ≠ 0 := rY.ne_zero nY
  have hc0 : Kap14.φκ c ≠ 0 := by
    intro h
    exact hc ((ZMod.castHom_injective Kap14.κ7) (h.trans (map_zero Kap14.φκ).symm))
  have hG0 : Kap14.φκ (αn : ZMod 7) * Kap14.res X * Kap14.res Y + Kap14.res X +
      Kap14.res Y = 0 := by
    rcases mul_eq_zero.mp hz with h | h
    · exfalso
      exact mul_ne_zero (mul_ne_zero hc0 (pow_ne_zero 2 hx0)) (pow_ne_zero 2 hy0) h
    · exact h
  have rA : Kap14.RK (Kap14.φκ (αn : ZMod 7)) αc := Kap14.RK.digit hα
  have hR := (((rA.mul rX).mul rY).add rX).add rY
  exact hR.eq_zero_iff.mp hG0

/-! ## Two places with the same residue of `T` -/

/-- On `α XY + X + Y = 0` (`α` a unit), two places with the same residue of `T = 1 + αX` have
close `X` and `Y`. -/
theorem pair_A {α X Y X' Y' : C7} (hα : ‖α‖ = 1) (hT : ‖1 + α * X‖ = 1)
    (hT' : ‖1 + α * X'‖ = 1) (hG : ‖α * X * Y + X + Y‖ < 1) (hG' : ‖α * X' * Y' + X' + Y'‖ < 1)
    (e : Kap14.res (1 + α * X) = Kap14.res (1 + α * X')) : ‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1 := by
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, norm_zero] at hα
    exact zero_ne_one hα
  have hTT : ‖(1 + α * X) - (1 + α * X')‖ < 1 := Kap14.close_of_res hT.le hT'.le e
  have hXX : ‖X - X'‖ < 1 := by
    have e' : (1 + α * X) - (1 + α * X') = α * (X - X') := by ring
    rw [e', norm_mul, hα, one_mul] at hTT
    exact hTT
  refine ⟨hXX, ?_⟩
  have hT0 : 1 + α * X ≠ 0 := by
    intro h
    rw [h, norm_zero] at hT
    exact zero_ne_one hT
  have hT0' : 1 + α * X' ≠ 0 := by
    intro h
    rw [h, norm_zero] at hT'
    exact zero_ne_one hT'
  have om : ∀ {X Y : C7}, 1 + α * X ≠ 0 → ‖1 + α * X‖ = 1 →
      ‖Y - ((1 + α * X)⁻¹ - 1) / α‖ = ‖α * X * Y + X + Y‖ := by
    intro X Y h0 h1
    have e : (1 + α * X)⁻¹ * (α * X * Y + X + Y) = Y - ((1 + α * X)⁻¹ - 1) / α := by
      field_simp
      ring
    rw [← e, norm_mul, norm_inv, h1, inv_one, one_mul]
  have hO := om (Y := Y) hT0 hT
  have hO' := om (Y := Y') hT0' hT'
  rw [← hO] at hG
  rw [← hO'] at hG'
  have hinv : ‖(1 + α * X)⁻¹ - (1 + α * X')⁻¹‖ < 1 := Lemma223.inv_cg hT hT' hTT
  have hW : ‖((1 + α * X)⁻¹ - 1) / α - ((1 + α * X')⁻¹ - 1) / α‖ < 1 := by
    have e' : ((1 + α * X)⁻¹ - 1) / α - ((1 + α * X')⁻¹ - 1) / α =
        ((1 + α * X)⁻¹ - (1 + α * X')⁻¹) / α := by ring
    rw [e', norm_div, hα, div_one]
    exact hinv
  have e2 : Y - Y' = (Y - ((1 + α * X)⁻¹ - 1) / α) + -(Y' - ((1 + α * X')⁻¹ - 1) / α) +
      (((1 + α * X)⁻¹ - 1) / α - ((1 + α * X')⁻¹ - 1) / α) := by ring
  rw [e2]
  exact nlt_add (nlt_add hG (by rw [norm_neg]; exact hG')) hW

end NahmDR.Sec16
