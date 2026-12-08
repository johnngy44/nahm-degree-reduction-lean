import NahmDR.Sec16HSem
import NahmDR.Sec16XPlace

/-!
# Lemma 16.1 at a place of a half-shift family

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 16.1 and
16.3. The point `wH` of the chart: `wX` with the scaled `u` at `x₉` and `u` at `x₃₆`. At a place
of a half-shift family all six normal coordinates are at most `‖uv‖` (`uv = 7`, or `49` at the
second normal order), so the scale is `uv` and the scaled `u` is `1`.

* `phaseAH`: phase A, `‖Ω‖ ≤ ‖uv‖`.
* `place_rootH`: the census of the rows `1, 2, 3` at the residues of `b, d, B, C, a` divided by
  `uv` (not a flat direction): the radical `rad` with `rad(T)` small.
* `place_noneH`: when the third row is a unit, there is no place.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.FPoly

namespace NahmDR.Sec16

/-- The point of the chart with the scaled `u` at `x₉` and `u` at `x₃₆`. -/
def wH (T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u : C7) : ℕ → C7 :=
  Function.update (Function.update (wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6) 9 z7) 36 u

section CoordH

variable (T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u : C7)

theorem wH36 : wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u 36 = u := by
  rw [wH, Function.update_self]

theorem wH9 : wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u 9 = z7 := by
  rw [wH, Function.update_of_ne (by decide : (9 : ℕ) ≠ 36), Function.update_self]

theorem wH0 : wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u 0 = T := by
  rw [wH, Function.update_of_ne (by decide : (0 : ℕ) ≠ 36),
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 9), wX0]

theorem wH1 : wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u 1 = W := by
  rw [wH, Function.update_of_ne (by decide : (1 : ℕ) ≠ 36),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 9), wX1]

theorem wH2 : wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u 2 = sc := by
  rw [wH, Function.update_of_ne (by decide : (2 : ℕ) ≠ 36),
    Function.update_of_ne (by decide : (2 : ℕ) ≠ 9), wX2]

theorem wH3 : wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u 3 = z1 := by
  rw [wH, Function.update_of_ne (by decide : (3 : ℕ) ≠ 36),
    Function.update_of_ne (by decide : (3 : ℕ) ≠ 9), wX3]

theorem wH4 : wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u 4 = z2 := by
  rw [wH, Function.update_of_ne (by decide : (4 : ℕ) ≠ 36),
    Function.update_of_ne (by decide : (4 : ℕ) ≠ 9), wX4]

theorem wH5 : wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u 5 = z3 := by
  rw [wH, Function.update_of_ne (by decide : (5 : ℕ) ≠ 36),
    Function.update_of_ne (by decide : (5 : ℕ) ≠ 9), wX5]

theorem wH6 : wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u 6 = z4 := by
  rw [wH, Function.update_of_ne (by decide : (6 : ℕ) ≠ 36),
    Function.update_of_ne (by decide : (6 : ℕ) ≠ 9), wX6]

theorem wH7 : wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u 7 = z5 := by
  rw [wH, Function.update_of_ne (by decide : (7 : ℕ) ≠ 36),
    Function.update_of_ne (by decide : (7 : ℕ) ≠ 9), wX7]

theorem wH8 : wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u 8 = z6 := by
  rw [wH, Function.update_of_ne (by decide : (8 : ℕ) ≠ 36),
    Function.update_of_ne (by decide : (8 : ℕ) ≠ 9), wX8]

theorem wH26 : wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u 26 = W := by
  rw [wH, Function.update_of_ne (by decide : (26 : ℕ) ≠ 36),
    Function.update_of_ne (by decide : (26 : ℕ) ≠ 9), wX26]

theorem wH29 : wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u 29 = th := by
  rw [wH, Function.update_of_ne (by decide : (29 : ℕ) ≠ 36),
    Function.update_of_ne (by decide : (29 : ℕ) ≠ 9), wX29]

theorem wH30 : wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u 30 = a := by
  rw [wH, Function.update_of_ne (by decide : (30 : ℕ) ≠ 36),
    Function.update_of_ne (by decide : (30 : ℕ) ≠ 9), wX30]

theorem wH31 : wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u 31 = f := by
  rw [wH, Function.update_of_ne (by decide : (31 : ℕ) ≠ 36),
    Function.update_of_ne (by decide : (31 : ℕ) ≠ 9), wX31]

theorem wH32 : wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u 32 = Om := by
  rw [wH, Function.update_of_ne (by decide : (32 : ℕ) ≠ 36),
    Function.update_of_ne (by decide : (32 : ℕ) ≠ 9), wX32]

theorem wH33 : wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u 33 = n1 := by
  rw [wH, Function.update_of_ne (by decide : (33 : ℕ) ≠ 36),
    Function.update_of_ne (by decide : (33 : ℕ) ≠ 9), wX33]

theorem wH34 : wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u 34 = n2 := by
  rw [wH, Function.update_of_ne (by decide : (34 : ℕ) ≠ 36),
    Function.update_of_ne (by decide : (34 : ℕ) ≠ 9), wX34]

theorem wH35 : wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u 35 = n3 := by
  rw [wH, Function.update_of_ne (by decide : (35 : ℕ) ≠ 36),
    Function.update_of_ne (by decide : (35 : ℕ) ≠ 9), wX35]

theorem evH (i : ℕ) : eval (wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u) (xC i) =
    wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u i := by
  rw [xC, eval_var]

end CoordH

theorem wH_le {T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u : C7}
    (hT : ‖T‖ ≤ 1) (hW : ‖W‖ ≤ 1) (hsc : ‖sc‖ ≤ 1) (hz1 : ‖z1‖ ≤ 1) (hz2 : ‖z2‖ ≤ 1)
    (hz3 : ‖z3‖ ≤ 1) (hz4 : ‖z4‖ ≤ 1) (hth : ‖th‖ ≤ 1) (ha : ‖a‖ ≤ 1) (hf : ‖f‖ ≤ 1)
    (hOm : ‖Om‖ ≤ 1) (hn1 : ‖n1‖ ≤ 1) (hn2 : ‖n2‖ ≤ 1) (hn3 : ‖n3‖ ≤ 1) (hz5 : ‖z5‖ ≤ 1)
    (hz6 : ‖z6‖ ≤ 1) (hz7 : ‖z7‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    ∀ i, ‖wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u i‖ ≤ 1 :=
  Norm22.upd_le hu (Norm22.upd_le hz7
    (wX_le hT hW hsc hz1 hz2 hz3 hz4 hth ha hf hOm hn1 hn2 hn3 hz5 hz6))

theorem wH_sub_lt {T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u : C7}
    {T' W' sc' z1' z2' z3' z4' th' a' f' Om' n1' n2' n3' z5' z6' z7' u' : C7}
    (hT : ‖T - T'‖ < 1) (hW : ‖W - W'‖ < 1) (hsc : ‖sc - sc'‖ < 1) (hz1 : ‖z1 - z1'‖ < 1)
    (hz2 : ‖z2 - z2'‖ < 1) (hz3 : ‖z3 - z3'‖ < 1) (hz4 : ‖z4 - z4'‖ < 1) (hth : ‖th - th'‖ < 1)
    (ha : ‖a - a'‖ < 1) (hf : ‖f - f'‖ < 1) (hOm : ‖Om - Om'‖ < 1) (hn1 : ‖n1 - n1'‖ < 1)
    (hn2 : ‖n2 - n2'‖ < 1) (hn3 : ‖n3 - n3'‖ < 1) (hz5 : ‖z5 - z5'‖ < 1)
    (hz6 : ‖z6 - z6'‖ < 1) (hz7 : ‖z7 - z7'‖ < 1) (hu : ‖u - u'‖ < 1) :
    ∀ i, ‖wH T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 z7 u i -
      wH T' W' sc' z1' z2' z3' z4' th' a' f' Om' n1' n2' n3' z5' z6' z7' u' i‖ < 1 :=
  Norm22.upd_sub_lt hu (Norm22.upd_sub_lt hz7
    (wX_sub_lt hT hW hsc hz1 hz2 hz3 hz4 hth ha hf hOm hn1 hn2 hn3 hz5 hz6))

/-- The small variables of the layout `ex7`. -/
theorem mem_L2X7 : ∀ i ∈ L2X ex7,
    i = 29 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 31 ∨ i = 30 ∨ i = 36 := by
  decide

theorem mem_ex7 : ∀ p ∈ ex7, p = (31, 7) ∨ p = (30, 8) ∨ p = (36, 9) := by decide

theorem mem_ss7 : ∀ x ∈ ss7,
    x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by decide

/-- The bounds of the small variables at the point of a scale `σ`. -/
theorem hL_H {T W σ th a' f' Om n1 n2 n3 z1 z2 z3 z4 z5 z6 z7 u : C7}
    (h29 : ‖th‖ ≤ ‖σ‖) (h32 : ‖Om‖ ≤ ‖σ‖) (h33 : ‖n1‖ ≤ ‖σ‖) (h34 : ‖n2‖ ≤ ‖σ‖)
    (h35 : ‖n3‖ ≤ ‖σ‖) (h31 : ‖f'‖ ≤ ‖σ‖) (h30 : ‖a'‖ ≤ ‖σ‖) (h36 : ‖u‖ ≤ ‖σ‖) :
    ∀ i ∈ L2X ex7,
      ‖wH T W σ z1 z2 z3 z4 th a' f' Om n1 n2 n3 z5 z6 z7 u i‖ ≤ ‖σ‖ := by
  intro i hi
  rcases mem_L2X7 i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [wH29]; exact h29
  · rw [wH32]; exact h32
  · rw [wH33]; exact h33
  · rw [wH34]; exact h34
  · rw [wH35]; exact h35
  · rw [wH31]; exact h31
  · rw [wH30]; exact h30
  · rw [wH36]; exact h36

/-- The scaled pairs at the point of a scale `σ`. -/
theorem hex_H {T W σ th a' f' Om n1 n2 n3 z1 z2 z3 z4 z7 u : C7} (hσ : σ ≠ 0)
    (h7 : σ * z7 = u) :
    ∀ p ∈ ex7, σ * wH T W σ z1 z2 z3 z4 th a' f' Om n1 n2 n3 (f' / σ) (a' / σ) z7 u p.2 =
      wH T W σ z1 z2 z3 z4 th a' f' Om n1 n2 n3 (f' / σ) (a' / σ) z7 u p.1 := by
  intro p hp
  rcases mem_ex7 p hp with rfl | rfl | rfl
  · show σ * wH T W σ z1 z2 z3 z4 th a' f' Om n1 n2 n3 (f' / σ) (a' / σ) z7 u 7 =
      wH T W σ z1 z2 z3 z4 th a' f' Om n1 n2 n3 (f' / σ) (a' / σ) z7 u 31
    rw [wH7, wH31]
    exact Norm22.sc_div hσ
  · show σ * wH T W σ z1 z2 z3 z4 th a' f' Om n1 n2 n3 (f' / σ) (a' / σ) z7 u 8 =
      wH T W σ z1 z2 z3 z4 th a' f' Om n1 n2 n3 (f' / σ) (a' / σ) z7 u 30
    rw [wH8, wH30]
    exact Norm22.sc_div hσ
  · show σ * wH T W σ z1 z2 z3 z4 th a' f' Om n1 n2 n3 (f' / σ) (a' / σ) z7 u 9 =
      wH T W σ z1 z2 z3 z4 th a' f' Om n1 n2 n3 (f' / σ) (a' / σ) z7 u 36
    rw [wH9, wH36]
    exact h7

/-! ## Phase A -/

/-- **Phase A at a place of a half-shift family**: the transverse coordinate `Ω` is at most
`‖uv‖` when the six normal coordinates are. -/
theorem phaseAH {dual : Bool} {uv : ℕ} (huv : uv ≠ 0) {F : Fam16}
    (hchk : famChkU uv F = true)
    (hph : phaseChkX dual ss7 (fibGW (famGU uv F) 0 0)
      (Norm22.clearW (Norm22.specAF 0 0 (famDc F))) = true)
    {T W th a' f' Om n1 n2 n3 a b d B C r X Y : C7}
    (hrep : ∀ s v1 v2 v3 v4 v5 v6 v7 : C7,
      ChartRep16 F (wH T W s v1 v2 v3 v4 th a' f' Om n1 n2 n3 v5 v6 v7 (uv : C7))
        a b d B C r X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1)
    (hU : ∀ v : ℕ → C7, v 0 = T → ‖eval v (Norm22.unit1 dual)‖ = 1) (hOm : ‖Om‖ < 1)
    (b1 : ‖n1‖ ≤ ‖(uv : C7)‖) (b2 : ‖n2‖ ≤ ‖(uv : C7)‖) (b3 : ‖n3‖ ≤ ‖(uv : C7)‖)
    (b4 : ‖th‖ ≤ ‖(uv : C7)‖) (b5 : ‖f'‖ ≤ ‖(uv : C7)‖) (b6 : ‖a'‖ ≤ ‖(uv : C7)‖)
    (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0) :
    ‖Om‖ ≤ ‖(uv : C7)‖ := by
  have hW : ‖W‖ = 1 := by
    have h := congrArg norm hTW
    rw [norm_mul, hT, one_mul, norm_one] at h
    exact h
  have n0 : ‖((0 : ℕ) : C7)‖ ≤ 1 := TPoint.norm_nat_le_one 0
  have nu : ‖(uv : C7)‖ ≤ 1 := TPoint.norm_nat_le_one uv
  by_contra hlt
  push_neg at hlt
  have hO0 : Om ≠ 0 := by
    intro e
    rw [e, norm_zero] at hlt
    exact absurd hlt (not_lt.mpr (norm_nonneg _))
  have dsm : ∀ n : C7, ‖n‖ ≤ ‖(uv : C7)‖ → ‖n / Om‖ < 1 := fun n hn =>
    div_small hO0 (lt_of_le_of_lt hn hlt)
  have sm : ∀ n : C7, ‖n‖ ≤ ‖(uv : C7)‖ → ‖n‖ < 1 := fun n hn =>
    lt_of_le_of_lt hn (hlt.trans hOm)
  have hzero : ∀ x ∈ ss7,
      wH T W Om ((0 : ℕ) : C7) ((0 : ℕ) : C7) ((0 : ℕ) : C7) ((0 : ℕ) : C7) th ((0 : ℕ) : C7)
        ((0 : ℕ) : C7) Om n1 n2 n3 ((0 : ℕ) : C7) ((0 : ℕ) : C7) ((0 : ℕ) : C7) (uv : C7) x =
        ((0 : ℕ) : C7) := by
    intro x hx
    rcases mem_ss7 x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wH3 ..
    · exact wH4 ..
    · exact wH5 ..
    · exact wH6 ..
    · exact wH7 ..
    · exact wH8 ..
    · exact wH9 ..
  exact phaseU (dual := dual) huv hchk hph
    (hrep Om (n1 / Om) (n2 / Om) (n3 / Om) (th / Om) (f' / Om) (a' / Om) ((uv : C7) / Om))
    (wH_le hT.le hW.le hOm.le (dsm n1 b1).le (dsm n2 b2).le (dsm n3 b3).le (dsm th b4).le
      (sm th b4).le (sm a' b6).le (sm f' b5).le hOm.le (sm n1 b1).le (sm n2 b2).le
      (sm n3 b3).le (dsm f' b5).le (dsm a' b6).le (dsm _ le_rfl).le nu)
    hO0 hOm
    (hL_H (b4.trans hlt.le) le_rfl (b1.trans hlt.le) (b2.trans hlt.le) (b3.trans hlt.le)
      (b5.trans hlt.le) (b6.trans hlt.le) hlt.le)
    (by rw [wH0, wH26]; exact hTW) (by rw [wH1, wH26]) (wH2 ..) (wH32 ..).symm
    (by rw [wH3, wH33]; exact Norm22.sc_div hO0) (by rw [wH4, wH34]; exact Norm22.sc_div hO0)
    (by rw [wH5, wH35]; exact Norm22.sc_div hO0) (by rw [wH6, wH29]; exact Norm22.sc_div hO0)
    (hex_H hO0 (Norm22.sc_div hO0)) (wH36 ..)
    (wH_le hT.le hW.le hOm.le n0 n0 n0 n0 (sm th b4).le n0 n0 hOm.le (sm n1 b1).le
      (sm n2 b2).le (sm n3 b3).le n0 n0 n0 nu)
    (wH_sub_lt (Norm22.nself T) (Norm22.nself W) (Norm22.nself Om) (sub0_lt (dsm n1 b1))
      (sub0_lt (dsm n2 b2)) (sub0_lt (dsm n3 b3)) (sub0_lt (dsm th b4)) (Norm22.nself th)
      (sub0_lt (sm a' b6)) (sub0_lt (sm f' b5)) (Norm22.nself Om) (Norm22.nself n1)
      (Norm22.nself n2) (Norm22.nself n3) (sub0_lt (dsm f' b5)) (sub0_lt (dsm a' b6))
      (sub0_lt (dsm _ le_rfl)) (Norm22.nself _))
    (by rw [wH1, wH26]) (wH30 ..) (wH31 ..) (by rw [wH0, wH26]; exact hTW)
    (by rw [wH0]; exact hT) (fun v hv => hU v (by rw [hv, wH0])) hD hP1 hPj hzero

/-! ## The census at the scale `uv` -/

/-- **Lemma 16.1 at a place of a half-shift family**: the six normal coordinates are at most
`‖uv‖`; the residues of `n₁, n₂, n₃, f', a'` divided by `uv` (`b, d, B, C, a` up to the base
point) are not a flat direction. The derivation of the rows `1, 2, 3` ends with a radical `rad`
with `rad(T)` small. -/
theorem place_rootH {dual : Bool} {uv : ℕ} (huv : uv ≠ 0) (hu1 : ‖(uv : C7)‖ < 1) {F : Fam16}
    {flat : List (List ℕ)} {k : ℕ} (hchk : famChkU uv F = true)
    (hfib : fibChkH dual flat (famGU uv F) (famDc F) k = true)
    {T W th a' f' Om n1 n2 n3 a b d B C r X Y : C7}
    (hrep : ∀ s v1 v2 v3 v4 v5 v6 v7 : C7,
      ChartRep16 F (wH T W s v1 v2 v3 v4 th a' f' Om n1 n2 n3 v5 v6 v7 (uv : C7))
        a b d B C r X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1)
    (hU : ∀ v : ℕ → C7, v 0 = T → ‖eval v (Norm22.unit1 dual)‖ = 1) (hOm : ‖Om‖ < 1)
    (b1 : ‖n1‖ ≤ ‖(uv : C7)‖) (b2 : ‖n2‖ ≤ ‖(uv : C7)‖) (b3 : ‖n3‖ ≤ ‖(uv : C7)‖)
    (b4 : ‖th‖ ≤ ‖(uv : C7)‖) (b5 : ‖f'‖ ≤ ‖(uv : C7)‖) (b6 : ‖a'‖ ≤ ‖(uv : C7)‖)
    {c1 c2 c3 c5 c6 : ℕ} (k1 : ‖n1 / (uv : C7) - (c1 : C7)‖ < 1)
    (k2 : ‖n2 / (uv : C7) - (c2 : C7)‖ < 1) (k3 : ‖n3 / (uv : C7) - (c3 : C7)‖ < 1)
    (k5 : ‖f' / (uv : C7) - (c5 : C7)‖ < 1) (k6 : ‖a' / (uv : C7) - (c6 : C7)‖ < 1)
    (hc7 : ∀ x ∈ [c1, c2, c3, c5, c6], x < 7) (hfl : [c1, c2, c3, c5, c6] ∉ flat)
    (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0) :
    ∃ rad : FPoly.FP, finH dual uv F [c1, c2, c3, c5, c6] = some rad ∧
      rad.length ≤ k + 1 ∧ fzero rad = false ∧ ‖hornerC T rad‖ < 1 := by
  have hW : ‖W‖ = 1 := by
    have h := congrArg norm hTW
    rw [norm_mul, hT, one_mul, norm_one] at h
    exact h
  obtain ⟨hph, -⟩ := fibChkH_facts hfib
  have hOs := phaseAH huv hchk hph hrep hTW hT hU hOm b1 b2 b3 b4 b5 b6 hD hP1 hPj
  set s : C7 := (uv : C7) with hsd
  have hs0 : s ≠ 0 := Nat.cast_ne_zero.mpr huv
  have n0 : ‖((0 : ℕ) : C7)‖ ≤ 1 := TPoint.norm_nat_le_one 0
  have n1' : ‖((1 : ℕ) : C7)‖ ≤ 1 := TPoint.norm_nat_le_one 1
  have nl : ∀ n : ℕ, ‖(n : C7)‖ ≤ 1 := TPoint.norm_nat_le_one
  have sm : ∀ n : C7, ‖n‖ ≤ ‖s‖ → ‖n‖ < 1 := fun n hn => lt_of_le_of_lt hn hu1
  have dI : ∀ n : C7, ‖n‖ ≤ ‖s‖ → ‖n / s‖ ≤ 1 := fun n hn => div_int hs0 hn
  have hom : ‖Om / s‖ ≤ 1 := dI Om hOs
  have i1 := int_of_cong k1
  have i2 := int_of_cong k2
  have i3 := int_of_cong k3
  have i5 := int_of_cong k5
  have i6 := int_of_cong k6
  have hres : ∀ q ∈ ssH.zip [c1, c2, c3, c5, c6],
      wH T W s (c1 : C7) (c2 : C7) (c3 : C7) (th / s) th ((0 : ℕ) : C7) ((0 : ℕ) : C7) Om n1
        n2 n3 (c5 : C7) (c6 : C7) ((1 : ℕ) : C7) s q.1 = (q.2 : C7) := by
    intro q hq
    have e : ssH.zip [c1, c2, c3, c5, c6] = [(3, c1), (4, c2), (5, c3), (7, c5), (8, c6)] := rfl
    rw [e] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact wH3 ..
    · exact wH4 ..
    · exact wH5 ..
    · exact wH7 ..
    · exact wH8 ..
  have hnd := normal_dirH (dual := dual) (om := Om / s) (cs := [c1, c2, c3, c5, c6]) huv hchk hfib
    (hrep s (n1 / s) (n2 / s) (n3 / s) (th / s) (f' / s) (a' / s) ((1 : ℕ) : C7))
    (wH_le hT.le hW.le hu1.le (dI n1 b1) (dI n2 b2) (dI n3 b3) (dI th b4) (sm th b4).le
      (sm a' b6).le (sm f' b5).le hOm.le (sm n1 b1).le (sm n2 b2).le (sm n3 b3).le (dI f' b5)
      (dI a' b6) n1' hu1.le)
    hs0 hu1 hom
    (hL_H b4 hOs b1 b2 b3 b5 b6 le_rfl)
    (by rw [wH0, wH26]; exact hTW) (by rw [wH1, wH26]) (wH2 ..)
    (by rw [wH32]; exact Norm22.sc_div hs0)
    (by rw [wH3, wH33]; exact Norm22.sc_div hs0) (by rw [wH4, wH34]; exact Norm22.sc_div hs0)
    (by rw [wH5, wH35]; exact Norm22.sc_div hs0) (by rw [wH6, wH29]; exact Norm22.sc_div hs0)
    (hex_H hs0 (by rw [Nat.cast_one, mul_one])) (wH36 ..)
    (wH_le hT.le hW.le hu1.le (nl c1) (nl c2) (nl c3) (dI th b4) (sm th b4).le n0 n0 hOm.le
      (sm n1 b1).le (sm n2 b2).le (sm n3 b3).le (nl c5) (nl c6) n1' hu1.le)
    (wH_sub_lt (Norm22.nself T) (Norm22.nself W) (Norm22.nself s) k1 k2 k3 (Norm22.nself _)
      (Norm22.nself th) (sub0_lt (sm a' b6)) (sub0_lt (sm f' b5)) (Norm22.nself Om)
      (Norm22.nself n1) (Norm22.nself n2) (Norm22.nself n3) k5 k6 (Norm22.nself _)
      (Norm22.nself s))
    (by rw [wH1, wH26]) (wH30 ..) (wH31 ..) (by rw [wH0, wH26]; exact hTW)
    (by rw [wH0]; exact hT) (fun v hv => hU v (by rw [hv, wH0])) hD hP1 hPj rfl hc7 hfl hres
    (wH9 ..)
  obtain ⟨rad, h1, h2, h3, h4⟩ := hnd
  rw [wH0] at h4
  exact ⟨rad, h1, h2, h3, h4⟩

/-! ## No place -/

/-- **No place** of a half-shift family whose third row is a unit (`unit3Chk`), when the six
normal coordinates are at most `‖uv‖`. -/
theorem place_noneH {dual : Bool} {uv : ℕ} (huv : uv ≠ 0) (hu1 : ‖(uv : C7)‖ < 1) {F : Fam16}
    (hchk : famChkU uv F = true) (h3 : unit3Chk dual (famGU uv F) (famDc F) = true)
    {T W th a' f' Om n1 n2 n3 a b d B C r X Y : C7}
    (hrep : ∀ s v1 v2 v3 v4 v5 v6 v7 : C7,
      ChartRep16 F (wH T W s v1 v2 v3 v4 th a' f' Om n1 n2 n3 v5 v6 v7 (uv : C7))
        a b d B C r X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1)
    (hU : ∀ v : ℕ → C7, v 0 = T → ‖eval v (Norm22.unit1 dual)‖ = 1) (hOm : ‖Om‖ < 1)
    (b1 : ‖n1‖ ≤ ‖(uv : C7)‖) (b2 : ‖n2‖ ≤ ‖(uv : C7)‖) (b3 : ‖n3‖ ≤ ‖(uv : C7)‖)
    (b4 : ‖th‖ ≤ ‖(uv : C7)‖) (b5 : ‖f'‖ ≤ ‖(uv : C7)‖) (b6 : ‖a'‖ ≤ ‖(uv : C7)‖)
    (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0) : False := by
  have hW : ‖W‖ = 1 := by
    have h := congrArg norm hTW
    rw [norm_mul, hT, one_mul, norm_one] at h
    exact h
  obtain ⟨hph, -, -⟩ := unit3Chk_facts h3
  have hOs := phaseAH huv hchk hph hrep hTW hT hU hOm b1 b2 b3 b4 b5 b6 hD hP1 hPj
  set s : C7 := (uv : C7) with hsd
  have hs0 : s ≠ 0 := Nat.cast_ne_zero.mpr huv
  have n0 : ‖((0 : ℕ) : C7)‖ ≤ 1 := TPoint.norm_nat_le_one 0
  have n1' : ‖((1 : ℕ) : C7)‖ ≤ 1 := TPoint.norm_nat_le_one 1
  have sm : ∀ n : C7, ‖n‖ ≤ ‖s‖ → ‖n‖ < 1 := fun n hn => lt_of_le_of_lt hn hu1
  have dI : ∀ n : C7, ‖n‖ ≤ ‖s‖ → ‖n / s‖ ≤ 1 := fun n hn => div_int hs0 hn
  have hom : ‖Om / s‖ ≤ 1 := dI Om hOs
  exact no_placeU (dual := dual) (om := Om / s) huv hchk h3
    (hrep s (n1 / s) (n2 / s) (n3 / s) (th / s) (f' / s) (a' / s) ((1 : ℕ) : C7))
    (wH_le hT.le hW.le hu1.le (dI n1 b1) (dI n2 b2) (dI n3 b3) (dI th b4) (sm th b4).le
      (sm a' b6).le (sm f' b5).le hOm.le (sm n1 b1).le (sm n2 b2).le (sm n3 b3).le (dI f' b5)
      (dI a' b6) n1' hu1.le)
    hs0 hu1 hom
    (hL_H b4 hOs b1 b2 b3 b5 b6 le_rfl)
    (by rw [wH0, wH26]; exact hTW) (by rw [wH1, wH26]) (wH2 ..)
    (by rw [wH32]; exact Norm22.sc_div hs0)
    (by rw [wH3, wH33]; exact Norm22.sc_div hs0) (by rw [wH4, wH34]; exact Norm22.sc_div hs0)
    (by rw [wH5, wH35]; exact Norm22.sc_div hs0) (by rw [wH6, wH29]; exact Norm22.sc_div hs0)
    (hex_H hs0 (by rw [Nat.cast_one, mul_one])) (wH36 ..)
    (wH_le hT.le hW.le hu1.le (dI n1 b1) (dI n2 b2) (dI n3 b3) (dI th b4) (sm th b4).le n0 n0
      hOm.le (sm n1 b1).le (sm n2 b2).le (sm n3 b3).le (dI f' b5) (dI a' b6) n1' hu1.le)
    (wH_sub_lt (Norm22.nself T) (Norm22.nself W) (Norm22.nself s) (Norm22.nself _)
      (Norm22.nself _) (Norm22.nself _) (Norm22.nself _) (Norm22.nself th)
      (sub0_lt (sm a' b6)) (sub0_lt (sm f' b5)) (Norm22.nself Om) (Norm22.nself n1)
      (Norm22.nself n2) (Norm22.nself n3) (Norm22.nself _) (Norm22.nself _) (Norm22.nself _)
      (Norm22.nself s))
    (by rw [wH1, wH26]) (wH30 ..) (wH31 ..) (by rw [wH0, wH26]; exact hTW)
    (by rw [wH0]; exact hT) (fun v hv => hU v (by rw [hv, wH0])) hD hP1 hPj (wH9 ..)

end NahmDR.Sec16
