import NahmDR.Sec16XSem

/-!
# Lemma 16.1 at a place, five or six normal coordinates: the chart points

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 16.2.
The point `wX` of the chart: `Norm22.wN` with the scaled coordinates `z₅` at `x₇` and `z₆` at
`x₈`. The extra normal coordinates are at `x₃₁` (`n₅ = sc z₅`) and, for the zero centre, at `x₃₀`
(`n₆ = sc z₆`).

* `phaseA5`, `place_exact5`, `place_root5`: phase A, the locus itself, and Lemma 16.1 at a place
  of a family with one kept parameter (`ex5`).
* `place_root6`: the same without kept parameter (`ex6`, the zero centre).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.FPoly

namespace NahmDR.Sec16

/-- The point of the chart with the scaled coordinates `z₅`, `z₆` at `x₇`, `x₈`. -/
def wX (T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 : C7) : ℕ → C7 :=
  Function.update (Function.update (Norm22.wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3) 7 z5) 8 z6

section Coord

variable (T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 : C7)

theorem wX_eq {i : ℕ} (h7 : i ≠ 7) (h8 : i ≠ 8) :
    wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 i =
      Norm22.wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 i := by
  rw [wX, Function.update_of_ne h8, Function.update_of_ne h7]

theorem wX7 : wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 7 = z5 := by
  rw [wX, Function.update_of_ne (by decide : (7 : ℕ) ≠ 8), Function.update_self]

theorem wX8 : wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 8 = z6 := by
  rw [wX, Function.update_self]

theorem wX0 : wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 0 = T := by
  rw [wX, Function.update_of_ne (by decide : (0 : ℕ) ≠ 8),
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 7), Norm22.wN0]

theorem wX1 : wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 1 = W := by
  rw [wX, Function.update_of_ne (by decide : (1 : ℕ) ≠ 8),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 7), Norm22.wN1]

theorem wX2 : wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 2 = sc := by
  rw [wX, Function.update_of_ne (by decide : (2 : ℕ) ≠ 8),
    Function.update_of_ne (by decide : (2 : ℕ) ≠ 7), Norm22.wN2]

theorem wX3 : wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 3 = z1 := by
  rw [wX, Function.update_of_ne (by decide : (3 : ℕ) ≠ 8),
    Function.update_of_ne (by decide : (3 : ℕ) ≠ 7), Norm22.wN3]

theorem wX4 : wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 4 = z2 := by
  rw [wX, Function.update_of_ne (by decide : (4 : ℕ) ≠ 8),
    Function.update_of_ne (by decide : (4 : ℕ) ≠ 7), Norm22.wN4]

theorem wX5 : wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 5 = z3 := by
  rw [wX, Function.update_of_ne (by decide : (5 : ℕ) ≠ 8),
    Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), Norm22.wN5]

theorem wX6 : wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 6 = z4 := by
  rw [wX, Function.update_of_ne (by decide : (6 : ℕ) ≠ 8),
    Function.update_of_ne (by decide : (6 : ℕ) ≠ 7), Norm22.wN6]

theorem wX26 : wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 26 = W := by
  rw [wX, Function.update_of_ne (by decide : (26 : ℕ) ≠ 8),
    Function.update_of_ne (by decide : (26 : ℕ) ≠ 7), Norm22.wN26]

theorem wX29 : wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 29 = th := by
  rw [wX, Function.update_of_ne (by decide : (29 : ℕ) ≠ 8),
    Function.update_of_ne (by decide : (29 : ℕ) ≠ 7), Norm22.wN29]

theorem wX30 : wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 30 = a := by
  rw [wX, Function.update_of_ne (by decide : (30 : ℕ) ≠ 8),
    Function.update_of_ne (by decide : (30 : ℕ) ≠ 7), Norm22.wN30]

theorem wX31 : wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 31 = f := by
  rw [wX, Function.update_of_ne (by decide : (31 : ℕ) ≠ 8),
    Function.update_of_ne (by decide : (31 : ℕ) ≠ 7), Norm22.wN31]

theorem wX32 : wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 32 = Om := by
  rw [wX, Function.update_of_ne (by decide : (32 : ℕ) ≠ 8),
    Function.update_of_ne (by decide : (32 : ℕ) ≠ 7), Norm22.wN32]

theorem wX33 : wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 33 = n1 := by
  rw [wX, Function.update_of_ne (by decide : (33 : ℕ) ≠ 8),
    Function.update_of_ne (by decide : (33 : ℕ) ≠ 7), Norm22.wN33]

theorem wX34 : wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 34 = n2 := by
  rw [wX, Function.update_of_ne (by decide : (34 : ℕ) ≠ 8),
    Function.update_of_ne (by decide : (34 : ℕ) ≠ 7), Norm22.wN34]

theorem wX35 : wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 35 = n3 := by
  rw [wX, Function.update_of_ne (by decide : (35 : ℕ) ≠ 8),
    Function.update_of_ne (by decide : (35 : ℕ) ≠ 7), Norm22.wN35]

theorem evX (i : ℕ) : eval (wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6) (xC i) =
    wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 i := by
  rw [xC, eval_var]

end Coord

theorem wX_le {T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 : C7}
    (hT : ‖T‖ ≤ 1) (hW : ‖W‖ ≤ 1) (hsc : ‖sc‖ ≤ 1) (hz1 : ‖z1‖ ≤ 1) (hz2 : ‖z2‖ ≤ 1)
    (hz3 : ‖z3‖ ≤ 1) (hz4 : ‖z4‖ ≤ 1) (hth : ‖th‖ ≤ 1) (ha : ‖a‖ ≤ 1) (hf : ‖f‖ ≤ 1)
    (hOm : ‖Om‖ ≤ 1) (hn1 : ‖n1‖ ≤ 1) (hn2 : ‖n2‖ ≤ 1) (hn3 : ‖n3‖ ≤ 1) (hz5 : ‖z5‖ ≤ 1)
    (hz6 : ‖z6‖ ≤ 1) : ∀ i, ‖wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 i‖ ≤ 1 :=
  Norm22.upd_le hz6 (Norm22.upd_le hz5
    (Norm22.wN_le hT hW hsc hz1 hz2 hz3 hz4 hth ha hf hOm hn1 hn2 hn3))

theorem wX_sub_lt {T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 : C7}
    {T' W' sc' z1' z2' z3' z4' th' a' f' Om' n1' n2' n3' z5' z6' : C7}
    (hT : ‖T - T'‖ < 1) (hW : ‖W - W'‖ < 1) (hsc : ‖sc - sc'‖ < 1) (hz1 : ‖z1 - z1'‖ < 1)
    (hz2 : ‖z2 - z2'‖ < 1) (hz3 : ‖z3 - z3'‖ < 1) (hz4 : ‖z4 - z4'‖ < 1) (hth : ‖th - th'‖ < 1)
    (ha : ‖a - a'‖ < 1) (hf : ‖f - f'‖ < 1) (hOm : ‖Om - Om'‖ < 1) (hn1 : ‖n1 - n1'‖ < 1)
    (hn2 : ‖n2 - n2'‖ < 1) (hn3 : ‖n3 - n3'‖ < 1) (hz5 : ‖z5 - z5'‖ < 1)
    (hz6 : ‖z6 - z6'‖ < 1) :
    ∀ i, ‖wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 i -
      wX T' W' sc' z1' z2' z3' z4' th' a' f' Om' n1' n2' n3' z5' z6' i‖ < 1 :=
  Norm22.upd_sub_lt hz6 (Norm22.upd_sub_lt hz5
    (Norm22.wN_sub_lt hT hW hsc hz1 hz2 hz3 hz4 hth ha hf hOm hn1 hn2 hn3))

/-! ## Small numbers -/

theorem le_one_of_lt {x : C7} (h : ‖x‖ < 1) : ‖x‖ ≤ 1 := h.le

theorem sub0_lt {x : C7} (h : ‖x‖ < 1) : ‖x - ((0 : ℕ) : C7)‖ < 1 := by
  rw [Nat.cast_zero, sub_zero]
  exact h

theorem div_small {n s : C7} (hs : s ≠ 0) (h : ‖n‖ < ‖s‖) : ‖n / s‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hs)]
  exact h

theorem div_int {n s : C7} (hs : s ≠ 0) (h : ‖n‖ ≤ ‖s‖) : ‖n / s‖ ≤ 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.mpr hs)]
  exact h

/-! ## Six normal coordinates: the zero centre -/

/-- **Lemma 16.1 at a place, six normal coordinates.** The chart represents the place for every
scale; the normal coordinates `n₁, n₂, n₃, θ, f, a` (`x₃₃, x₃₄, x₃₅, x₂₉, x₃₁, x₃₀`) are at most
the rational scale `s`, with a normalized direction of residues `c₁, …, c₆`; the transverse
coordinate `Ω` is small. Then `‖Ω‖ ≤ ‖s‖` (phase A) and the derivation of the direction ends
with a radical `rad` with `rad(T)` small. -/
theorem place_root6 {dual : Bool} {F : Fam16} {k : ℕ} (hchk : famChkX ex6 F = true)
    (hfib : fibChkX dual ([3, 4, 5, 6] ++ ex6.map Prod.snd) (famGX ex6 F) (famDc F) 0 0 k =
      true)
    {T W th a' f' Om n1 n2 n3 a b d B C r X Y : C7}
    (hrep : ∀ s v1 v2 v3 v4 v5 v6 : C7,
      ChartRep16 F (wX T W s v1 v2 v3 v4 th a' f' Om n1 n2 n3 v5 v6) a b d B C r X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1)
    (hU : ∀ v : ℕ → C7, v 0 = T → ‖eval v (Norm22.unit1 dual)‖ = 1) (hOm : ‖Om‖ < 1)
    {s : C7} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (b1 : ‖n1‖ ≤ ‖s‖) (b2 : ‖n2‖ ≤ ‖s‖)
    (b3 : ‖n3‖ ≤ ‖s‖) (b4 : ‖th‖ ≤ ‖s‖) (b5 : ‖f'‖ ≤ ‖s‖) (b6 : ‖a'‖ ≤ ‖s‖)
    {c1 c2 c3 c4 c5 c6 : ℕ} (k1 : ‖n1 / s - (c1 : C7)‖ < 1) (k2 : ‖n2 / s - (c2 : C7)‖ < 1)
    (k3 : ‖n3 / s - (c3 : C7)‖ < 1) (k4 : ‖th / s - (c4 : C7)‖ < 1)
    (k5 : ‖f' / s - (c5 : C7)‖ < 1) (k6 : ‖a' / s - (c6 : C7)‖ < 1)
    (hdir : IsDirL [c1, c2, c3, c4, c5, c6]) (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0) :
    ∃ rad : FPoly.FP, finX dual ex6 F 0 0 [c1, c2, c3, c4, c5, c6] = some rad ∧
      rad.length ≤ k + 1 ∧ fzero rad = false ∧ ‖hornerC T rad‖ < 1 := by
  have hW : ‖W‖ = 1 := by
    have h := congrArg norm hTW
    rw [norm_mul, hT, one_mul, norm_one] at h
    exact h
  have hss1 : ∀ x ∈ [3, 4, 5, 6] ++ ex6.map Prod.snd, x ≠ 1 := by decide
  have mL2 : ∀ i ∈ L2X ex6, i = 29 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 31 ∨ i = 30 := by
    decide
  have mex : ∀ p ∈ ex6, p = (31, 7) ∨ p = (30, 8) := by decide
  have mss : ∀ x ∈ [3, 4, 5, 6] ++ ex6.map Prod.snd,
      x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by decide
  have sl : ‖s‖ ≤ 1 := hs.le
  have s1 : ‖n1‖ < 1 := lt_of_le_of_lt b1 hs
  have s2 : ‖n2‖ < 1 := lt_of_le_of_lt b2 hs
  have s3 : ‖n3‖ < 1 := lt_of_le_of_lt b3 hs
  have s4 : ‖th‖ < 1 := lt_of_le_of_lt b4 hs
  have s5 : ‖f'‖ < 1 := lt_of_le_of_lt b5 hs
  have s6 : ‖a'‖ < 1 := lt_of_le_of_lt b6 hs
  have n0 : ‖((0 : ℕ) : C7)‖ ≤ 1 := TPoint.norm_nat_le_one 0
  have nl : ∀ n : ℕ, ‖(n : C7)‖ ≤ 1 := TPoint.norm_nat_le_one
  -- the point at a scale `σ`, and its residue point
  have pt : ∀ σ : C7, σ ≠ 0 → ((∀ i ∈ L2X ex6,
      ‖wX T W σ (n1 / σ) (n2 / σ) (n3 / σ) (th / σ) th a' f' Om n1 n2 n3 (f' / σ) (a' / σ) i‖ ≤
        ‖σ‖) ↔ (‖th‖ ≤ ‖σ‖ ∧ ‖Om‖ ≤ ‖σ‖ ∧ ‖n1‖ ≤ ‖σ‖ ∧ ‖n2‖ ≤ ‖σ‖ ∧ ‖n3‖ ≤ ‖σ‖ ∧
          ‖f'‖ ≤ ‖σ‖ ∧ ‖a'‖ ≤ ‖σ‖)) := by
    intro σ hσ
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have := h 29 (by decide); rwa [wX29] at this
      · have := h 32 (by decide); rwa [wX32] at this
      · have := h 33 (by decide); rwa [wX33] at this
      · have := h 34 (by decide); rwa [wX34] at this
      · have := h 35 (by decide); rwa [wX35] at this
      · have := h 31 (by decide); rwa [wX31] at this
      · have := h 30 (by decide); rwa [wX30] at this
    · rintro ⟨h29, h32, h33, h34, h35, h31, h30⟩ i hi
      rcases mL2 i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wX29]; exact h29
      · rw [wX32]; exact h32
      · rw [wX33]; exact h33
      · rw [wX34]; exact h34
      · rw [wX35]; exact h35
      · rw [wX31]; exact h31
      · rw [wX30]; exact h30
  have hexf : ∀ σ : C7, σ ≠ 0 → ∀ p ∈ ex6,
      σ * wX T W σ (n1 / σ) (n2 / σ) (n3 / σ) (th / σ) th a' f' Om n1 n2 n3 (f' / σ) (a' / σ)
        p.2 = wX T W σ (n1 / σ) (n2 / σ) (n3 / σ) (th / σ) th a' f' Om n1 n2 n3 (f' / σ)
        (a' / σ) p.1 := by
    intro σ hσ p hp
    rcases mex p hp with rfl | rfl
    · show σ * wX T W σ (n1 / σ) (n2 / σ) (n3 / σ) (th / σ) th a' f' Om n1 n2 n3 (f' / σ)
        (a' / σ) 7 = wX T W σ (n1 / σ) (n2 / σ) (n3 / σ) (th / σ) th a' f' Om n1 n2 n3 (f' / σ)
        (a' / σ) 31
      rw [wX7, wX31]
      exact Norm22.sc_div hσ
    · show σ * wX T W σ (n1 / σ) (n2 / σ) (n3 / σ) (th / σ) th a' f' Om n1 n2 n3 (f' / σ)
        (a' / σ) 8 = wX T W σ (n1 / σ) (n2 / σ) (n3 / σ) (th / σ) th a' f' Om n1 n2 n3 (f' / σ)
        (a' / σ) 30
      rw [wX8, wX30]
      exact Norm22.sc_div hσ
  -- phase A
  have hOs : ‖Om‖ ≤ ‖s‖ := by
    by_contra hlt
    push_neg at hlt
    have hO0 : Om ≠ 0 := by
      intro e
      rw [e, norm_zero] at hlt
      exact absurd hlt (not_lt.mpr (norm_nonneg s))
    have dsm : ∀ n : C7, ‖n‖ ≤ ‖s‖ → ‖n / Om‖ < 1 := fun n hn =>
      div_small hO0 (lt_of_le_of_lt hn hlt)
    have hL : ∀ i ∈ L2X ex6, ‖wX T W Om (n1 / Om) (n2 / Om) (n3 / Om) (th / Om) th a' f' Om n1
        n2 n3 (f' / Om) (a' / Om) i‖ ≤ ‖Om‖ :=
      (pt Om hO0).mpr ⟨b4.trans hlt.le, le_refl _, b1.trans hlt.le, b2.trans hlt.le,
        b3.trans hlt.le, b5.trans hlt.le, b6.trans hlt.le⟩
    have hzero : ∀ x ∈ [3, 4, 5, 6] ++ ex6.map Prod.snd,
        wX T W Om ((0 : ℕ) : C7) ((0 : ℕ) : C7) ((0 : ℕ) : C7) ((0 : ℕ) : C7) th ((0 : ℕ) : C7)
          ((0 : ℕ) : C7) Om n1 n2 n3 ((0 : ℕ) : C7) ((0 : ℕ) : C7) x = ((0 : ℕ) : C7) := by
      intro x hx
      rcases mss x hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact wX3 ..
      · exact wX4 ..
      · exact wX5 ..
      · exact wX6 ..
      · exact wX7 ..
      · exact wX8 ..
    exact phaseX (a0 := 0) (f0 := 0) hchk hfib
      (hrep Om (n1 / Om) (n2 / Om) (n3 / Om) (th / Om) (f' / Om) (a' / Om))
      (wX_le hT.le hW.le hOm.le (dsm n1 b1).le (dsm n2 b2).le (dsm n3 b3).le (dsm th b4).le
        s4.le s6.le s5.le hOm.le s1.le s2.le s3.le (dsm f' b5).le (dsm a' b6).le)
      hO0 hOm hL (by rw [wX0, wX26]; exact hTW) (by rw [wX1, wX26]) (wX2 ..) (wX32 ..).symm
      (by rw [wX3, wX33]; exact Norm22.sc_div hO0) (by rw [wX4, wX34]; exact Norm22.sc_div hO0)
      (by rw [wX5, wX35]; exact Norm22.sc_div hO0) (by rw [wX6, wX29]; exact Norm22.sc_div hO0)
      (hexf Om hO0)
      (wX_le hT.le hW.le hOm.le n0 n0 n0 n0 s4.le n0 n0 hOm.le s1.le s2.le s3.le n0 n0)
      (wX_sub_lt (Norm22.nself T) (Norm22.nself W) (Norm22.nself Om) (sub0_lt (dsm n1 b1))
        (sub0_lt (dsm n2 b2)) (sub0_lt (dsm n3 b3)) (sub0_lt (dsm th b4)) (Norm22.nself th)
        (sub0_lt s6) (sub0_lt s5) (Norm22.nself Om) (Norm22.nself n1) (Norm22.nself n2)
        (Norm22.nself n3) (sub0_lt (dsm f' b5)) (sub0_lt (dsm a' b6)))
      (by rw [wX1, wX26]) (wX30 ..) (wX31 ..) (by rw [wX0, wX26]; exact hTW)
      (by rw [wX0]; exact hT) (fun v hv => hU v (by rw [hv, wX0])) hD hP1 hPj hzero hss1
  -- the census at the scale `s`
  have hom : ‖Om / s‖ ≤ 1 := div_int hs0 hOs
  have i1 := int_of_cong k1
  have i2 := int_of_cong k2
  have i3 := int_of_cong k3
  have i4 := int_of_cong k4
  have i5 := int_of_cong k5
  have i6 := int_of_cong k6
  have hL : ∀ i ∈ L2X ex6, ‖wX T W s (n1 / s) (n2 / s) (n3 / s) (th / s) th a' f' Om n1 n2 n3
      (f' / s) (a' / s) i‖ ≤ ‖s‖ := (pt s hs0).mpr ⟨b4, hOs, b1, b2, b3, b5, b6⟩
  have hres : ∀ q ∈ ([3, 4, 5, 6] ++ ex6.map Prod.snd).zip [c1, c2, c3, c4, c5, c6],
      wX T W s (c1 : C7) (c2 : C7) (c3 : C7) (c4 : C7) th ((0 : ℕ) : C7) ((0 : ℕ) : C7) Om n1
        n2 n3 (c5 : C7) (c6 : C7) q.1 = (q.2 : C7) := by
    intro q hq
    have e : ([3, 4, 5, 6] ++ ex6.map Prod.snd).zip [c1, c2, c3, c4, c5, c6] =
        [(3, c1), (4, c2), (5, c3), (6, c4), (7, c5), (8, c6)] := rfl
    rw [e] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact wX3 ..
    · exact wX4 ..
    · exact wX5 ..
    · exact wX6 ..
    · exact wX7 ..
    · exact wX8 ..
  have hnd := normal_dirX (a0 := 0) (f0 := 0) (om := Om / s) (cs := [c1, c2, c3, c4, c5, c6])
    hchk hfib (hrep s (n1 / s) (n2 / s) (n3 / s) (th / s) (f' / s) (a' / s))
    (wX_le hT.le hW.le sl i1 i2 i3 i4 s4.le s6.le s5.le hOm.le s1.le s2.le s3.le i5 i6)
    hs0 hs hom hL (by rw [wX0, wX26]; exact hTW) (by rw [wX1, wX26]) (wX2 ..)
    (by rw [wX32]; exact Norm22.sc_div hs0)
    (by rw [wX3, wX33]; exact Norm22.sc_div hs0) (by rw [wX4, wX34]; exact Norm22.sc_div hs0)
    (by rw [wX5, wX35]; exact Norm22.sc_div hs0) (by rw [wX6, wX29]; exact Norm22.sc_div hs0)
    (hexf s hs0)
    (wX_le hT.le hW.le sl (nl c1) (nl c2) (nl c3) (nl c4) s4.le n0 n0 hOm.le s1.le s2.le
      s3.le (nl c5) (nl c6))
    (wX_sub_lt (Norm22.nself T) (Norm22.nself W) (Norm22.nself s) k1 k2 k3 k4 (Norm22.nself th)
      (sub0_lt s6) (sub0_lt s5) (Norm22.nself Om) (Norm22.nself n1) (Norm22.nself n2)
      (Norm22.nself n3) k5 k6)
    (by rw [wX1, wX26]) (wX30 ..) (wX31 ..) (by rw [wX0, wX26]; exact hTW)
    (by rw [wX0]; exact hT) (fun v hv => hU v (by rw [hv, wX0])) hD hP1 hPj rfl hdir hres hss1
  obtain ⟨rad, h1, h2, h3, h4⟩ := hnd
  rw [wX0] at h4
  exact ⟨rad, h1, h2, h3, h4⟩

/-! ## Five normal coordinates: the second and fourth loci -/

/-- **Phase A at a place, five normal coordinates** (`ex5`: the kept parameter `a'` at `x₃₀`
with residue `a₀`, the normal coordinates `n₁, n₂, n₃, θ, f` at `x₃₃, x₃₄, x₃₅, x₂₉, x₃₁`): the
transverse coordinate `Ω` is at most every bound `‖s‖` of the normal coordinates. -/
theorem phaseA5 {dual : Bool} {F : Fam16} {k a0 : ℕ} (hchk : famChkX ex5 F = true)
    (hfib : fibChkX dual ([3, 4, 5, 6] ++ ex5.map Prod.snd) (famGX ex5 F) (famDc F) a0 0 k =
      true)
    {T W th a' f' Om n1 n2 n3 a b d B C r X Y : C7}
    (hrep : ∀ s v1 v2 v3 v4 v5 : C7,
      ChartRep16 F (wX T W s v1 v2 v3 v4 th a' f' Om n1 n2 n3 v5 0) a b d B C r X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1)
    (hU : ∀ v : ℕ → C7, v 0 = T → ‖eval v (Norm22.unit1 dual)‖ = 1) (hOm : ‖Om‖ < 1)
    (ha : ‖a'‖ ≤ 1) (ca : ‖a' - (a0 : C7)‖ < 1)
    {s : C7} (b1 : ‖n1‖ ≤ ‖s‖) (b2 : ‖n2‖ ≤ ‖s‖) (b3 : ‖n3‖ ≤ ‖s‖) (b4 : ‖th‖ ≤ ‖s‖)
    (b5 : ‖f'‖ ≤ ‖s‖) (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0) :
    ‖Om‖ ≤ ‖s‖ := by
  have hW : ‖W‖ = 1 := by
    have h := congrArg norm hTW
    rw [norm_mul, hT, one_mul, norm_one] at h
    exact h
  have hss1 : ∀ x ∈ [3, 4, 5, 6] ++ ex5.map Prod.snd, x ≠ 1 := by decide
  have mL2 : ∀ i ∈ L2X ex5, i = 29 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 31 := by
    decide
  have mex : ∀ p ∈ ex5, p = (31, 7) := by decide
  have mss : ∀ x ∈ [3, 4, 5, 6] ++ ex5.map Prod.snd,
      x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
  have n0 : ‖((0 : ℕ) : C7)‖ ≤ 1 := TPoint.norm_nat_le_one 0
  have nz : ‖(0 : C7)‖ ≤ 1 := by
    rw [norm_zero]
    exact zero_le_one
  have zz : ‖(0 : C7) - 0‖ < 1 := by
    rw [sub_zero, norm_zero]
    exact zero_lt_one
  have nl : ∀ n : ℕ, ‖(n : C7)‖ ≤ 1 := TPoint.norm_nat_le_one
  by_contra hlt
  push_neg at hlt
  have hsO : ‖s‖ < 1 := hlt.trans hOm
  have s1 : ‖n1‖ < 1 := lt_of_le_of_lt b1 hsO
  have s2 : ‖n2‖ < 1 := lt_of_le_of_lt b2 hsO
  have s3 : ‖n3‖ < 1 := lt_of_le_of_lt b3 hsO
  have s4 : ‖th‖ < 1 := lt_of_le_of_lt b4 hsO
  have s5 : ‖f'‖ < 1 := lt_of_le_of_lt b5 hsO
  have hO0 : Om ≠ 0 := by
    intro e
    rw [e, norm_zero] at hlt
    exact absurd hlt (not_lt.mpr (norm_nonneg s))
  have dsm : ∀ n : C7, ‖n‖ ≤ ‖s‖ → ‖n / Om‖ < 1 := fun n hn =>
    div_small hO0 (lt_of_le_of_lt hn hlt)
  -- the point at the scale `Ω`
  have hL : ∀ i ∈ L2X ex5, ‖wX T W Om (n1 / Om) (n2 / Om) (n3 / Om) (th / Om) th a' f' Om n1 n2
      n3 (f' / Om) 0 i‖ ≤ ‖Om‖ := by
    intro i hi
    rcases mL2 i hi with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [wX29]; exact b4.trans hlt.le
    · exact le_of_eq (by rw [wX32])
    · rw [wX33]; exact b1.trans hlt.le
    · rw [wX34]; exact b2.trans hlt.le
    · rw [wX35]; exact b3.trans hlt.le
    · rw [wX31]; exact b5.trans hlt.le
  have hexf : ∀ p ∈ ex5, Om * wX T W Om (n1 / Om) (n2 / Om) (n3 / Om) (th / Om) th a' f' Om n1
      n2 n3 (f' / Om) 0 p.2 = wX T W Om (n1 / Om) (n2 / Om) (n3 / Om) (th / Om) th a' f' Om n1
      n2 n3 (f' / Om) 0 p.1 := by
    intro p hp
    rcases mex p hp with rfl
    show Om * wX T W Om (n1 / Om) (n2 / Om) (n3 / Om) (th / Om) th a' f' Om n1 n2 n3 (f' / Om)
      0 7 = wX T W Om (n1 / Om) (n2 / Om) (n3 / Om) (th / Om) th a' f' Om n1 n2 n3 (f' / Om) 0 31
    rw [wX7, wX31]
    exact Norm22.sc_div hO0
  have hzero : ∀ x ∈ [3, 4, 5, 6] ++ ex5.map Prod.snd,
      wX T W Om ((0 : ℕ) : C7) ((0 : ℕ) : C7) ((0 : ℕ) : C7) ((0 : ℕ) : C7) th (a0 : C7)
        ((0 : ℕ) : C7) Om n1 n2 n3 ((0 : ℕ) : C7) 0 x = ((0 : ℕ) : C7) := by
    intro x hx
    rcases mss x hx with rfl | rfl | rfl | rfl | rfl
    · exact wX3 ..
    · exact wX4 ..
    · exact wX5 ..
    · exact wX6 ..
    · exact wX7 ..
  exact phaseX (a0 := a0) (f0 := 0) hchk hfib
    (hrep Om (n1 / Om) (n2 / Om) (n3 / Om) (th / Om) (f' / Om))
    (wX_le hT.le hW.le hOm.le (dsm n1 b1).le (dsm n2 b2).le (dsm n3 b3).le (dsm th b4).le
      s4.le ha s5.le hOm.le s1.le s2.le s3.le (dsm f' b5).le nz)
    hO0 hOm hL (by rw [wX0, wX26]; exact hTW) (by rw [wX1, wX26]) (wX2 ..) (wX32 ..).symm
    (by rw [wX3, wX33]; exact Norm22.sc_div hO0) (by rw [wX4, wX34]; exact Norm22.sc_div hO0)
    (by rw [wX5, wX35]; exact Norm22.sc_div hO0) (by rw [wX6, wX29]; exact Norm22.sc_div hO0)
    hexf
    (wX_le hT.le hW.le hOm.le n0 n0 n0 n0 s4.le (nl a0) n0 hOm.le s1.le s2.le s3.le n0 nz)
    (wX_sub_lt (Norm22.nself T) (Norm22.nself W) (Norm22.nself Om) (sub0_lt (dsm n1 b1))
      (sub0_lt (dsm n2 b2)) (sub0_lt (dsm n3 b3)) (sub0_lt (dsm th b4)) (Norm22.nself th)
      ca (sub0_lt s5) (Norm22.nself Om) (Norm22.nself n1) (Norm22.nself n2)
      (Norm22.nself n3) (sub0_lt (dsm f' b5)) zz)
    (by rw [wX1, wX26]) (wX30 ..) (wX31 ..) (by rw [wX0, wX26]; exact hTW)
    (by rw [wX0]; exact hT) (fun v hv => hU v (by rw [hv, wX0])) hD hP1 hPj hzero hss1

/-- **On the locus itself**: if the five normal coordinates vanish, then `Ω = 0` (phase A). -/
theorem place_exact5 {dual : Bool} {F : Fam16} {k a0 : ℕ} (hchk : famChkX ex5 F = true)
    (hfib : fibChkX dual ([3, 4, 5, 6] ++ ex5.map Prod.snd) (famGX ex5 F) (famDc F) a0 0 k =
      true)
    {T W th a' f' Om n1 n2 n3 a b d B C r X Y : C7}
    (hrep : ∀ s v1 v2 v3 v4 v5 : C7,
      ChartRep16 F (wX T W s v1 v2 v3 v4 th a' f' Om n1 n2 n3 v5 0) a b d B C r X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1)
    (hU : ∀ v : ℕ → C7, v 0 = T → ‖eval v (Norm22.unit1 dual)‖ = 1) (hOm : ‖Om‖ < 1)
    (ha : ‖a'‖ ≤ 1) (ca : ‖a' - (a0 : C7)‖ < 1) (e1 : n1 = 0) (e2 : n2 = 0) (e3 : n3 = 0)
    (e4 : th = 0) (e5 : f' = 0) (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0) :
    Om = 0 := by
  have h := phaseA5 (s := 0) hchk hfib hrep hTW hT hU hOm ha ca (le_of_eq (by rw [e1]))
    (le_of_eq (by rw [e2])) (le_of_eq (by rw [e3])) (le_of_eq (by rw [e4]))
    (le_of_eq (by rw [e5])) hD hP1 hPj
  rw [norm_zero] at h
  exact norm_le_zero_iff.mp h

/-- **Lemma 16.1 at a place, five normal coordinates** (`ex5`): the kept parameter `a'` at `x₃₀`
with residue `a₀`, the normal coordinates `n₁, n₂, n₃, θ, f` (`x₃₃, x₃₄, x₃₅, x₂₉, x₃₁`) are at
most the rational scale `s`, with a normalized direction of residues `c₁, …, c₅`. Then the
derivation of the direction ends with a radical `rad` with `rad(T)` small. -/
theorem place_root5 {dual : Bool} {F : Fam16} {k a0 : ℕ} (hchk : famChkX ex5 F = true)
    (hfib : fibChkX dual ([3, 4, 5, 6] ++ ex5.map Prod.snd) (famGX ex5 F) (famDc F) a0 0 k =
      true)
    {T W th a' f' Om n1 n2 n3 a b d B C r X Y : C7}
    (hrep : ∀ s v1 v2 v3 v4 v5 : C7,
      ChartRep16 F (wX T W s v1 v2 v3 v4 th a' f' Om n1 n2 n3 v5 0) a b d B C r X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1)
    (hU : ∀ v : ℕ → C7, v 0 = T → ‖eval v (Norm22.unit1 dual)‖ = 1) (hOm : ‖Om‖ < 1)
    (ha : ‖a'‖ ≤ 1) (ca : ‖a' - (a0 : C7)‖ < 1)
    {s : C7} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (b1 : ‖n1‖ ≤ ‖s‖) (b2 : ‖n2‖ ≤ ‖s‖)
    (b3 : ‖n3‖ ≤ ‖s‖) (b4 : ‖th‖ ≤ ‖s‖) (b5 : ‖f'‖ ≤ ‖s‖)
    {c1 c2 c3 c4 c5 : ℕ} (k1 : ‖n1 / s - (c1 : C7)‖ < 1) (k2 : ‖n2 / s - (c2 : C7)‖ < 1)
    (k3 : ‖n3 / s - (c3 : C7)‖ < 1) (k4 : ‖th / s - (c4 : C7)‖ < 1)
    (k5 : ‖f' / s - (c5 : C7)‖ < 1)
    (hdir : IsDirL [c1, c2, c3, c4, c5]) (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0) :
    ∃ rad : FPoly.FP, finX dual ex5 F a0 0 [c1, c2, c3, c4, c5] = some rad ∧
      rad.length ≤ k + 1 ∧ fzero rad = false ∧ ‖hornerC T rad‖ < 1 := by
  have hW : ‖W‖ = 1 := by
    have h := congrArg norm hTW
    rw [norm_mul, hT, one_mul, norm_one] at h
    exact h
  have hss1 : ∀ x ∈ [3, 4, 5, 6] ++ ex5.map Prod.snd, x ≠ 1 := by decide
  have mL2 : ∀ i ∈ L2X ex5, i = 29 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 31 := by
    decide
  have mex : ∀ p ∈ ex5, p = (31, 7) := by decide
  have sl : ‖s‖ ≤ 1 := hs.le
  have s1 : ‖n1‖ < 1 := lt_of_le_of_lt b1 hs
  have s2 : ‖n2‖ < 1 := lt_of_le_of_lt b2 hs
  have s3 : ‖n3‖ < 1 := lt_of_le_of_lt b3 hs
  have s4 : ‖th‖ < 1 := lt_of_le_of_lt b4 hs
  have s5 : ‖f'‖ < 1 := lt_of_le_of_lt b5 hs
  have n0 : ‖((0 : ℕ) : C7)‖ ≤ 1 := TPoint.norm_nat_le_one 0
  have nz : ‖(0 : C7)‖ ≤ 1 := by
    rw [norm_zero]
    exact zero_le_one
  have zz : ‖(0 : C7) - 0‖ < 1 := by
    rw [sub_zero, norm_zero]
    exact zero_lt_one
  have nl : ∀ n : ℕ, ‖(n : C7)‖ ≤ 1 := TPoint.norm_nat_le_one
  -- phase A
  have hOs : ‖Om‖ ≤ ‖s‖ := phaseA5 hchk hfib hrep hTW hT hU hOm ha ca b1 b2 b3 b4 b5 hD hP1 hPj
  -- the census at the scale `s`
  have hom : ‖Om / s‖ ≤ 1 := div_int hs0 hOs
  have i1 := int_of_cong k1
  have i2 := int_of_cong k2
  have i3 := int_of_cong k3
  have i4 := int_of_cong k4
  have i5 := int_of_cong k5
  have hL : ∀ i ∈ L2X ex5, ‖wX T W s (n1 / s) (n2 / s) (n3 / s) (th / s) th a' f' Om n1 n2 n3
      (f' / s) 0 i‖ ≤ ‖s‖ := by
    intro i hi
    rcases mL2 i hi with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [wX29]; exact b4
    · rw [wX32]; exact hOs
    · rw [wX33]; exact b1
    · rw [wX34]; exact b2
    · rw [wX35]; exact b3
    · rw [wX31]; exact b5
  have hexf : ∀ p ∈ ex5, s * wX T W s (n1 / s) (n2 / s) (n3 / s) (th / s) th a' f' Om n1 n2 n3
      (f' / s) 0 p.2 = wX T W s (n1 / s) (n2 / s) (n3 / s) (th / s) th a' f' Om n1 n2 n3
      (f' / s) 0 p.1 := by
    intro p hp
    rcases mex p hp with rfl
    show s * wX T W s (n1 / s) (n2 / s) (n3 / s) (th / s) th a' f' Om n1 n2 n3 (f' / s) 0 7 =
      wX T W s (n1 / s) (n2 / s) (n3 / s) (th / s) th a' f' Om n1 n2 n3 (f' / s) 0 31
    rw [wX7, wX31]
    exact Norm22.sc_div hs0
  have hres : ∀ q ∈ ([3, 4, 5, 6] ++ ex5.map Prod.snd).zip [c1, c2, c3, c4, c5],
      wX T W s (c1 : C7) (c2 : C7) (c3 : C7) (c4 : C7) th (a0 : C7) ((0 : ℕ) : C7) Om n1
        n2 n3 (c5 : C7) 0 q.1 = (q.2 : C7) := by
    intro q hq
    have e : ([3, 4, 5, 6] ++ ex5.map Prod.snd).zip [c1, c2, c3, c4, c5] =
        [(3, c1), (4, c2), (5, c3), (6, c4), (7, c5)] := rfl
    rw [e] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact wX3 ..
    · exact wX4 ..
    · exact wX5 ..
    · exact wX6 ..
    · exact wX7 ..
  have hnd := normal_dirX (a0 := a0) (f0 := 0) (om := Om / s) (cs := [c1, c2, c3, c4, c5])
    hchk hfib (hrep s (n1 / s) (n2 / s) (n3 / s) (th / s) (f' / s))
    (wX_le hT.le hW.le sl i1 i2 i3 i4 s4.le ha s5.le hOm.le s1.le s2.le s3.le i5 nz)
    hs0 hs hom hL (by rw [wX0, wX26]; exact hTW) (by rw [wX1, wX26]) (wX2 ..)
    (by rw [wX32]; exact Norm22.sc_div hs0)
    (by rw [wX3, wX33]; exact Norm22.sc_div hs0) (by rw [wX4, wX34]; exact Norm22.sc_div hs0)
    (by rw [wX5, wX35]; exact Norm22.sc_div hs0) (by rw [wX6, wX29]; exact Norm22.sc_div hs0)
    hexf
    (wX_le hT.le hW.le sl (nl c1) (nl c2) (nl c3) (nl c4) s4.le (nl a0) n0 hOm.le s1.le s2.le
      s3.le (nl c5) nz)
    (wX_sub_lt (Norm22.nself T) (Norm22.nself W) (Norm22.nself s) k1 k2 k3 k4 (Norm22.nself th)
      ca (sub0_lt s5) (Norm22.nself Om) (Norm22.nself n1) (Norm22.nself n2)
      (Norm22.nself n3) k5 zz)
    (by rw [wX1, wX26]) (wX30 ..) (wX31 ..) (by rw [wX0, wX26]; exact hTW)
    (by rw [wX0]; exact hT) (fun v hv => hU v (by rw [hv, wX0])) hD hP1 hPj rfl hdir hres hss1
  obtain ⟨rad, h1, h2, h3, h4⟩ := hnd
  rw [wX0] at h4
  exact ⟨rad, h1, h2, h3, h4⟩

end NahmDR.Sec16
