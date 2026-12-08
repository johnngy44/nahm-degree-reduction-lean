import NahmDR.Sec16XPlace
import NahmDR.Asm22

/-!
# The second and fourth loci and the zero centre in the chart

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 16.1 and
16.2. The families `famL2`, `famL4`, `famZC` of `Sec16X.lean` represent a place at the chart
point `wX` of `Sec16XPlace.lean`, for every scale.

* `rep_L2`: `T = X`, `W = 1/X`, `Ω = Y - W`, the kept parameter `d` at `x₃₀`; the normal
  coordinates `a`, `b - 1`, `B - 2`, `24 d r - d - 3 (2d - 1)²`, `C - (d - 1/2)`.
* `rep_L4`: `T = X + 1`, `W = 1/T`, `Ω = Y - (W - 1)`, the kept parameter `a`; the normal
  coordinates `b + a`, `d - a`, `B - 1`, `8 (a - 1) r - a`, `C - 1`.
* `rep_ZC`: `T = X + 1`; the normal coordinates `b`, `d`, `B`, `r`, `C`, `a`.
* `psi_eqsX`: the equations at a place; `forall₂_five`, `forall₂_six`: the residues of a
  direction.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.FPoly

namespace NahmDR.Sec16

/-! ## The polynomials of the chart at the point `wX` -/

section CoordX

variable (T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6 : C7)

theorem evX_yT : eval (wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6) Norm22.yT = T := by
  rw [Norm22.yT, evX, wX0]

theorem evX_yW : eval (wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6) Norm22.yW = W := by
  rw [Norm22.yW, evX, wX1]

theorem evX_yA : eval (wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6) Norm22.yA = a := by
  rw [Norm22.yA, evX, wX30]

theorem evX_yF : eval (wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6) Norm22.yF = f := by
  rw [Norm22.yF, evX, wX31]

theorem evX_yO : eval (wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6) Norm22.yO = Om := by
  rw [Norm22.yO, evX, wX32]

theorem evX_y1 : eval (wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6) Norm22.y1 = n1 := by
  rw [Norm22.y1, evX, wX33]

theorem evX_y2 : eval (wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6) Norm22.y2 = n2 := by
  rw [Norm22.y2, evX, wX34]

theorem evX_y3 : eval (wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6) Norm22.y3 = n3 := by
  rw [Norm22.y3, evX, wX35]

theorem evX_y4 : eval (wX T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 z5 z6) Norm22.y4 = th := by
  rw [Norm22.y4, evX, wX29]

end CoordX

theorem amX2 : algebraMap ℚ C7 2 = 2 := map_ofNat (algebraMap ℚ C7) 2

theorem amX8 : algebraMap ℚ C7 8 = 8 := map_ofNat (algebraMap ℚ C7) 8

theorem amX12 : algebraMap ℚ C7 12 = 12 := map_ofNat (algebraMap ℚ C7) 12

theorem amX24 : algebraMap ℚ C7 24 = 24 := map_ofNat (algebraMap ℚ C7) 24

theorem amXhalf : algebraMap ℚ C7 (1 / 2) = 1 / 2 := by
  rw [map_div₀, map_one, amX2]

/-! ## The families -/

theorem famZC_X : famZC.X = sub Norm22.yT (cC 1) := by
  unfold famZC
  with_reducible rfl

theorem famZC_Yc : famZC.Yc = sub Norm22.yW (cC 1) := by
  unfold famZC
  with_reducible rfl

theorem famZC_a : famZC.a = Norm22.yA := by
  unfold famZC
  with_reducible rfl

theorem famZC_b : famZC.b = Norm22.y1 := by
  unfold famZC
  with_reducible rfl

theorem famZC_d : famZC.d = Norm22.y2 := by
  unfold famZC
  with_reducible rfl

theorem famZC_B : famZC.B = Norm22.y3 := by
  unfold famZC
  with_reducible rfl

theorem famZC_C : famZC.C = Norm22.yF := by
  unfold famZC
  with_reducible rfl

theorem famZC_c1 : famZC.c1 = cC 1 := by
  unfold famZC
  with_reducible rfl

theorem famZC_c1r : famZC.c1r = Norm22.y4 := by
  unfold famZC
  with_reducible rfl

theorem famL4_X : famL4.X = sub Norm22.yT (cC 1) := by
  unfold famL4
  with_reducible rfl

theorem famL4_Yc : famL4.Yc = sub Norm22.yW (cC 1) := by
  unfold famL4
  with_reducible rfl

theorem famL4_a : famL4.a = Norm22.yA := by
  unfold famL4
  with_reducible rfl

theorem famL4_b : famL4.b = add (neg Norm22.yA) Norm22.y1 := by
  unfold famL4
  with_reducible rfl

theorem famL4_d : famL4.d = add Norm22.yA Norm22.y2 := by
  unfold famL4
  with_reducible rfl

theorem famL4_B : famL4.B = add (cC 1) Norm22.y3 := by
  unfold famL4
  with_reducible rfl

theorem famL4_C : famL4.C = add (cC 1) Norm22.yF := by
  unfold famL4
  with_reducible rfl

theorem famL4_c1 : famL4.c1 = sub (smul 8 Norm22.yA) (cC 8) := by
  unfold famL4
  with_reducible rfl

theorem famL4_c1r : famL4.c1r = add Norm22.yA Norm22.y4 := by
  unfold famL4
  with_reducible rfl

theorem famL2_X : famL2.X = Norm22.yT := by
  unfold famL2
  with_reducible rfl

theorem famL2_Yc : famL2.Yc = Norm22.yW := by
  unfold famL2
  with_reducible rfl

theorem famL2_a : famL2.a = Norm22.y1 := by
  unfold famL2
  with_reducible rfl

theorem famL2_b : famL2.b = add (cC 1) Norm22.y2 := by
  unfold famL2
  with_reducible rfl

theorem famL2_d : famL2.d = Norm22.yA := by
  unfold famL2
  with_reducible rfl

theorem famL2_B : famL2.B = add (cC 2) Norm22.y3 := by
  unfold famL2
  with_reducible rfl

theorem famL2_C : famL2.C = add (sub Norm22.yA (const nvC (1 / 2))) Norm22.yF := by
  unfold famL2
  with_reducible rfl

theorem famL2_c1 : famL2.c1 = smul 24 Norm22.yA := by
  unfold famL2
  with_reducible rfl

theorem famL2_c1r : famL2.c1r =
    add (add Norm22.yA (smul 12 (pow nvC (sub Norm22.yA (const nvC (1 / 2))) 2))) Norm22.y4 := by
  unfold famL2
  with_reducible rfl

/-! ## The places in the chart -/

/-- **The zero centre at a place**: `T = X + 1`, the normal coordinates `b, d, B` at
`x₃₃, x₃₄, x₃₅`, `r` at `x₂₉`, `C` at `x₃₁`, `a` at `x₃₀`. -/
theorem rep_ZC (X Y W sc z1 z2 z3 z4 z5 z6 a b d B C r : C7) :
    ChartRep16 famZC (wX (X + 1) W sc z1 z2 z3 z4 r a C (Y - (W - 1)) b d B z5 z6)
      a b d B C r X Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [famZC_X, eval_sub, evX_yT, Norm22.eval_cC, Nat.cast_one]
    ring
  · rw [famY, famZC_Yc, eval_add, eval_sub, evX_yW, Norm22.eval_cC, evX_yO, Nat.cast_one]
    ring
  · rw [famZC_a, evX_yA]
  · rw [famZC_b, evX_y1]
  · rw [famZC_d, evX_y2]
  · rw [famZC_B, evX_y3]
  · rw [famZC_C, evX_yF]
  · rw [famZC_c1r, famZC_c1, evX_y4, Norm22.eval_cC, Nat.cast_one, one_mul]

/-- **The fourth locus at a place**: `T = X + 1`, the kept parameter `a`, `Ω = Y - (W - 1)`,
`n₁ = b + a`, `n₂ = d - a`, `n₃ = B - 1`, `θ = 8 (a - 1) r - a`, `n₅ = C - 1`. -/
theorem rep_L4 (X Y W sc z1 z2 z3 z4 z5 z6 a b d B C r : C7) :
    ChartRep16 famL4 (wX (X + 1) W sc z1 z2 z3 z4 (8 * (a - 1) * r - a) a (C - 1)
      (Y - (W - 1)) (b + a) (d - a) (B - 1) z5 z6) a b d B C r X Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [famL4_X, eval_sub, evX_yT, Norm22.eval_cC, Nat.cast_one]
    ring
  · rw [famY, famL4_Yc, eval_add, eval_sub, evX_yW, Norm22.eval_cC, evX_yO, Nat.cast_one]
    ring
  · rw [famL4_a, evX_yA]
  · rw [famL4_b, eval_add, eval_neg, evX_yA, evX_y1]
    ring
  · rw [famL4_d, eval_add, evX_yA, evX_y2]
    ring
  · rw [famL4_B, eval_add, Norm22.eval_cC, evX_y3, Nat.cast_one]
    ring
  · rw [famL4_C, eval_add, Norm22.eval_cC, evX_yF, Nat.cast_one]
    ring
  · rw [famL4_c1r, famL4_c1, eval_add, eval_sub, eval_smul, Norm22.eval_cC, evX_yA, evX_y4,
      amX8, Nat.cast_ofNat]
    ring

/-- **The second locus at a place**: `T = X`, the kept parameter `d`, `Ω = Y - W`, `n₁ = a`,
`n₂ = b - 1`, `n₃ = B - 2`, `θ = 24 d r - d - 3 (2d - 1)²`, `n₅ = C - (d - 1/2)`. -/
theorem rep_L2 (X Y W sc z1 z2 z3 z4 z5 z6 a b d B C r : C7) :
    ChartRep16 famL2 (wX X W sc z1 z2 z3 z4 (24 * d * r - d - 3 * (2 * d - 1) ^ 2) d
      (C - (d - 1 / 2)) (Y - W) a (b - 1) (B - 2) z5 z6) a b d B C r X Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [famL2_X, evX_yT]
  · rw [famY, famL2_Yc, eval_add, evX_yW, evX_yO]
    ring
  · rw [famL2_a, evX_y1]
  · rw [famL2_b, eval_add, Norm22.eval_cC, evX_y2, Nat.cast_one]
    ring
  · rw [famL2_d, evX_yA]
  · rw [famL2_B, eval_add, Norm22.eval_cC, evX_y3, Nat.cast_ofNat]
    ring
  · rw [famL2_C, eval_add, eval_sub, eval_const, evX_yA, evX_yF, amXhalf]
    ring
  · rw [famL2_c1r, famL2_c1, eval_add, eval_add, eval_smul, eval_pow, eval_sub, eval_const,
      eval_smul, evX_yA, evX_y4, amXhalf, amX12, amX24]
    ring

/-! ## The equations at a place, and the residues of a direction -/

/-- The equations at a place, for the universal polynomials. -/
theorem psi_eqsX {m : ℕ} {α β δ : ℤ} {a b d B C r x y X Y : C7}
    (P : Asm22.PtFacts a b d B C r m α β δ x y X Y) :
    eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3 ∧
      ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0 := by
  have hD0 : hessDet a b d X Y ≠ 0 := P.hD0
  refine ⟨?_, ?_⟩
  · rw [psiLit_val hD0 (by simp), Asm22.Psi_one P.h1, mul_comm]
  · intro j hj
    have hj4 : j ∈ [1, 2, 3, 4] := List.mem_cons_of_mem _ hj
    have hj5 : j ∈ [2, 3, 4, 5] := by
      rcases List.mem_cons.mp hj with h | h
      · rw [h]
        decide
      rcases List.mem_cons.mp h with h | h
      · rw [h]
        decide
      rw [List.mem_singleton.mp h]
      decide
    rw [psiLit_val hD0 hj4]
    exact Asm22.Psi_zero (P.hl j hj5)

/-- The residues of a direction of five normal coordinates. -/
theorem forall₂_five {R : C7 → ℕ → Prop} {n1 n2 n3 n4 n5 : C7} {cs : List ℕ}
    (h : List.Forall₂ R [n1, n2, n3, n4, n5] cs) :
    ∃ c1 c2 c3 c4 c5 : ℕ, cs = [c1, c2, c3, c4, c5] ∧ R n1 c1 ∧ R n2 c2 ∧ R n3 c3 ∧
      R n4 c4 ∧ R n5 c5 := by
  cases h with
  | cons h1 h =>
    cases h with
    | cons h2 h =>
      cases h with
      | cons h3 h =>
        cases h with
        | cons h4 h =>
          cases h with
          | cons h5 h =>
            cases h
            exact ⟨_, _, _, _, _, rfl, h1, h2, h3, h4, h5⟩

/-- The residues of a direction of six normal coordinates. -/
theorem forall₂_six {R : C7 → ℕ → Prop} {n1 n2 n3 n4 n5 n6 : C7} {cs : List ℕ}
    (h : List.Forall₂ R [n1, n2, n3, n4, n5, n6] cs) :
    ∃ c1 c2 c3 c4 c5 c6 : ℕ, cs = [c1, c2, c3, c4, c5, c6] ∧ R n1 c1 ∧ R n2 c2 ∧ R n3 c3 ∧
      R n4 c4 ∧ R n5 c5 ∧ R n6 c6 := by
  cases h with
  | cons h1 h =>
    obtain ⟨c2, c3, c4, c5, c6, rfl, h2, h3, h4, h5, h6⟩ := forall₂_five h
    exact ⟨_, c2, c3, c4, c5, c6, rfl, h1, h2, h3, h4, h5, h6⟩

/-- The transverse coordinate `Y - (W - 1)` with `W = 1/(X + 1)` is `W (XY + X + Y)`. -/
theorem om_dual {X Y : C7} (hT : ‖X + 1‖ = 1) :
    ‖Y - ((X + 1)⁻¹ - 1)‖ = ‖X * Y + X + Y‖ := by
  have hT0 : X + 1 ≠ 0 := by
    intro e
    rw [e, norm_zero] at hT
    exact zero_ne_one hT
  have e : (X + 1)⁻¹ * (X * Y + X + Y) = Y - ((X + 1)⁻¹ - 1) := by
    have e1 : X * Y + X + Y = (X + 1) * (Y + 1) - 1 := by ring
    rw [e1, mul_sub, ← mul_assoc, inv_mul_cancel₀ hT0, one_mul, mul_one]
    ring
  rw [← e, norm_mul, norm_inv, hT, inv_one, one_mul]

end NahmDR.Sec16
