import NahmDR.Norm22

/-!
# The normal census of Lemma 22.3: the three families

"Classification of symmetric rank-two modular Nahm sums" (arXiv:2611.12868), Sections 22.4-22.5.
The curve fibres lie on three exact families (sum, product, dual sum). This file puts each of
them into the chart of `Norm22.lean` and states the normal census in the variables of a place:
integral `a, b, d`, a point `X, Y` with `X, 1 + X, D` units, shifts `B, C` with `θ B = 1`,
`‖θ‖ β = 1`, `β ≥ 7`, and `λ₁ = r`, `λ₂ = … = λ₅ = 0`. Put `v = θ C`, `ρ = θ² r`.

* sum: `T = X`, `Ω = Y + 1 + X`, `n₁ = d - (1 + 2b - a)`, `n₂ = v - 1`, `n₃ = ρ`;
* product: `T = X`, `Ω = Y - 1/X`, `n₁ = b - (1 + a v)`, `n₂ = d - a v²`, `n₃ = 2 a ρ - 1`;
* dual sum: `T = X + 1`, `Ω = Y - (1/(X + 1) - 1)`, `n₁ = b - (v (a - 1) - 1)`,
  `n₂ = d - (1 + v² (a - 1))`, `n₃ = 2 (a - 1) ρ - 1`;

and `n₄ = θ`. For a scale `s` with `‖nᵢ‖ ≤ ‖s‖ < 1` and a normalized direction `(c₁, …, c₄)`,
the residues of `nᵢ / s`, the theorems `sum_point`, `prod_point`, `dual_point` say: if `Ω` is
small, then the checked derivation of this direction ends with `T - t₀`, and `T ≡ t₀`.

* `psi_hyps`: the normalized coefficients vanish to the order `‖θ‖²` (`Lead5.psi_expand5`).
* `curve_small`: on a curve fibre the curve of the family is small at the place
  (`Norm22Data.curveChk_ok`), so `Ω` is small (`Om_sum`, `Om_prod`, `Om_dual`).
* `sum_dir`, …: `Norm22.normal_dir` for the family; `sum_phase`, …: `Norm22.phaseA`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra

namespace NahmDR.Norm22

/-! ## The normalized coefficients -/

/-- **The coefficient conditions in the normalization `θ B = 1`.** -/
theorem psi_hyps {a b d B C X Y r θ : C7} {β : ℝ} (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1)
    (idd : ‖d‖ ≤ 1) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (hD : hessDet a b d X Y ≠ 0) (hβ : 7 ≤ β)
    (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (hθB : θ * B = 1)
    (h1 : lam a b d B C X Y 1 = r) (h2 : lam a b d B C X Y 2 = 0)
    (h3 : lam a b d B C X Y 3 = 0) (h4 : lam a b d B C X Y 4 = 0)
    (h5 : lam a b d B C X Y 5 = 0) :
    ‖eval (uval5 a b d 1 (θ * C) X Y) (get tops 1) + θ * eval (uval5 a b d 1 (θ * C) X Y) (get
        subs 1) -
        θ ^ 2 * r * hessDet a b d X Y ^ 3‖ ≤ ‖θ‖ ^ 2 ∧
      ∀ j ∈ [2, 3, 4, 5],
        ‖eval (uval5 a b d 1 (θ * C) X Y) (get tops j) + θ * eval (uval5 a b d 1 (θ * C) X Y)
            (get subs j)‖ ≤ ‖θ‖ ^ 2 := by
  have hβ1 : 1 < β := by linarith
  have key : ∀ j : ℕ, (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) →
      ‖eval (uval5 a b d 1 (θ * C) X Y) (get tops j) + θ * eval (uval5 a b d 1 (θ * C) X Y) (get
          subs j) -
        θ ^ (j + 1) * Psi a b d B C X Y j‖ ≤ ‖θ‖ ^ 2 := by
    intro j hj
    have h := Lead5.psi_expand5 ia ib idd hX hY hD hβ1 hθ hB hC hj (fun _ => hβ)
    rw [hθB] at h
    exact h
  refine ⟨?_, ?_⟩
  · have h := key 1 (Or.inl rfl)
    have e : eval (uval5 a b d 1 (θ * C) X Y) (get tops 1) + θ * eval (uval5 a b d 1 (θ * C) X Y)
        (get subs 1) -
        θ ^ 2 * r * hessDet a b d X Y ^ 3 =
        eval (uval5 a b d 1 (θ * C) X Y) (get tops 1) + θ * eval (uval5 a b d 1 (θ * C) X Y) (get
            subs 1) -
        θ ^ (1 + 1) * Psi a b d B C X Y 1 := by
      rw [Psi, h1]
      ring
    rw [e]
    exact h
  · intro j hj
    have hj2 : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
      simp at hj
      exact hj
    have hz : Psi a b d B C X Y j = 0 := by
      rcases hj2 with e | e | e | e
      · rw [e, Psi, h2, mul_zero]
      · rw [e, Psi, h3, mul_zero]
      · rw [e, Psi, h4, mul_zero]
      · rw [e, Psi, h5, mul_zero]
    have h := key j (Or.inr hj2)
    rw [hz, mul_zero, sub_zero] at h
    exact h

/-! ## The fibres of the census -/

/-- A fibre of the list of a family is checked. -/
theorem census_fib {dual : Bool} {F : FamData} {fibs : List (ℕ × ℕ)}
    (h : censusFam dual F fibs = true) {a f : ℕ} (hm : (a, f) ∈ fibs) :
    fibChkN dual (famG F) (famDc F) a f = true := by
  unfold censusFam censusG at h
  have h2 := List.all_eq_true.mp h (a, f) hm
  exact h2

/-! ## The curve -/

/-- **The first leading equation at the residue point.** As in `Cen22.leading_point`: `E₀` is
small at the point `(X, Y)` with the residues of the parameters. -/
theorem E0_res_small {a b d B C X Y θ r : C7} {β : ℝ} {a0 b0 d0 u0 v0 r0 : ℕ}
    (ha : ‖a - (a0 : C7)‖ < 1) (hb : ‖b - (b0 : C7)‖ < 1) (hd : ‖d - (d0 : C7)‖ < 1)
    (hu : ‖θ * B - (u0 : C7)‖ < 1) (hv : ‖θ * C - (v0 : C7)‖ < 1)
    (hρ : ‖θ ^ 2 * r - (r0 : C7)‖ < 1) (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
    (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β)
    (hC : ‖C‖ ≤ β) (h1 : lam a b d B C X Y 1 = r) (h2 : lam a b d B C X Y 2 = 0)
    (h3 : lam a b d B C X Y 3 = 0) :
    ‖eval (wC (a0 : C7) (b0 : C7) (d0 : C7) (u0 : C7) (v0 : C7) (r0 : C7) X Y) cE0‖ < 1 := by
  obtain ⟨-, -, -, hiE, -, -, -, -⟩ := chart_facts
  have ia := int_of_cong ha
  have ib := int_of_cong hb
  have idd := int_of_cong hd
  have iu := int_of_cong hu
  have iv := int_of_cong hv
  have iρ := int_of_cong hρ
  obtain ⟨sE, -, -⟩ := chart_small ia ib idd hX hY hD hβ hθ hB hC h1 h2 h3
  obtain ⟨W, hW⟩ : ∃ W : ℕ → C7, W = wC a b d (θ * B) (θ * C) (θ ^ 2 * r) X Y := ⟨_, rfl⟩
  obtain ⟨W0, hW0⟩ : ∃ W0 : ℕ → C7, W0 = wC (a0 : C7) (b0 : C7) (d0 : C7) (u0 : C7)
      (v0 : C7) (r0 : C7) X Y := ⟨_, rfl⟩
  rw [← hW] at sE
  rw [← hW0]
  have hWi : ∀ i, ‖W i‖ ≤ 1 := by
    rw [hW]
    exact wC_le ia ib idd iu iv iρ hX.le hY.le
  have hW0i : ∀ i, ‖W0 i‖ ≤ 1 := by
    rw [hW0]
    exact wC_le (TPoint.norm_nat_le_one a0) (TPoint.norm_nat_le_one b0)
      (TPoint.norm_nat_le_one d0) (TPoint.norm_nat_le_one u0) (TPoint.norm_nat_le_one v0)
      (TPoint.norm_nat_le_one r0) hX.le hY.le
  have hWd : ∀ i, ‖W i - W0 i‖ < 1 := by
    rw [hW0, hW]
    exact wC_sub_lt ha hb hd hu hv hρ
  have cong : ∀ p : QPoly, intOK p = true → ‖eval W p - eval W0 p‖ < 1 :=
    fun p hp => UCensus.norm_eval_sub_lt hWi hW0i hWd p hp
  exact small_of_sub sE (cong cE0 hiE)

theorem curveE0_eq (f : Fib) (k : ℕ) : curveE0 f k =
    (shOK (specF f cE0) && [1, 2, 3, 4, 5, 6].any fun (m : ℕ) =>
      smallOK (normalize (sub (sh (specF f cE0)) (smul (m : ℚ) (curveP k))))) := by
  unfold curveE0
  with_reducible rfl

/-- **On a curve fibre the curve is small at the place.** -/
theorem curve_small {f : Fib} {k : ℕ} (hk : curveE0 f k = true) {X Y : C7} (hX : ‖X‖ ≤ 1)
    (hY : ‖Y‖ ≤ 1)
    (hE : ‖eval (wC (f.a : C7) (f.b : C7) (f.d : C7) (f.u : C7) (f.v : C7) (f.rho : C7) X Y)
      cE0‖ < 1) :
    ‖eval (wC (f.a : C7) (f.b : C7) (f.d : C7) (f.u : C7) (f.v : C7) (f.rho : C7) X Y)
      (curveP k)‖ < 1 := by
  rw [curveE0_eq] at hk
  have hk2 : shOK (specF f cE0) = true ∧ ∃ m : ℕ, m ∈ [1, 2, 3, 4, 5, 6] ∧
      smallOK (normalize (sub (sh (specF f cE0)) (smul (m : ℚ) (curveP k)))) = true := by
    rw [Bool.and_eq_true, List.any_eq_true] at hk
    exact hk
  obtain ⟨oE, m, hm, hs⟩ := hk2
  obtain ⟨W0, hW0⟩ : ∃ W0 : ℕ → C7, W0 = wC (f.a : C7) (f.b : C7) (f.d : C7) (f.u : C7)
      (f.v : C7) (f.rho : C7) X Y := ⟨_, rfl⟩
  rw [← hW0] at hE
  rw [← hW0]
  have hW0i : ∀ i, ‖W0 i‖ ≤ 1 := by
    rw [hW0]
    exact wC_le (TPoint.norm_nat_le_one _) (TPoint.norm_nat_le_one _)
      (TPoint.norm_nat_le_one _) (TPoint.norm_nat_le_one _) (TPoint.norm_nat_le_one _)
      (TPoint.norm_nat_le_one _) hX hY
  have vE : eval W0 (sh (specF f cE0)) = eval W0 cE0 := by
    rw [eval_sh _ _ oE, hW0, eval_specF]
  have hs' := norm_eval_small hW0i _ hs
  rw [eval_normalize, eval_sub, eval_smul, vE, algebraMap_F, Rat.cast_natCast] at hs'
  have hmul : ‖(m : C7) * eval W0 (curveP k)‖ < 1 := small_of_sub hE hs'
  have hcop : ∀ n ∈ [1, 2, 3, 4, 5, 6], Nat.Coprime 7 n := by decide
  have hmn : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one (hcop m hm)
  rw [norm_mul, hmn, one_mul] at hmul
  exact hmul

theorem curveP_zero : curveP 0 = add (add Cen22.vX Cen22.vY) Cen22.one := by
  unfold curveP
  rw [if_pos (rfl : (0 : ℕ) = 0)]

theorem curveP_one : curveP 1 = sub (mul Cen22.vX Cen22.vY) Cen22.one := by
  unfold curveP
  rw [if_neg (by decide : ¬ (1 : ℕ) = 0), if_pos (rfl : (1 : ℕ) = 1)]

theorem curveP_two : curveP 2 = add (mul Cen22.vX Cen22.vY) (add Cen22.vX Cen22.vY) := by
  unfold curveP
  rw [if_neg (by decide : ¬ (2 : ℕ) = 0), if_neg (by decide : ¬ (2 : ℕ) = 1)]

theorem eval_curve0 (w : ℕ → C7) : eval w (curveP 0) = w 0 + w 1 + 1 := by
  rw [curveP_zero, eval_add, eval_add, Cen22.vX, eval_var, Cen22.vY, eval_var, Cen22.one,
    eval_const, map_one]

theorem eval_curve1 (w : ℕ → C7) : eval w (curveP 1) = w 0 * w 1 - 1 := by
  rw [curveP_one, eval_sub, eval_mul, Cen22.vX, eval_var, Cen22.vY, eval_var, Cen22.one,
    eval_const, map_one]

theorem eval_curve2 (w : ℕ → C7) : eval w (curveP 2) = w 0 * w 1 + (w 0 + w 1) := by
  rw [curveP_two, eval_add, eval_mul, eval_add, Cen22.vX, eval_var, Cen22.vY, eval_var]

/-- The transverse coordinate of the sum family. -/
theorem Om_sum {X Y : C7} (h : ‖X + Y + 1‖ < 1) : ‖Y + 1 + X‖ < 1 := by
  have e : Y + 1 + X = X + Y + 1 := by ring
  rw [e]
  exact h

/-- The transverse coordinate of the product family. -/
theorem Om_prod {X Y : C7} (hX : ‖X‖ = 1) (h : ‖X * Y - 1‖ < 1) : ‖Y - X⁻¹‖ < 1 := by
  have hX0 : X ≠ 0 := by
    intro e
    rw [e, norm_zero] at hX
    exact absurd hX zero_ne_one
  have e : X⁻¹ * (X * Y - 1) = Y - X⁻¹ := by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hX0, one_mul, mul_one]
  rw [← e, norm_mul, norm_inv, hX, inv_one, one_mul]
  exact h

/-- The transverse coordinate of the dual-sum family. -/
theorem Om_dual {X Y : C7} (hX1 : ‖1 + X‖ = 1) (h : ‖X * Y + (X + Y)‖ < 1) :
    ‖Y - ((X + 1)⁻¹ - 1)‖ < 1 := by
  have hT : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact hX1
  have hT0 : X + 1 ≠ 0 := by
    intro e
    rw [e, norm_zero] at hT
    exact absurd hT zero_ne_one
  have e : (X + 1)⁻¹ * (X * Y + (X + Y)) = Y - ((X + 1)⁻¹ - 1) := by
    have e1 : X * Y + (X + Y) = (X + 1) * (Y + 1) - 1 := by ring
    rw [e1, mul_sub, ← mul_assoc, inv_mul_cancel₀ hT0, one_mul, mul_one]
    ring
  rw [← e, norm_mul, norm_inv, hT, inv_one, one_mul]
  exact h

/-! ## The polynomials of the chart at the point -/

section Coords

variable (T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 : C7)

theorem ev_yT : eval (wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3) yT = T := by
  rw [yT, xC, eval_var, wN0]

theorem ev_yW : eval (wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3) yW = W := by
  rw [yW, xC, eval_var, wN1]

theorem ev_yA : eval (wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3) yA = a := by
  rw [yA, xC, eval_var, wN30]

theorem ev_yF : eval (wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3) yF = f := by
  rw [yF, xC, eval_var, wN31]

theorem ev_yO : eval (wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3) yO = Om := by
  rw [yO, xC, eval_var, wN32]

theorem ev_y1 : eval (wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3) y1 = n1 := by
  rw [y1, xC, eval_var, wN33]

theorem ev_y2 : eval (wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3) y2 = n2 := by
  rw [y2, xC, eval_var, wN34]

theorem ev_y3 : eval (wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3) y3 = n3 := by
  rw [y3, xC, eval_var, wN35]

end Coords

theorem am2 : algebraMap ℚ C7 2 = 2 := map_ofNat (algebraMap ℚ C7) 2

theorem sc_div {s x : C7} (hs : s ≠ 0) : s * (x / s) = x := by
  rw [← mul_div_assoc, mul_div_cancel_left₀ x hs]

/-! ## The three families: the polynomials -/

theorem famSum_X : famSum.X = yT := by
  unfold famSum
  with_reducible rfl

theorem famSum_Yc : famSum.Yc = sub (neg (cC 1)) yT := by
  unfold famSum
  with_reducible rfl

theorem famSum_b : famSum.b = yF := by
  unfold famSum
  with_reducible rfl

theorem famSum_d : famSum.d = add (sub (add (cC 1) (smul 2 yF)) yA) y1 := by
  unfold famSum
  with_reducible rfl

theorem famSum_v : famSum.v = add (cC 1) y2 := by
  unfold famSum
  with_reducible rfl

theorem famSum_c1 : famSum.c1 = cC 1 := by
  unfold famSum
  with_reducible rfl

theorem famSum_rho : famSum.rho = y3 := by
  unfold famSum
  with_reducible rfl

theorem famProd_X : famProd.X = yT := by
  unfold famProd
  with_reducible rfl

theorem famProd_Yc : famProd.Yc = yW := by
  unfold famProd
  with_reducible rfl

theorem famProd_b : famProd.b = add (add (cC 1) (mul yA yF)) y1 := by
  unfold famProd
  with_reducible rfl

theorem famProd_d : famProd.d = add (mul yA (mul yF yF)) y2 := by
  unfold famProd
  with_reducible rfl

theorem famProd_v : famProd.v = yF := by
  unfold famProd
  with_reducible rfl

theorem famProd_c1 : famProd.c1 = smul 2 yA := by
  unfold famProd
  with_reducible rfl

theorem famProd_rho : famProd.rho = add (cC 1) y3 := by
  unfold famProd
  with_reducible rfl

theorem famDual_X : famDual.X = sub yT (cC 1) := by
  unfold famDual
  with_reducible rfl

theorem famDual_Yc : famDual.Yc = sub yW (cC 1) := by
  unfold famDual
  with_reducible rfl

theorem famDual_b : famDual.b = add (sub (mul yF (sub yA (cC 1))) (cC 1)) y1 := by
  unfold famDual
  with_reducible rfl

theorem famDual_d : famDual.d = add (add (cC 1) (mul (mul yF yF) (sub yA (cC 1)))) y2 := by
  unfold famDual
  with_reducible rfl

theorem famDual_v : famDual.v = yF := by
  unfold famDual
  with_reducible rfl

theorem famDual_c1 : famDual.c1 = smul 2 (sub yA (cC 1)) := by
  unfold famDual
  with_reducible rfl

theorem famDual_rho : famDual.rho = add (cC 1) y3 := by
  unfold famDual
  with_reducible rfl

/-! ## The three families: the point of the chart represents the place -/

/-- The sum family: `T = X`, `f = b`, `Ω = Y + 1 + X`, `n₁ = d - (1 + 2b - a)`, `n₂ = v - 1`,
`n₃ = ρ`. -/
theorem rep_sum (X Y W sc z1 z2 z3 z4 th a b d v ρ : C7) :
    ChartRep famSum (wN X W sc z1 z2 z3 z4 th a b (Y + 1 + X) (d - (1 + 2 * b - a)) (v - 1) ρ)
      a b d v ρ X Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [famSum_X, ev_yT]
  · rw [famY, famSum_Yc, eval_add, eval_sub, eval_neg, eval_cC, ev_yT, ev_yO, Nat.cast_one]
    ring
  · rw [famSum_b, ev_yF]
  · rw [famSum_d, eval_add, eval_sub, eval_add, eval_cC, eval_smul, am2, ev_yF, ev_yA, ev_y1,
      Nat.cast_one]
    ring
  · rw [famSum_v, eval_add, eval_cC, ev_y2, Nat.cast_one]
    ring
  · rw [wN30]
  · rw [famSum_rho, famSum_c1, ev_y3, eval_cC, Nat.cast_one]
    ring

/-- The product family: `T = X`, `f = v`, `Ω = Y - W`, `n₁ = b - (1 + a v)`, `n₂ = d - a v²`,
`n₃ = 2 a ρ - 1`. -/
theorem rep_prod (X Y W sc z1 z2 z3 z4 th a b d v ρ : C7) :
    ChartRep famProd (wN X W sc z1 z2 z3 z4 th a v (Y - W) (b - (1 + a * v))
      (d - a * (v * v)) (2 * a * ρ - 1)) a b d v ρ X Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [famProd_X, ev_yT]
  · rw [famY, famProd_Yc, eval_add, ev_yW, ev_yO]
    ring
  · rw [famProd_b, eval_add, eval_add, eval_cC, eval_mul, ev_yA, ev_yF, ev_y1, Nat.cast_one]
    ring
  · rw [famProd_d, eval_add, eval_mul, eval_mul, ev_yA, ev_yF, ev_y2]
    ring
  · rw [famProd_v, ev_yF]
  · rw [wN30]
  · rw [famProd_rho, famProd_c1, eval_add, eval_cC, ev_y3, eval_smul, am2, ev_yA, Nat.cast_one]
    ring

/-- The dual-sum family: `T = X + 1`, `f = v`, `Ω = Y - (W - 1)`, `n₁ = b - (v (a - 1) - 1)`,
`n₂ = d - (1 + v² (a - 1))`, `n₃ = 2 (a - 1) ρ - 1`. -/
theorem rep_dual (X Y W sc z1 z2 z3 z4 th a b d v ρ : C7) :
    ChartRep famDual (wN (X + 1) W sc z1 z2 z3 z4 th a v (Y - (W - 1))
      (b - (v * (a - 1) - 1)) (d - (1 + v * v * (a - 1))) (2 * (a - 1) * ρ - 1))
      a b d v ρ X Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [famDual_X, eval_sub, ev_yT, eval_cC, Nat.cast_one]
    ring
  · rw [famY, famDual_Yc, eval_add, eval_sub, ev_yW, eval_cC, ev_yO, Nat.cast_one]
    ring
  · rw [famDual_b, eval_add, eval_sub, eval_mul, eval_sub, ev_yF, ev_yA, eval_cC, ev_y1,
      Nat.cast_one]
    ring
  · rw [famDual_d, eval_add, eval_add, eval_mul, eval_mul, eval_sub, eval_cC, ev_yF, ev_yA,
      ev_y2, Nat.cast_one]
    ring
  · rw [famDual_v, ev_yF]
  · rw [wN30]
  · rw [famDual_rho, famDual_c1, eval_add, ev_y3, eval_smul, am2, eval_sub, ev_yA, eval_cC,
      Nat.cast_one]
    ring

/-! ## The three families at a place -/

/-- **A direction of the sum family** (`T = X`, `f = b`): `Norm22.normal_dir` in the variables of
    the place. -/
theorem sum_dir
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 f0 : ℕ} (hfib : (a0, f0) ∈ sumFibs)
    (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1)
    (hY : ‖Y‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖b - (f0 : C7)‖ < 1)
    {sc om z1 z2 z3 z4 : C7} (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (hom : ‖om‖ ≤ 1)
    (rO : sc * om = Y + 1 + X) (r1 : sc * z1 = d - (1 + 2 * b - a))
    (r2 : sc * z2 = θ * C - 1) (r3 : sc * z3 = θ ^ 2 * r)
    (r4 : sc * z4 = θ) {c1 c2 c3 c4 : ℕ} (k1 : ‖z1 - (c1 : C7)‖ < 1)
    (k2 : ‖z2 - (c2 : C7)‖ < 1) (k3 : ‖z3 - (c3 : C7)‖ < 1) (k4 : ‖z4 - (c4 : C7)‖ < 1)
    (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD false ((dirG (fibG (famG famSum) a0 f0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 f0 (famDc famSum))))).pt = some t0 ∧ ‖X - (t0 : C7)‖ < 1 := by
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  obtain ⟨hP1, hPj⟩ := psi_hyps ia ib idd hX.le hY hD0 hβ hθ hB hC hθB h1 h2 h3 h4 h5
  have hT1 : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact hX1
  have hTn : ‖X‖ = 1 := hX
  have hT0 : X ≠ 0 := by
    intro e
    rw [e, norm_zero] at hTn
    exact absurd hTn zero_ne_one
  have hTW : X * X⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hU : ∀ w : ℕ → C7, w 0 = X → ‖eval w (unit1 false)‖ = 1 :=
    fun w hw => by
      rw [eval_unit1_false, hw, add_comm]
      exact hX1
  exact normal_dir famChk_sum (census_fib census_sum hfib)
    (rep_sum X Y X⁻¹ sc z1 z2 z3 z4 θ a b d (θ * C) (θ ^ 2 * r)) hTW hTn hU ia (ib) hsc0 hsc
    hom rO r1 r2 r3 r4 ca cf k1 k2 k3 k4 hD hP1 hPj hdir

/-- **Phase A for the sum family**: the transverse coordinate cannot be larger than all normal
coordinates. -/
theorem sum_phase
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 f0 : ℕ} (hfib : (a0, f0) ∈ sumFibs)
    (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1)
    (hY : ‖Y‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖b - (f0 : C7)‖ < 1)
    (hO0 : Y + 1 + X ≠ 0) (hO : ‖Y + 1 + X‖ < 1) {z1 z2 z3 z4 : C7}
    (r1 : (Y + 1 + X) * z1 = d - (1 + 2 * b - a))
    (r2 : (Y + 1 + X) * z2 = θ * C - 1)
    (r3 : (Y + 1 + X) * z3 = θ ^ 2 * r)
    (r4 : (Y + 1 + X) * z4 = θ) (k1 : ‖z1‖ < 1) (k2 : ‖z2‖ < 1) (k3 : ‖z3‖ < 1)
    (k4 : ‖z4‖ < 1) : False := by
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  obtain ⟨hP1, hPj⟩ := psi_hyps ia ib idd hX.le hY hD0 hβ hθ hB hC hθB h1 h2 h3 h4 h5
  have hT1 : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact hX1
  have hTn : ‖X‖ = 1 := hX
  have hT0 : X ≠ 0 := by
    intro e
    rw [e, norm_zero] at hTn
    exact absurd hTn zero_ne_one
  have hTW : X * X⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hU : ∀ w : ℕ → C7, w 0 = X → ‖eval w (unit1 false)‖ = 1 :=
    fun w hw => by
      rw [eval_unit1_false, hw, add_comm]
      exact hX1
  exact phaseA famChk_sum (census_fib census_sum hfib)
    (rep_sum X Y X⁻¹ (Y + 1 + X) z1 z2 z3 z4 θ a b d (θ * C) (θ ^ 2 * r)) hTW hTn hU ia (ib) hO0 hO
    rfl r1 r2 r3 r4 ca cf k1 k2 k3 k4 hD hP1 hPj

/-- **The normal census for the sum family.** Let `s` be a scale with `‖nᵢ‖ ≤ ‖s‖ < 1`, let the
residues `(c₁, …, c₄)` of `nᵢ / s` be a normalized direction, and let `Ω` be small. Then the
checked derivation of this direction ends with `T - t₀`, and `T ≡ t₀`. -/
theorem sum_point
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 f0 : ℕ} (hfib : (a0, f0) ∈ sumFibs)
    (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1)
    (hY : ‖Y‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖b - (f0 : C7)‖ < 1)
    {s : C7} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hΩ : ‖Y + 1 + X‖ < 1)
    (b1 : ‖d - (1 + 2 * b - a)‖ ≤ ‖s‖) (b2 : ‖θ * C - 1‖ ≤ ‖s‖)
    (b3 : ‖θ ^ 2 * r‖ ≤ ‖s‖) (b4 : ‖θ‖ ≤ ‖s‖) {c1 c2 c3 c4 : ℕ}
    (k1 : ‖(d - (1 + 2 * b - a)) / s - (c1 : C7)‖ < 1)
    (k2 : ‖(θ * C - 1) / s - (c2 : C7)‖ < 1)
    (k3 : ‖(θ ^ 2 * r) / s - (c3 : C7)‖ < 1)
    (k4 : ‖θ / s - (c4 : C7)‖ < 1) (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD false ((dirG (fibG (famG famSum) a0 f0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 f0 (famDc famSum))))).pt = some t0 ∧ ‖X - (t0 : C7)‖ < 1 := by
  by_cases hle : ‖Y + 1 + X‖ ≤ ‖s‖
  · have hom : ‖(Y + 1 + X) / s‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hs0)).mpr hle
    exact sum_dir hfib ia ib idd hX hX1 hY hD hβ hθ hB hC hθB h1 h2 h3 h4 h5 ca cf hs0 hs hom
        (sc_div hs0) (sc_div hs0) (sc_div hs0) (sc_div hs0)
      (sc_div hs0) k1 k2 k3 k4 hdir
  · exfalso
    have hlt : ‖s‖ < ‖Y + 1 + X‖ := not_le.mp hle
    have hO0 : Y + 1 + X ≠ 0 := by
      intro e
      rw [e, norm_zero] at hlt
      exact absurd hlt (not_lt.mpr (norm_nonneg s))
    have q : ∀ x : C7, ‖x‖ ≤ ‖s‖ → ‖x / (Y + 1 + X)‖ < 1 := by
      intro x hx
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hO0)]
      exact lt_of_le_of_lt hx hlt
    exact sum_phase hfib ia ib idd hX hX1 hY hD hβ hθ hB hC hθB h1 h2 h3 h4 h5 ca cf hO0 hΩ
        (sc_div hO0) (sc_div hO0) (sc_div hO0) (sc_div hO0)
      (q _ b1) (q _ b2) (q _ b3) (q _ b4)

/-- **A direction of the product family** (`T = X`, `f = v`): `Norm22.normal_dir` in the
    variables of the place. -/
theorem prod_dir
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 f0 : ℕ} (hfib : (a0, f0) ∈ prodFibs)
    (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1)
    (hY : ‖Y‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖θ * C - (f0 : C7)‖ < 1)
    {sc om z1 z2 z3 z4 : C7} (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (hom : ‖om‖ ≤ 1)
    (rO : sc * om = Y - X⁻¹) (r1 : sc * z1 = b - (1 + a * (θ * C)))
    (r2 : sc * z2 = d - a * (θ * C * (θ * C))) (r3 : sc * z3 = 2 * a * (θ ^ 2 * r) - 1)
    (r4 : sc * z4 = θ) {c1 c2 c3 c4 : ℕ} (k1 : ‖z1 - (c1 : C7)‖ < 1)
    (k2 : ‖z2 - (c2 : C7)‖ < 1) (k3 : ‖z3 - (c3 : C7)‖ < 1) (k4 : ‖z4 - (c4 : C7)‖ < 1)
    (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD false ((dirG (fibG (famG famProd) a0 f0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 f0 (famDc famProd))))).pt = some t0 ∧ ‖X - (t0 : C7)‖ < 1 := by
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  obtain ⟨hP1, hPj⟩ := psi_hyps ia ib idd hX.le hY hD0 hβ hθ hB hC hθB h1 h2 h3 h4 h5
  have hT1 : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact hX1
  have hTn : ‖X‖ = 1 := hX
  have hT0 : X ≠ 0 := by
    intro e
    rw [e, norm_zero] at hTn
    exact absurd hTn zero_ne_one
  have hTW : X * X⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hU : ∀ w : ℕ → C7, w 0 = X → ‖eval w (unit1 false)‖ = 1 :=
    fun w hw => by
      rw [eval_unit1_false, hw, add_comm]
      exact hX1
  exact normal_dir famChk_prod (census_fib census_prod hfib)
    (rep_prod X Y X⁻¹ sc z1 z2 z3 z4 θ a b d (θ * C) (θ ^ 2 * r)) hTW hTn hU ia (int_of_cong cf)
        hsc0 hsc
    hom rO r1 r2 r3 r4 ca cf k1 k2 k3 k4 hD hP1 hPj hdir

/-- **Phase A for the product family**: the transverse coordinate cannot be larger than all normal
coordinates. -/
theorem prod_phase
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 f0 : ℕ} (hfib : (a0, f0) ∈ prodFibs)
    (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1)
    (hY : ‖Y‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖θ * C - (f0 : C7)‖ < 1)
    (hO0 : Y - X⁻¹ ≠ 0) (hO : ‖Y - X⁻¹‖ < 1) {z1 z2 z3 z4 : C7}
    (r1 : (Y - X⁻¹) * z1 = b - (1 + a * (θ * C)))
    (r2 : (Y - X⁻¹) * z2 = d - a * (θ * C * (θ * C)))
    (r3 : (Y - X⁻¹) * z3 = 2 * a * (θ ^ 2 * r) - 1)
    (r4 : (Y - X⁻¹) * z4 = θ) (k1 : ‖z1‖ < 1) (k2 : ‖z2‖ < 1) (k3 : ‖z3‖ < 1)
    (k4 : ‖z4‖ < 1) : False := by
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  obtain ⟨hP1, hPj⟩ := psi_hyps ia ib idd hX.le hY hD0 hβ hθ hB hC hθB h1 h2 h3 h4 h5
  have hT1 : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact hX1
  have hTn : ‖X‖ = 1 := hX
  have hT0 : X ≠ 0 := by
    intro e
    rw [e, norm_zero] at hTn
    exact absurd hTn zero_ne_one
  have hTW : X * X⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hU : ∀ w : ℕ → C7, w 0 = X → ‖eval w (unit1 false)‖ = 1 :=
    fun w hw => by
      rw [eval_unit1_false, hw, add_comm]
      exact hX1
  exact phaseA famChk_prod (census_fib census_prod hfib)
    (rep_prod X Y X⁻¹ (Y - X⁻¹) z1 z2 z3 z4 θ a b d (θ * C) (θ ^ 2 * r)) hTW hTn hU ia
        (int_of_cong cf) hO0 hO
    rfl r1 r2 r3 r4 ca cf k1 k2 k3 k4 hD hP1 hPj

/-- **The normal census for the product family.** Let `s` be a scale with `‖nᵢ‖ ≤ ‖s‖ < 1`, let the
residues `(c₁, …, c₄)` of `nᵢ / s` be a normalized direction, and let `Ω` be small. Then the
checked derivation of this direction ends with `T - t₀`, and `T ≡ t₀`. -/
theorem prod_point
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 f0 : ℕ} (hfib : (a0, f0) ∈ prodFibs)
    (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1)
    (hY : ‖Y‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖θ * C - (f0 : C7)‖ < 1)
    {s : C7} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hΩ : ‖Y - X⁻¹‖ < 1)
    (b1 : ‖b - (1 + a * (θ * C))‖ ≤ ‖s‖) (b2 : ‖d - a * (θ * C * (θ * C))‖ ≤ ‖s‖)
    (b3 : ‖2 * a * (θ ^ 2 * r) - 1‖ ≤ ‖s‖) (b4 : ‖θ‖ ≤ ‖s‖) {c1 c2 c3 c4 : ℕ}
    (k1 : ‖(b - (1 + a * (θ * C))) / s - (c1 : C7)‖ < 1)
    (k2 : ‖(d - a * (θ * C * (θ * C))) / s - (c2 : C7)‖ < 1)
    (k3 : ‖(2 * a * (θ ^ 2 * r) - 1) / s - (c3 : C7)‖ < 1)
    (k4 : ‖θ / s - (c4 : C7)‖ < 1) (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD false ((dirG (fibG (famG famProd) a0 f0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 f0 (famDc famProd))))).pt = some t0 ∧ ‖X - (t0 : C7)‖ < 1 := by
  by_cases hle : ‖Y - X⁻¹‖ ≤ ‖s‖
  · have hom : ‖(Y - X⁻¹) / s‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hs0)).mpr hle
    exact prod_dir hfib ia ib idd hX hX1 hY hD hβ hθ hB hC hθB h1 h2 h3 h4 h5 ca cf hs0 hs hom
        (sc_div hs0) (sc_div hs0) (sc_div hs0) (sc_div hs0)
      (sc_div hs0) k1 k2 k3 k4 hdir
  · exfalso
    have hlt : ‖s‖ < ‖Y - X⁻¹‖ := not_le.mp hle
    have hO0 : Y - X⁻¹ ≠ 0 := by
      intro e
      rw [e, norm_zero] at hlt
      exact absurd hlt (not_lt.mpr (norm_nonneg s))
    have q : ∀ x : C7, ‖x‖ ≤ ‖s‖ → ‖x / (Y - X⁻¹)‖ < 1 := by
      intro x hx
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hO0)]
      exact lt_of_le_of_lt hx hlt
    exact prod_phase hfib ia ib idd hX hX1 hY hD hβ hθ hB hC hθB h1 h2 h3 h4 h5 ca cf hO0 hΩ
        (sc_div hO0) (sc_div hO0) (sc_div hO0) (sc_div hO0)
      (q _ b1) (q _ b2) (q _ b3) (q _ b4)

/-- **A direction of the dual-sum family** (`T = X + 1`, `f = v`): `Norm22.normal_dir` in the
    variables of the place. -/
theorem dual_dir
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 f0 : ℕ} (hfib : (a0, f0) ∈ dualFibs)
    (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1)
    (hY : ‖Y‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖θ * C - (f0 : C7)‖ < 1)
    {sc om z1 z2 z3 z4 : C7} (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (hom : ‖om‖ ≤ 1)
    (rO : sc * om = Y - ((X + 1)⁻¹ - 1)) (r1 : sc * z1 = b - (θ * C * (a - 1) - 1))
    (r2 : sc * z2 = d - (1 + θ * C * (θ * C) * (a - 1))) (r3 : sc * z3 = 2 * (a - 1) * (θ ^ 2 *
        r) - 1)
    (r4 : sc * z4 = θ) {c1 c2 c3 c4 : ℕ} (k1 : ‖z1 - (c1 : C7)‖ < 1)
    (k2 : ‖z2 - (c2 : C7)‖ < 1) (k3 : ‖z3 - (c3 : C7)‖ < 1) (k4 : ‖z4 - (c4 : C7)‖ < 1)
    (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD true ((dirG (fibG (famG famDual) a0 f0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 f0 (famDc famDual))))).pt = some t0 ∧ ‖X + 1 - (t0 : C7)‖ < 1 := by
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  obtain ⟨hP1, hPj⟩ := psi_hyps ia ib idd hX.le hY hD0 hβ hθ hB hC hθB h1 h2 h3 h4 h5
  have hT1 : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact hX1
  have hTn : ‖(X + 1)‖ = 1 := hT1
  have hT0 : (X + 1) ≠ 0 := by
    intro e
    rw [e, norm_zero] at hTn
    exact absurd hTn zero_ne_one
  have hTW : (X + 1) * (X + 1)⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hU : ∀ w : ℕ → C7, w 0 = (X + 1) → ‖eval w (unit1 true)‖ = 1 :=
    fun w hw => by
      rw [eval_unit1_true, hw]
      have e : X + 1 - 1 = X := by ring
      rw [e]
      exact hX
  exact normal_dir famChk_dual (census_fib census_dual hfib)
    (rep_dual X Y (X + 1)⁻¹ sc z1 z2 z3 z4 θ a b d (θ * C) (θ ^ 2 * r)) hTW hTn hU ia
        (int_of_cong cf) hsc0 hsc
    hom rO r1 r2 r3 r4 ca cf k1 k2 k3 k4 hD hP1 hPj hdir

/-- **Phase A for the dual-sum family**: the transverse coordinate cannot be larger than all normal
coordinates. -/
theorem dual_phase
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 f0 : ℕ} (hfib : (a0, f0) ∈ dualFibs)
    (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1)
    (hY : ‖Y‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖θ * C - (f0 : C7)‖ < 1)
    (hO0 : Y - ((X + 1)⁻¹ - 1) ≠ 0) (hO : ‖Y - ((X + 1)⁻¹ - 1)‖ < 1) {z1 z2 z3 z4 : C7}
    (r1 : (Y - ((X + 1)⁻¹ - 1)) * z1 = b - (θ * C * (a - 1) - 1))
    (r2 : (Y - ((X + 1)⁻¹ - 1)) * z2 = d - (1 + θ * C * (θ * C) * (a - 1)))
    (r3 : (Y - ((X + 1)⁻¹ - 1)) * z3 = 2 * (a - 1) * (θ ^ 2 * r) - 1)
    (r4 : (Y - ((X + 1)⁻¹ - 1)) * z4 = θ) (k1 : ‖z1‖ < 1) (k2 : ‖z2‖ < 1) (k3 : ‖z3‖ < 1)
    (k4 : ‖z4‖ < 1) : False := by
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  obtain ⟨hP1, hPj⟩ := psi_hyps ia ib idd hX.le hY hD0 hβ hθ hB hC hθB h1 h2 h3 h4 h5
  have hT1 : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact hX1
  have hTn : ‖(X + 1)‖ = 1 := hT1
  have hT0 : (X + 1) ≠ 0 := by
    intro e
    rw [e, norm_zero] at hTn
    exact absurd hTn zero_ne_one
  have hTW : (X + 1) * (X + 1)⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hU : ∀ w : ℕ → C7, w 0 = (X + 1) → ‖eval w (unit1 true)‖ = 1 :=
    fun w hw => by
      rw [eval_unit1_true, hw]
      have e : X + 1 - 1 = X := by ring
      rw [e]
      exact hX
  exact phaseA famChk_dual (census_fib census_dual hfib)
    (rep_dual X Y (X + 1)⁻¹ (Y - ((X + 1)⁻¹ - 1)) z1 z2 z3 z4 θ a b d (θ * C) (θ ^ 2 * r)) hTW
        hTn hU ia (int_of_cong cf) hO0 hO
    rfl r1 r2 r3 r4 ca cf k1 k2 k3 k4 hD hP1 hPj

/-- **The normal census for the dual-sum family.** Let `s` be a scale with `‖nᵢ‖ ≤ ‖s‖ < 1`, let the
residues `(c₁, …, c₄)` of `nᵢ / s` be a normalized direction, and let `Ω` be small. Then the
checked derivation of this direction ends with `T - t₀`, and `T ≡ t₀`. -/
theorem dual_point
    {a b d B C X Y r θ : C7} {β : ℝ} {a0 f0 : ℕ} (hfib : (a0, f0) ∈ dualFibs)
    (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1)
    (hY : ‖Y‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) (hθB : θ * B = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0)
    (h4 : lam a b d B C X Y 4 = 0) (h5 : lam a b d B C X Y 5 = 0)
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖θ * C - (f0 : C7)‖ < 1)
    {s : C7} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hΩ : ‖Y - ((X + 1)⁻¹ - 1)‖ < 1)
    (b1 : ‖b - (θ * C * (a - 1) - 1)‖ ≤ ‖s‖) (b2 : ‖d - (1 + θ * C * (θ * C) * (a - 1))‖ ≤ ‖s‖)
    (b3 : ‖2 * (a - 1) * (θ ^ 2 * r) - 1‖ ≤ ‖s‖) (b4 : ‖θ‖ ≤ ‖s‖) {c1 c2 c3 c4 : ℕ}
    (k1 : ‖(b - (θ * C * (a - 1) - 1)) / s - (c1 : C7)‖ < 1)
    (k2 : ‖(d - (1 + θ * C * (θ * C) * (a - 1))) / s - (c2 : C7)‖ < 1)
    (k3 : ‖(2 * (a - 1) * (θ ^ 2 * r) - 1) / s - (c3 : C7)‖ < 1)
    (k4 : ‖θ / s - (c4 : C7)‖ < 1) (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD true ((dirG (fibG (famG famDual) a0 f0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 f0 (famDc famDual))))).pt = some t0 ∧ ‖X + 1 - (t0 : C7)‖ < 1 := by
  by_cases hle : ‖Y - ((X + 1)⁻¹ - 1)‖ ≤ ‖s‖
  · have hom : ‖(Y - ((X + 1)⁻¹ - 1)) / s‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hs0)).mpr hle
    exact dual_dir hfib ia ib idd hX hX1 hY hD hβ hθ hB hC hθB h1 h2 h3 h4 h5 ca cf hs0 hs hom
        (sc_div hs0) (sc_div hs0) (sc_div hs0) (sc_div hs0)
      (sc_div hs0) k1 k2 k3 k4 hdir
  · exfalso
    have hlt : ‖s‖ < ‖Y - ((X + 1)⁻¹ - 1)‖ := not_le.mp hle
    have hO0 : Y - ((X + 1)⁻¹ - 1) ≠ 0 := by
      intro e
      rw [e, norm_zero] at hlt
      exact absurd hlt (not_lt.mpr (norm_nonneg s))
    have q : ∀ x : C7, ‖x‖ ≤ ‖s‖ → ‖x / (Y - ((X + 1)⁻¹ - 1))‖ < 1 := by
      intro x hx
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hO0)]
      exact lt_of_le_of_lt hx hlt
    exact dual_phase hfib ia ib idd hX hX1 hY hD hβ hθ hB hC hθB h1 h2 h3 h4 h5 ca cf hO0 hΩ
        (sc_div hO0) (sc_div hO0) (sc_div hO0) (sc_div hO0)
      (q _ b1) (q _ b2) (q _ b3) (q _ b4)

end NahmDR.Norm22
