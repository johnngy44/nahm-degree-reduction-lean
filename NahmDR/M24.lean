import NahmDR.M24Data
import NahmDR.Deep22

/-!
# The certificate of Section 24.9

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.9, at a
point `(z, w, t, ε, S, U, V, q)` of the unit polydisc of `ℂ₇`. The matrix is
`a = t(z² + ε)`, `b = 1 + tz`, `d = t`; `X = z + w`, `XY = 1 + tS`, `U = qB`, `V = qC`, and
`Q = w² + (1 + tX)ε + (X + t(z² + ε))S` is `XD/t`.

* `lam_deep`: `24 q² X⁴ D³ λ₁` is the closed form `N4c` in `XD`, `X(d + Y)`, `a + X`, `XY`,
  `U`, `V`, `q` (from `NahmDR.lam_one`), which is the value of the polynomial `N4of U V`
  (`eval_N4of`).
* `M4_val`, `M4b_val`: if `λ₁ = r`, the polynomial `M4 = N4/t²` takes the value
  `24 q² X t r Q³`.
* `case1`: if `U - zV` is a unit and `t, ε, S, q` are smaller than `w⁴`, then `‖M4‖ = ‖w‖⁴`.
* `case2`: for `U = z + η`, `V = 1`, the remainder `Rem2` of
  `M4b - 12 X Q³ - z(-12 z S w⁴ - 24 η w⁵ + 24 q z (z + 1) w⁴)` is smaller than any bound for
  the thirteen products of `specs2`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.FlatExtra

namespace NahmDR.M24

/-! ## The first coefficient in closed form -/

section Alg

variable {F : Type*} [Field F] [CharZero F]

/-- `X⁴ D³ λ₁` in the letters `Dp = XD`, `h = X(d + Y)`, `A = a + X`, `YN = XY`. -/
def Lam (X YN h A Dp b B C : F) : F :=
  -(1 / 8) * (X * X * (1 + X) * (1 + 2 * X) * h * h * Dp)
    + 1 / 4 * (X * X * (1 + X) * h * Dp * Dp)
    - 1 / 12 * (X * X * Dp * Dp * Dp)
    - 1 / 8 * (YN * (X + YN) * (X + 2 * YN) * A * A * Dp)
    + 1 / 4 * (YN * (X + YN) * A * Dp * Dp)
    - 1 / 12 * (YN * Dp * Dp * Dp)
    + 15 / 2 * (X * (X * (1 + X) / 6) * (X * (1 + X) / 6) * h * h * h)
    + 15 / 72 * (YN * YN * (X + YN) * (X + YN) * A * A * A)
    + 1 / 6 * (X * (X * (1 + X) / 6) * YN * (X + YN) * (-9 * (b * h * A) - 6 * (b * b * b * X)))
    + 1 / 2 * (X * (B + X / 2) * (B + X / 2) * h * Dp * Dp)
    + 1 / 8 * ((2 * X * C + YN) * (2 * X * C + YN) * A * Dp * Dp)
    - 1 / 2 * ((B + X / 2) * (2 * X * C + YN) * b * X * Dp * Dp)
    - 3 * (X * (X * (1 + X) / 6) * (B + X / 2) * h * h * Dp)
    + 3 / 2 * (X * (1 + X) / 6 * (2 * X * C + YN) * h * b * X * Dp)
    + 1 / 2 * (YN * (X + YN) * (B + X / 2) * b * A * X * Dp)
    - 1 / 4 * (YN * (X + YN) * (2 * X * C + YN) * A * A * Dp)

/-- `24 q² X⁴ D³ λ₁` in the same letters and `U = qB`, `V = qC`. -/
def N4c (X YN h A Dp b U V q : F) : F :=
  24 * (-(1 / 8) * (q * q * X * X * (1 + X) * (1 + 2 * X) * h * h * Dp)
    + 1 / 4 * (q * q * X * X * (1 + X) * h * Dp * Dp)
    - 1 / 12 * (q * q * X * X * Dp * Dp * Dp)
    - 1 / 8 * (q * q * YN * (X + YN) * (X + 2 * YN) * A * A * Dp)
    + 1 / 4 * (q * q * YN * (X + YN) * A * Dp * Dp)
    - 1 / 12 * (q * q * YN * Dp * Dp * Dp)
    + 15 / 2 * (q * q * X * (1 / 6 * (X * (1 + X))) * (1 / 6 * (X * (1 + X))) * h * h * h)
    + 15 / 72 * (q * q * YN * YN * (X + YN) * (X + YN) * A * A * A)
    + 1 / 6 * (q * q * X * (1 / 6 * (X * (1 + X))) * YN * (X + YN) *
        (-9 * (b * h * A) - 6 * (b * b * b * X)))
    + 1 / 2 * (X * (U + 1 / 2 * (q * X)) * (U + 1 / 2 * (q * X)) * h * Dp * Dp)
    + 1 / 8 * ((2 * (X * V) + q * YN) * (2 * (X * V) + q * YN) * A * Dp * Dp)
    - 1 / 2 * ((U + 1 / 2 * (q * X)) * (2 * (X * V) + q * YN) * b * X * Dp * Dp)
    - 3 * (q * X * (1 / 6 * (X * (1 + X))) * (U + 1 / 2 * (q * X)) * h * h * Dp)
    + 3 / 2 * (q * (1 / 6 * (X * (1 + X))) * (2 * (X * V) + q * YN) * h * b * X * Dp)
    + 1 / 2 * (q * YN * (X + YN) * (U + 1 / 2 * (q * X)) * b * A * X * Dp)
    - 1 / 4 * (q * YN * (X + YN) * (2 * (X * V) + q * YN) * A * A * Dp))

set_option maxHeartbeats 1600000 in
/-- The closed form of `λ₁` with the denominators `X` and `XD` cleared. -/
theorem lamOne_Lam (X YN h A Dp b B C : F) (hX : X ≠ 0) (hD : Dp ≠ 0) :
    X * Dp ^ 3 * lamOneFormula (h / Dp) (-(b * X) / Dp) (A * X / Dp) B C X (YN / X) =
      Lam X YN h A Dp b B C := by
  simp only [lamOneFormula, Lam]
  field_simp
  ring

set_option maxHeartbeats 1600000 in
/-- The shifts `B = U/q`, `C = V/q`. -/
theorem Lam_N4c (X YN h A Dp b U V q : F) (hq : q ≠ 0) :
    24 * q ^ 2 * Lam X YN h A Dp b (U / q) (V / q) = N4c X YN h A Dp b U V q := by
  simp only [Lam, N4c]
  field_simp

/-- **`24 q² X⁴ D³ λ₁` in closed form.** -/
theorem lam_deep {a b d B C X Y YN h A Dp U V q : F} (hX : X ≠ 0)
    (hD : hessDet a b d X Y ≠ 0) (hq : q ≠ 0) (hY : X * Y = YN) (hh : h = d * X + YN)
    (hA : A = a + X) (hDp : Dp = X * hessDet a b d X Y) (hU : U = q * B) (hV : V = q * C) :
    24 * q ^ 2 * X ^ 4 * hessDet a b d X Y ^ 3 * lam a b d B C X Y 1 =
      N4c X YN h A Dp b U V q := by
  have hXD : X * hessDet a b d X Y ≠ 0 := mul_ne_zero hX hD
  have hDp0 : Dp ≠ 0 := by
    rw [hDp]
    exact hXD
  have e11 : (d + Y) / hessDet a b d X Y = h / Dp := by
    rw [hh, hDp, ← hY, div_eq_div_iff hD hXD]
    ring
  have e12 : -b / hessDet a b d X Y = -(b * X) / Dp := by
    rw [hDp, div_eq_div_iff hD hXD]
    ring
  have e22 : (a + X) / hessDet a b d X Y = A * X / Dp := by
    rw [hA, hDp, div_eq_div_iff hD hXD]
    ring
  have eB : U / q = B := by
    rw [hU]
    exact mul_div_cancel_left₀ B hq
  have eC : V / q = C := by
    rw [hV]
    exact mul_div_cancel_left₀ C hq
  have eY : YN / X = Y := by
    rw [← hY]
    exact mul_div_cancel_left₀ Y hX
  have hlam : lam a b d B C X Y 1 =
      lamOneFormula (h / Dp) (-(b * X) / Dp) (A * X / Dp) (U / q) (V / q) X (YN / X) := by
    rw [lam_one, e11, e12, e22, eB, eC, eY]
  have e3 : X ^ 4 * hessDet a b d X Y ^ 3 = X * Dp ^ 3 := by
    rw [hDp]
    ring
  have k1 := lamOne_Lam X YN h A Dp b (U / q) (V / q) hX hDp0
  have k2 := Lam_N4c X YN h A Dp b U V q hq
  rw [← k2, ← k1, ← hlam]
  linear_combination (24 * q ^ 2 * lam a b d B C X Y 1) * e3

end Alg

/-! ## Evaluation of the polynomials -/

section Eval

variable {w : ℕ → C7}

theorem eval_c8 (c : ℚ) : eval w (c8 c) = (c : C7) := by
  rw [c8, eval_const, algebraMap_F]

theorem eval_prodL_nil : eval w (prodL []) = 1 := by
  rw [prodL, eval_c8, Rat.cast_one]

theorem eval_prodL_cons (p : QPoly) (ps : List QPoly) :
    eval w (prodL (p :: ps)) = eval w p * eval w (prodL ps) := by
  rw [prodL, eval_mul]

theorem eval_sumL_nil : eval w (sumL []) = 0 := by
  rw [sumL, eval_nil]

theorem eval_sumL_cons (p : QPoly) (ps : List QPoly) :
    eval w (sumL (p :: ps)) = eval w p + eval w (sumL ps) := by
  rw [sumL, eval_add]

set_option maxHeartbeats 1600000 in
/-- The value of `N4of U V`. -/
theorem eval_N4of (Up Vp : QPoly) :
    eval w (N4of Up Vp) = N4c (eval w XP) (eval w YP) (eval w hP) (eval w AP) (eval w DP)
      (eval w bP) (eval w Up) (eval w Vp) (w 7) := by
  simp only [N4of, eval_smul, eval_sumL_cons, eval_sumL_nil, eval_prodL_cons, eval_prodL_nil,
    eval_add, eval_sub, eval_mul, eval_c8, qP, eval_var, algebraMap_F, N4c]
  push_cast
  ring

/-- `N4 = t² M4`. -/
theorem eval_M4 (w : ℕ → C7) : eval w N4 = w 2 ^ 2 * eval w M4 := by
  have h := chk1_ok
  simp only [chk1, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := h
  rw [Deep22.eval_lowerV w 2 N4 h1, Deep22.eval_lowerV w 2 (Deep22.lowerV 2 N4) h2, M4]
  ring

/-- `N4b = t² M4b`. -/
theorem eval_M4b (w : ℕ → C7) : eval w N4b = w 2 ^ 2 * eval w M4b := by
  have h := chk2_ok
  simp only [chk2, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := h
  rw [Deep22.eval_lowerV w 2 N4b h1, Deep22.eval_lowerV w 2 (Deep22.lowerV 2 N4b) h2, M4b]
  ring

end Eval

/-! ## Terms that contain a product of two powers -/

/-- A term that contains `xᵢᵃ xⱼᵇ`. -/
theorem mon_le_two {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) (m : Mon) {i j : ℕ} (hij : i ≠ j)
    {a b : ℕ} (ha : a ≤ m.getD i 0) (hb : b ≤ m.getD j 0) :
    ‖evalMon w m‖ ≤ ‖w i‖ ^ a * ‖w j‖ ^ b := by
  have e1 := Univ.evalMon_extract w m i
  have e2 := Univ.evalMon_extract w (m.set i 0) j
  rw [Univ.getD_set_ne m i j 0 (Ne.symm hij)] at e2
  rw [e1, e2, norm_mul, norm_mul, norm_pow, norm_pow]
  have h1 : ‖w i‖ ^ m.getD i 0 ≤ ‖w i‖ ^ a :=
    pow_le_pow_of_le_one (norm_nonneg _) (hw i) ha
  have h2 : ‖w j‖ ^ m.getD j 0 ≤ ‖w j‖ ^ b :=
    pow_le_pow_of_le_one (norm_nonneg _) (hw j) hb
  have h3 : ‖evalMon w ((m.set i 0).set j 0)‖ ≤ 1 := Univ.norm_evalMonAux_le_one hw _ 0
  have h4 : ‖w j‖ ^ m.getD j 0 * ‖evalMon w ((m.set i 0).set j 0)‖ ≤ ‖w j‖ ^ b :=
    (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) h3).trans h2
  exact mul_le_mul h1 h4 (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
    (pow_nonneg (norm_nonneg _) _)

theorem mon_lt {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) {Λ : ℝ} {specs : List (ℕ × ℕ × ℕ × ℕ)}
    (hs : ∀ s ∈ specs, s.1 ≠ s.2.2.1 ∧ ‖w s.1‖ ^ s.2.1 * ‖w s.2.2.1‖ ^ s.2.2.2 < Λ)
    {m : Mon} (hm : okS specs m = true) : ‖evalMon w m‖ < Λ := by
  have h2 : (specs.any fun s =>
      decide (s.2.1 ≤ m.getD s.1 0) && decide (s.2.2.2 ≤ m.getD s.2.2.1 0)) = true := hm
  rw [List.any_eq_true] at h2
  obtain ⟨s, hsm, h3'⟩ := h2
  have h3 : (decide (s.2.1 ≤ m.getD s.1 0) && decide (s.2.2.2 ≤ m.getD s.2.2.1 0)) = true :=
    h3'
  rw [Bool.and_eq_true] at h3
  obtain ⟨hne, hlt⟩ := hs s hsm
  exact lt_of_le_of_lt
    (mon_le_two hw m hne (of_decide_eq_true h3.1) (of_decide_eq_true h3.2)) hlt

theorem norm_eval_lt_of_terms {w : ℕ → C7} {M : ℝ} (hM : 0 < M) :
    ∀ p : QPoly, (∀ t ∈ p, ‖algebraMap ℚ C7 t.2‖ * ‖evalMon w t.1‖ < M) → ‖eval w p‖ < M
  | [], _ => by
    rw [eval_nil, norm_zero]
    exact hM
  | (m, c) :: p, h => by
    rw [eval_cons]
    refine nlt_add ?_
      (norm_eval_lt_of_terms hM p fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [norm_mul]
    exact h (m, c) (by simp)

/-- **A `7`-integral polynomial all of whose terms contain a small product is small.** -/
theorem rem_lt {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) {Λ : ℝ} (hΛ : 0 < Λ)
    {specs : List (ℕ × ℕ × ℕ × ℕ)} {p : QPoly} (hint : Deriv7.intOK p = true)
    (hall : allS specs p = true)
    (hs : ∀ s ∈ specs, s.1 ≠ s.2.2.1 ∧ ‖w s.1‖ ^ s.2.1 * ‖w s.2.2.1‖ ^ s.2.2.2 < Λ) :
    ‖eval w p‖ < Λ := by
  refine norm_eval_lt_of_terms hΛ p fun t ht => ?_
  have h1 : decide (¬ 7 ∣ t.2.den) = true := List.all_eq_true.mp hint t ht
  have hc := UTop.norm_coeff_le (of_decide_eq_true h1)
  have h2 : okS specs t.1 = true := List.all_eq_true.mp hall t ht
  have hm := mon_lt hw hs h2
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hc) hm

/-! ## The point -/

/-- The point `(z, w, t, ε, S, U, V, q)`. -/
def pt (z wv t ε S U V q : C7) : ℕ → C7 := fun i =>
  if i = 0 then z else if i = 1 then wv else if i = 2 then t else if i = 3 then ε else
    if i = 4 then S else if i = 5 then U else if i = 6 then V else if i = 7 then q else 0

section Pt

variable (z wv t ε S U V q : C7)

theorem pt_0 : pt z wv t ε S U V q 0 = z := by simp [pt]

theorem pt_1 : pt z wv t ε S U V q 1 = wv := by simp [pt]

theorem pt_2 : pt z wv t ε S U V q 2 = t := by simp [pt]

theorem pt_3 : pt z wv t ε S U V q 3 = ε := by simp [pt]

theorem pt_4 : pt z wv t ε S U V q 4 = S := by simp [pt]

theorem pt_5 : pt z wv t ε S U V q 5 = U := by simp [pt]

theorem pt_6 : pt z wv t ε S U V q 6 = V := by simp [pt]

theorem pt_7 : pt z wv t ε S U V q 7 = q := by simp [pt]

theorem eval_XP : eval (pt z wv t ε S U V q) XP = wv + z := by
  simp only [XP, wP, zP, eval_add, eval_var, pt_0, pt_1]

theorem eval_YP : eval (pt z wv t ε S U V q) YP = 1 + t * S := by
  simp only [YP, tP, SP, eval_add, eval_mul, eval_c8, eval_var, pt_2, pt_4, Rat.cast_one] <;>
    push_cast <;> ring

theorem eval_bP : eval (pt z wv t ε S U V q) bP = 1 + t * z := by
  simp only [bP, tP, zP, eval_add, eval_mul, eval_c8, eval_var, pt_0, pt_2, Rat.cast_one] <;>
    push_cast <;> ring

theorem eval_hP : eval (pt z wv t ε S U V q) hP = t * (wv + z) + (1 + t * S) := by
  simp only [hP, tP, eval_add, eval_mul, eval_var, pt_2, eval_XP, eval_YP]

theorem eval_AP : eval (pt z wv t ε S U V q) AP = t * (z * z + ε) + (wv + z) := by
  simp only [AP, tP, zP, eP, eval_add, eval_mul, eval_var, pt_0, pt_2, pt_3, eval_XP]

theorem eval_DP : eval (pt z wv t ε S U V q) DP =
    (t * (z * z + ε) + (wv + z)) * (t * (wv + z) + (1 + t * S)) -
      (1 + t * z) * (1 + t * z) * (wv + z) := by
  simp only [DP, eval_sub, eval_mul, eval_AP, eval_hP, eval_bP, eval_XP]

theorem eval_QP : eval (pt z wv t ε S U V q) QP =
    wv * wv + (1 + t * (wv + z)) * ε + (wv + z + t * (z * z + ε)) * S := by
  simp only [QP, wP, tP, eP, zP, SP, eval_add, eval_mul, eval_c8, eval_var, pt_0, pt_1, pt_2,
    pt_3, pt_4, eval_XP, Rat.cast_one] <;> push_cast <;> ring

theorem eval_N4_pt : eval (pt z wv t ε S U V q) N4 =
    N4c (wv + z) (1 + t * S) (t * (wv + z) + (1 + t * S)) (t * (z * z + ε) + (wv + z))
      ((t * (z * z + ε) + (wv + z)) * (t * (wv + z) + (1 + t * S)) -
        (1 + t * z) * (1 + t * z) * (wv + z)) (1 + t * z) U V q := by
  simp only [N4, eval_N4of, eval_XP, eval_YP, eval_hP, eval_AP, eval_DP, eval_bP, UP, VP,
    eval_var, pt_5, pt_6, pt_7]

/-- In case 2 the variable `x₅` is `η` and `U = z + η`, `V = 1`. -/
theorem eval_N4b_pt : eval (pt z wv t ε S U V q) N4b =
    N4c (wv + z) (1 + t * S) (t * (wv + z) + (1 + t * S)) (t * (z * z + ε) + (wv + z))
      ((t * (z * z + ε) + (wv + z)) * (t * (wv + z) + (1 + t * S)) -
        (1 + t * z) * (1 + t * z) * (wv + z)) (1 + t * z) (z + U) 1 q := by
  simp only [N4b, eval_N4of, eval_XP, eval_YP, eval_hP, eval_AP, eval_DP, eval_bP, eval_add,
    eval_c8, zP, UP, eval_var, pt_0, pt_5, pt_7, Rat.cast_one] <;> push_cast <;> ring

end Pt

theorem pt_le {z wv t ε S U V q : C7} (hz : ‖z‖ ≤ 1) (hw : ‖wv‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (hε : ‖ε‖ ≤ 1) (hS : ‖S‖ ≤ 1) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    ∀ i, ‖pt z wv t ε S U V q i‖ ≤ 1 := by
  intro i
  rcases Nat.lt_or_ge i 8 with hi | hi
  · interval_cases i <;> simp [pt, hz, hw, ht, hε, hS, hU, hV, hq]
  · have k0 : i ≠ 0 := by omega
    have k1 : i ≠ 1 := by omega
    have k2 : i ≠ 2 := by omega
    have k3 : i ≠ 3 := by omega
    have k4 : i ≠ 4 := by omega
    have k5 : i ≠ 5 := by omega
    have k6 : i ≠ 6 := by omega
    have k7 : i ≠ 7 := by omega
    simp [pt, k0, k1, k2, k3, k4, k5, k6, k7]

/-! ## The value of `M4` -/

/-- On the chart, the closed form is `t² · 24 q² X t r Q³`. -/
theorem N4c_chart {z wv t ε S U V q B C Y r : C7} (hq : q ≠ 0) (hX : wv + z ≠ 0)
    (hY : (wv + z) * Y = 1 + t * S)
    (hD : hessDet (t * (z ^ 2 + ε)) (1 + t * z) t (wv + z) Y ≠ 0) (hU : U = q * B)
    (hV : V = q * C) (hlam : lam (t * (z ^ 2 + ε)) (1 + t * z) t B C (wv + z) Y 1 = r) :
    N4c (wv + z) (1 + t * S) (t * (wv + z) + (1 + t * S)) (t * (z * z + ε) + (wv + z))
      ((t * (z * z + ε) + (wv + z)) * (t * (wv + z) + (1 + t * S)) -
        (1 + t * z) * (1 + t * z) * (wv + z)) (1 + t * z) U V q =
      t ^ 2 * (24 * q ^ 2 * (wv + z) * t * r *
        (wv * wv + (1 + t * (wv + z)) * ε + (wv + z + t * (z * z + ε)) * S) ^ 3) := by
  have eDp : (t * (z * z + ε) + (wv + z)) * (t * (wv + z) + (1 + t * S)) -
      (1 + t * z) * (1 + t * z) * (wv + z) =
      (wv + z) * hessDet (t * (z ^ 2 + ε)) (1 + t * z) t (wv + z) Y := by
    rw [hessDet]
    linear_combination (-(t * (z ^ 2 + ε) + (wv + z))) * hY
  have eA : t * (z * z + ε) + (wv + z) = t * (z ^ 2 + ε) + (wv + z) := by ring
  have k := lam_deep (B := B) (C := C) hX hD hq hY rfl eA eDp hU hV
  have eXD : (wv + z) * hessDet (t * (z ^ 2 + ε)) (1 + t * z) t (wv + z) Y =
      t * (wv * wv + (1 + t * (wv + z)) * ε + (wv + z + t * (z * z + ε)) * S) := by
    rw [hessDet]
    linear_combination (t * (z ^ 2 + ε) + (wv + z)) * hY
  rw [← k, hlam]
  linear_combination (24 * q ^ 2 * (wv + z) * r *
    (((wv + z) * hessDet (t * (z ^ 2 + ε)) (1 + t * z) t (wv + z) Y) ^ 2 +
      (wv + z) * hessDet (t * (z ^ 2 + ε)) (1 + t * z) t (wv + z) Y *
        (t * (wv * wv + (1 + t * (wv + z)) * ε + (wv + z + t * (z * z + ε)) * S)) +
      (t * (wv * wv + (1 + t * (wv + z)) * ε + (wv + z + t * (z * z + ε)) * S)) ^ 2)) * eXD

/-- **The value of `M4`**: `24 q² X t r Q³`. -/
theorem M4_val {z wv t ε S U V q B C Y r : C7} (ht : t ≠ 0) (hq : q ≠ 0) (hX : wv + z ≠ 0)
    (hY : (wv + z) * Y = 1 + t * S)
    (hD : hessDet (t * (z ^ 2 + ε)) (1 + t * z) t (wv + z) Y ≠ 0) (hU : U = q * B)
    (hV : V = q * C) (hlam : lam (t * (z ^ 2 + ε)) (1 + t * z) t B C (wv + z) Y 1 = r) :
    eval (pt z wv t ε S U V q) M4 = 24 * q ^ 2 * (wv + z) * t * r *
      (wv * wv + (1 + t * (wv + z)) * ε + (wv + z + t * (z * z + ε)) * S) ^ 3 := by
  have h1 := eval_M4 (pt z wv t ε S U V q)
  rw [pt_2, eval_N4_pt, N4c_chart hq hX hY hD hU hV hlam] at h1
  exact (mul_left_cancel₀ (pow_ne_zero 2 ht) h1).symm

/-- **The value of `M4b`** (`U = z + η`, `V = 1`): `24 q² X t r Q³`. -/
theorem M4b_val {z wv t ε S η V q B C Y r : C7} (ht : t ≠ 0) (hq : q ≠ 0) (hX : wv + z ≠ 0)
    (hY : (wv + z) * Y = 1 + t * S)
    (hD : hessDet (t * (z ^ 2 + ε)) (1 + t * z) t (wv + z) Y ≠ 0) (hU : z + η = q * B)
    (hV : 1 = q * C) (hlam : lam (t * (z ^ 2 + ε)) (1 + t * z) t B C (wv + z) Y 1 = r) :
    eval (pt z wv t ε S η V q) M4b = 24 * q ^ 2 * (wv + z) * t * r *
      (wv * wv + (1 + t * (wv + z)) * ε + (wv + z + t * (z * z + ε)) * S) ^ 3 := by
  have h1 := eval_M4b (pt z wv t ε S η V q)
  rw [pt_2, eval_N4b_pt, N4c_chart hq hX hY hD hU hV hlam] at h1
  exact (mul_left_cancel₀ (pow_ne_zero 2 ht) h1).symm

/-! ## Case 1 -/

/-- **Case 1.** If `U - zV` is a unit and `t, ε, S, q` are smaller than `w⁴`, then
`‖M4‖ = ‖w‖⁴`. -/
theorem case1 {z wv t ε S U V q : C7} (hz : ‖z‖ = 1) (hw0 : wv ≠ 0) (hw1 : ‖wv‖ < 1)
    (ht : ‖t‖ < ‖wv‖ ^ 4) (hε : ‖ε‖ < ‖wv‖ ^ 4) (hS : ‖S‖ < ‖wv‖ ^ 4) (hq : ‖q‖ < ‖wv‖ ^ 4)
    (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hUV : ‖U - z * V‖ = 1) :
    ‖eval (pt z wv t ε S U V q) M4‖ = ‖wv‖ ^ 4 := by
  have hwpos : 0 < ‖wv‖ := norm_pos_iff.mpr hw0
  have hw4 : ‖wv‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw1.le
  have hw4pos : 0 < ‖wv‖ ^ 4 := pow_pos hwpos 4
  have hw5 : ‖wv‖ ^ 5 < ‖wv‖ ^ 4 := pow_lt_pow_right_of_lt_one₀ hwpos hw1 (by norm_num)
  have hle : ∀ i, ‖pt z wv t ε S U V q i‖ ≤ 1 :=
    pt_le hz.le hw1.le (ht.le.trans hw4) (hε.le.trans hw4) (hS.le.trans hw4) hU hV
      (hq.le.trans hw4)
  have h := chk1_ok
  simp only [chk1, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, -⟩, hint⟩, hall⟩ := h
  -- the remainder
  have hR : ‖eval (pt z wv t ε S U V q) Rem1‖ < ‖wv‖ ^ 4 := by
    refine rem_lt hle hw4pos hint hall ?_
    intro s hs
    simp only [specs1, List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      show ‖pt z wv t ε S U V q 1‖ ^ 5 * ‖pt z wv t ε S U V q 0‖ ^ 0 < ‖wv‖ ^ 4
      rw [pow_zero, mul_one, pt_1]
      exact hw5
    · refine ⟨by decide, ?_⟩
      show ‖pt z wv t ε S U V q 2‖ ^ 1 * ‖pt z wv t ε S U V q 0‖ ^ 0 < ‖wv‖ ^ 4
      rw [pow_zero, mul_one, pow_one, pt_2]
      exact ht
    · refine ⟨by decide, ?_⟩
      show ‖pt z wv t ε S U V q 3‖ ^ 1 * ‖pt z wv t ε S U V q 0‖ ^ 0 < ‖wv‖ ^ 4
      rw [pow_zero, mul_one, pow_one, pt_3]
      exact hε
    · refine ⟨by decide, ?_⟩
      show ‖pt z wv t ε S U V q 4‖ ^ 1 * ‖pt z wv t ε S U V q 0‖ ^ 0 < ‖wv‖ ^ 4
      rw [pow_zero, mul_one, pow_one, pt_4]
      exact hS
    · refine ⟨by decide, ?_⟩
      show ‖pt z wv t ε S U V q 7‖ ^ 1 * ‖pt z wv t ε S U V q 0‖ ^ 0 < ‖wv‖ ^ 4
      rw [pow_zero, mul_one, pow_one, pt_7]
      exact hq
  -- the leading term
  have eL : eval (pt z wv t ε S U V q) Lead1 = 12 * (z * (U - z * V) ^ 2 * wv ^ 4) := by
    simp only [Lead1, eval_smul, eval_prodL_cons, eval_prodL_nil, eval_sub, eval_mul, eval_pow,
      zP, UP, VP, wP, eval_var, algebraMap_F, pt_0, pt_1, pt_5, pt_6]
    push_cast
    ring
  have nL : ‖eval (pt z wv t ε S U V q) Lead1‖ = ‖wv‖ ^ 4 := by
    rw [eL, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, C7.norm_twelve, hz, hUV]
    ring
  have eM : eval (pt z wv t ε S U V q) M4 =
      eval (pt z wv t ε S U V q) Lead1 + eval (pt z wv t ε S U V q) Rem1 := by
    rw [Rem1, eval_sub]
    ring
  have hlt : ‖eval (pt z wv t ε S U V q) Rem1‖ < ‖eval (pt z wv t ε S U V q) Lead1‖ := by
    rw [nL]
    exact hR
  rw [eM, nadd_of_lt hlt, nL]

/-! ## Case 2 -/

/-- **Case 2.** The remainder is smaller than any bound for the thirteen products. -/
theorem case2 {z wv t ε S η V q : C7} {Λ : ℝ} (hz : ‖z‖ ≤ 1) (hw : ‖wv‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (hε : ‖ε‖ ≤ 1) (hS : ‖S‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hΛ : 0 < Λ)
    (b1 : ‖ε‖ < Λ) (b2 : ‖S‖ ^ 2 < Λ) (b3 : ‖S‖ * ‖t‖ < Λ) (b4 : ‖S‖ * ‖η‖ < Λ)
    (b5 : ‖S‖ * ‖q‖ < Λ) (b6 : ‖S‖ * ‖wv‖ ^ 5 < Λ) (b7 : ‖η‖ ^ 2 < Λ) (b8 : ‖η‖ * ‖t‖ < Λ)
    (b9 : ‖η‖ * ‖q‖ < Λ) (b10 : ‖η‖ * ‖wv‖ ^ 6 < Λ) (b11 : ‖q‖ ^ 2 < Λ) (b12 : ‖q‖ * ‖t‖ < Λ)
    (b13 : ‖q‖ * ‖wv‖ ^ 5 < Λ) : ‖eval (pt z wv t ε S η V q) Rem2‖ < Λ := by
  have hle : ∀ i, ‖pt z wv t ε S η V q i‖ ≤ 1 := pt_le hz hw ht hε hS hη hV hq
  have h := chk2_ok
  simp only [chk2, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, -⟩, hint⟩, hall⟩ := h
  refine rem_lt hle hΛ hint hall ?_
  intro s hs
  simp only [specs2, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, ?_⟩
    show ‖pt z wv t ε S η V q 3‖ ^ 1 * ‖pt z wv t ε S η V q 0‖ ^ 0 < Λ
    rw [pow_zero, mul_one, pow_one, pt_3]
    exact b1
  · refine ⟨by decide, ?_⟩
    show ‖pt z wv t ε S η V q 4‖ ^ 2 * ‖pt z wv t ε S η V q 0‖ ^ 0 < Λ
    rw [pow_zero, mul_one, pt_4]
    exact b2
  · refine ⟨by decide, ?_⟩
    show ‖pt z wv t ε S η V q 4‖ ^ 1 * ‖pt z wv t ε S η V q 2‖ ^ 1 < Λ
    rw [pt_4, pt_2, pow_one, pow_one]
    exact b3
  · refine ⟨by decide, ?_⟩
    show ‖pt z wv t ε S η V q 4‖ ^ 1 * ‖pt z wv t ε S η V q 5‖ ^ 1 < Λ
    rw [pt_4, pt_5, pow_one, pow_one]
    exact b4
  · refine ⟨by decide, ?_⟩
    show ‖pt z wv t ε S η V q 4‖ ^ 1 * ‖pt z wv t ε S η V q 7‖ ^ 1 < Λ
    rw [pt_4, pt_7, pow_one, pow_one]
    exact b5
  · refine ⟨by decide, ?_⟩
    show ‖pt z wv t ε S η V q 4‖ ^ 1 * ‖pt z wv t ε S η V q 1‖ ^ 5 < Λ
    rw [pt_4, pt_1, pow_one]
    exact b6
  · refine ⟨by decide, ?_⟩
    show ‖pt z wv t ε S η V q 5‖ ^ 2 * ‖pt z wv t ε S η V q 0‖ ^ 0 < Λ
    rw [pow_zero, mul_one, pt_5]
    exact b7
  · refine ⟨by decide, ?_⟩
    show ‖pt z wv t ε S η V q 5‖ ^ 1 * ‖pt z wv t ε S η V q 2‖ ^ 1 < Λ
    rw [pt_5, pt_2, pow_one, pow_one]
    exact b8
  · refine ⟨by decide, ?_⟩
    show ‖pt z wv t ε S η V q 5‖ ^ 1 * ‖pt z wv t ε S η V q 7‖ ^ 1 < Λ
    rw [pt_5, pt_7, pow_one, pow_one]
    exact b9
  · refine ⟨by decide, ?_⟩
    show ‖pt z wv t ε S η V q 5‖ ^ 1 * ‖pt z wv t ε S η V q 1‖ ^ 6 < Λ
    rw [pt_5, pt_1, pow_one]
    exact b10
  · refine ⟨by decide, ?_⟩
    show ‖pt z wv t ε S η V q 7‖ ^ 2 * ‖pt z wv t ε S η V q 0‖ ^ 0 < Λ
    rw [pow_zero, mul_one, pt_7]
    exact b11
  · refine ⟨by decide, ?_⟩
    show ‖pt z wv t ε S η V q 7‖ ^ 1 * ‖pt z wv t ε S η V q 2‖ ^ 1 < Λ
    rw [pt_7, pt_2, pow_one, pow_one]
    exact b12
  · refine ⟨by decide, ?_⟩
    show ‖pt z wv t ε S η V q 7‖ ^ 1 * ‖pt z wv t ε S η V q 1‖ ^ 5 < Λ
    rw [pt_7, pt_1, pow_one]
    exact b13

/-- The decomposition of case 2: `M4b - 12 X Q³ = z(…) + Rem2`. -/
theorem eval_split2 (z wv t ε S η V q : C7) :
    eval (pt z wv t ε S η V q) M4b -
        12 * ((wv + z) *
          (wv * wv + (1 + t * (wv + z)) * ε + (wv + z + t * (z * z + ε)) * S) ^ 3) =
      -12 * (z ^ 2 * S * wv ^ 4) + 24 * (z ^ 2 * (z + 1) * q * wv ^ 4) +
        -24 * (z * η * wv ^ 5) + eval (pt z wv t ε S η V q) Rem2 := by
  have eQ : eval (pt z wv t ε S η V q) QQ = 12 * ((wv + z) *
      (wv * wv + (1 + t * (wv + z)) * ε + (wv + z + t * (z * z + ε)) * S) ^ 3) := by
    simp only [QQ, eval_smul, eval_prodL_cons, eval_prodL_nil, eval_XP, eval_QP, algebraMap_F]
    push_cast
    ring
  have eL : eval (pt z wv t ε S η V q) Lead2 =
      -12 * (z ^ 2 * S * wv ^ 4) + 24 * (z ^ 2 * (z + 1) * q * wv ^ 4) +
        -24 * (z * η * wv ^ 5) := by
    simp only [Lead2, eval_smul, eval_sumL_cons, eval_sumL_nil, eval_prodL_cons, eval_prodL_nil,
      eval_add, eval_pow, eval_c8, zP, SP, UP, qP, wP, eval_var, algebraMap_F, pt_0, pt_1, pt_4,
      pt_5, pt_7]
    push_cast
    ring
  have eR : eval (pt z wv t ε S η V q) Rem2 =
      eval (pt z wv t ε S η V q) M4b - eval (pt z wv t ε S η V q) QQ -
        eval (pt z wv t ε S η V q) Lead2 := by
    rw [Rem2, eval_sub, eval_sub]
  rw [eR, eQ, eL]
  ring

end NahmDR.M24
