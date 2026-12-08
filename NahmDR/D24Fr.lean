import NahmDR.D24J2

/-!
# `f_r ≠ 0` (Lemma 4.11(d))

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4, Lemma 4.11. For rational `a, b, d, B, C, r` with `a > 0` and `ad - b² > 0`, the
polynomial `f_r = R₁ - r D³ ∈ ℚ[X, Y]` is nonzero unless `b = 0` and `a = d = 1`.

* **On the determinant conic** (Lemma 4.11(b)). For `κ ≠ 0` the point `X = -a - κ b`,
  `Y = -d - b/κ` has `D = 0`, and `κ³ R₁ = -(5/24) b³ Q̂(κ)²` with
  `Q̂(κ) = d(d - 1)κ³ + b(2d - 1 + b)κ² + b(2a - 1 + b)κ + a(a - 1)`. This is checked for
  `κ = 1, -1, 2, -2` as an identity of polynomials in `a, b, d, B, C`, by substituting into the
  polynomial `R₁` of `Div14` (one compiled run, `conicChk_ok`). If `f_r = 0` and `b ≠ 0`, the
  cubic `Q̂` has four roots, so it vanishes identically: `a = d = 1` and `b(1 + b) = 0`, which
  contradicts `ad - b² > 0`.
* **On two lines for `b = 0`** (Lemma 4.11(c) and its exchange). `R₁(-a, Y) = (5/24) a²(a - 1)²(d + Y)³`
  and `R₁(X, -d) = (5/24) d²(d - 1)²(a + X)³`, where `D = 0`. If `f_r = 0` then `a = d = 1`.

`exists_component` then gives an irreducible factor of `f_r` through the Nahm point.
-/

noncomputable section

namespace NahmDR.D24

open MvPolynomial

/-! ## Rational points -/

theorem dpt30 (a b d B C X Y : ℚ) : Div14.pt a b d B C X Y 30 = a := by simp [Div14.pt]

theorem dpt31 (a b d B C X Y : ℚ) : Div14.pt a b d B C X Y 31 = b := by simp [Div14.pt]

theorem dpt32 (a b d B C X Y : ℚ) : Div14.pt a b d B C X Y 32 = d := by simp [Div14.pt]

theorem dpt35 (a b d B C X Y : ℚ) : Div14.pt a b d B C X Y 35 = X := by simp [Div14.pt]

theorem dpt36 (a b d B C X Y : ℚ) : Div14.pt a b d B C X Y 36 = Y := by simp [Div14.pt]

theorem aeval_comp_vXY_rat (a b d B C X₀ Y₀ : ℚ) :
    (aeval ![X₀, Y₀] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ) ∘ vXY a b d B C =
      Div14.pt a b d B C X₀ Y₀ := by
  funext i
  simp only [Function.comp_apply, vXY, Div14.pt]
  split_ifs <;> simp

theorem aeval_eval_vXY_rat (a b d B C X₀ Y₀ : ℚ) (q : QPoly) :
    aeval ![X₀, Y₀] (QPoly.eval (vXY a b d B C) q) = QPoly.eval (Div14.pt a b d B C X₀ Y₀) q := by
  rw [eval_algHom, aeval_comp_vXY_rat]

theorem eval_Dq_rat (a b d B C X Y : ℚ) :
    QPoly.eval (Div14.pt a b d B C X Y) Div14.Dq = (a + X) * (d + Y) - b * b := by
  simp only [Div14.Dq, QPoly.eval_sub, QPoly.eval_mul, QPoly.eval_add, QPoly.eval_var, dpt30,
    dpt31, dpt32, dpt35, dpt36]

/-- `f_r` at a rational point. -/
theorem aeval_fr_rat (a b d B C r X₀ Y₀ : ℚ) : aeval ![X₀, Y₀] (fr a b d B C r) =
    QPoly.eval (Div14.pt a b d B C X₀ Y₀) Div14.R1 - r * ((a + X₀) * (d + Y₀) - b * b) ^ 3 := by
  simp only [fr, map_sub, map_mul, map_pow, R1xy, Dxy, aeval_eval_vXY_rat, eval_Dq_rat, aeval_C,
    Algebra.algebraMap_self_apply]

/-- Substituting for a variable its own value does not change the value. -/
theorem eval_substVar_same (v : ℕ → ℚ) (i : ℕ) (s p : QPoly) (h : QPoly.eval v s = v i) :
    QPoly.eval v (Univ.substVar i s p) = QPoly.eval v p := by
  rw [Univ.eval_substVar, h, Function.update_eq_self]

/-! ## `R₁` on the determinant conic -/

/-- `Q̂(κ) = d(d - 1)κ³ + b(2d - 1 + b)κ² + b(2a - 1 + b)κ + a(a - 1)`. -/
def qhat (a b d κ : ℚ) : ℚ :=
  d * (d - 1) * κ ^ 3 + b * (2 * d - 1 + b) * κ ^ 2 + b * (2 * a - 1 + b) * κ + a * (a - 1)

/-- `-a - κ b` in the seven variables. -/
def sXk (κ : ℚ) : QPoly :=
  QPoly.sub (QPoly.neg (QPoly.var 37 30)) (QPoly.smul κ (QPoly.var 37 31))

/-- `-d - κ⁻¹ b`. -/
def sYk (κ : ℚ) : QPoly :=
  QPoly.sub (QPoly.neg (QPoly.var 37 32)) (QPoly.smul κ⁻¹ (QPoly.var 37 31))

/-- `Q̂(κ)` in the seven variables. -/
def qhatQ (κ : ℚ) : QPoly :=
  QPoly.add (QPoly.add (QPoly.add
    (QPoly.smul (κ ^ 3) (QPoly.mul (QPoly.var 37 32) (QPoly.sub (QPoly.var 37 32) (QPoly.const 37 1))))
    (QPoly.smul (κ ^ 2) (QPoly.mul (QPoly.var 37 31)
      (QPoly.add (QPoly.sub (QPoly.smul 2 (QPoly.var 37 32)) (QPoly.const 37 1)) (QPoly.var 37 31)))))
    (QPoly.smul κ (QPoly.mul (QPoly.var 37 31)
      (QPoly.add (QPoly.sub (QPoly.smul 2 (QPoly.var 37 30)) (QPoly.const 37 1)) (QPoly.var 37 31)))))
    (QPoly.mul (QPoly.var 37 30) (QPoly.sub (QPoly.var 37 30) (QPoly.const 37 1)))

/-- `R₁` with `X = -a - κ b` and `Y = -d - κ⁻¹ b` substituted. -/
def R1conic (κ : ℚ) : QPoly := Univ.substVar 36 (sYk κ) (Univ.substVar 35 (sXk κ) Div14.R1)

/-- `-(5/24) b³ Q̂(κ)²`. -/
def conicRhs (κ : ℚ) : QPoly :=
  QPoly.smul (-5 / 24) (QPoly.mul (QPoly.pow 37 (QPoly.var 37 31) 3) (QPoly.mul (qhatQ κ) (qhatQ κ)))

/-- **`R₁` on the determinant conic**: `κ³ R₁(-a - κ b, -d - b/κ) = -(5/24) b³ Q̂(κ)²` as polynomials
in `a, b, d, B, C`, for `κ = 1, -1, 2, -2` (Lemma 4.11(b)). -/
theorem conicChk_ok : ([1, -1, 2, -2] : List ℚ).all (fun κ => (Univ.normalize (Div14.padM 37
    (QPoly.sub (QPoly.smul (κ ^ 3) (R1conic κ)) (conicRhs κ)))).isEmpty) = true := by
  native_decide

theorem eval_sXk (κ a b d B C X Y : ℚ) :
    QPoly.eval (Div14.pt a b d B C X Y) (sXk κ) = -a - κ * b := by
  simp only [sXk, QPoly.eval_sub, QPoly.eval_neg, QPoly.eval_smul, QPoly.eval_var,
    Algebra.algebraMap_self_apply, dpt30, dpt31]

theorem eval_sYk (κ a b d B C X Y : ℚ) :
    QPoly.eval (Div14.pt a b d B C X Y) (sYk κ) = -d - κ⁻¹ * b := by
  simp only [sYk, QPoly.eval_sub, QPoly.eval_neg, QPoly.eval_smul, QPoly.eval_var,
    Algebra.algebraMap_self_apply, dpt31, dpt32]

theorem eval_qhatQ (κ a b d B C X Y : ℚ) :
    QPoly.eval (Div14.pt a b d B C X Y) (qhatQ κ) = qhat a b d κ := by
  simp only [qhatQ, qhat, QPoly.eval_add, QPoly.eval_sub, QPoly.eval_mul, QPoly.eval_smul,
    QPoly.eval_var, QPoly.eval_const, Algebra.algebraMap_self_apply, dpt30, dpt31, dpt32]
  ring

theorem eval_conicRhs (κ a b d B C X Y : ℚ) :
    QPoly.eval (Div14.pt a b d B C X Y) (conicRhs κ) = -5 / 24 * b ^ 3 * qhat a b d κ ^ 2 := by
  simp only [conicRhs, QPoly.eval_smul, QPoly.eval_mul, QPoly.eval_pow, QPoly.eval_var,
    Algebra.algebraMap_self_apply, dpt31, eval_qhatQ]
  ring

theorem eval_R1conic (κ : ℚ) (v : ℕ → ℚ) (hX : QPoly.eval v (sXk κ) = v 35)
    (hY : QPoly.eval v (sYk κ) = v 36) : QPoly.eval v (R1conic κ) = QPoly.eval v Div14.R1 := by
  rw [R1conic, eval_substVar_same v 36 _ _ hY, eval_substVar_same v 35 _ _ hX]

theorem R1_conic {κ : ℚ} (hκ : κ ∈ ([1, -1, 2, -2] : List ℚ)) (a b d B C : ℚ) :
    κ ^ 3 * QPoly.eval (Div14.pt a b d B C (-a - κ * b) (-d - κ⁻¹ * b)) Div14.R1 =
      -5 / 24 * b ^ 3 * qhat a b d κ ^ 2 := by
  have h0 : Univ.normalize (Div14.padM 37
      (QPoly.sub (QPoly.smul (κ ^ 3) (R1conic κ)) (conicRhs κ))) = [] :=
    List.isEmpty_iff.mp (List.all_eq_true.mp conicChk_ok κ hκ)
  have e := Univ.eval_normalize (Div14.pt a b d B C (-a - κ * b) (-d - κ⁻¹ * b))
    (Div14.padM 37 (QPoly.sub (QPoly.smul (κ ^ 3) (R1conic κ)) (conicRhs κ)))
  have hX : QPoly.eval (Div14.pt a b d B C (-a - κ * b) (-d - κ⁻¹ * b)) (sXk κ) =
      Div14.pt a b d B C (-a - κ * b) (-d - κ⁻¹ * b) 35 := by
    rw [eval_sXk, dpt35]
  have hY : QPoly.eval (Div14.pt a b d B C (-a - κ * b) (-d - κ⁻¹ * b)) (sYk κ) =
      Div14.pt a b d B C (-a - κ * b) (-d - κ⁻¹ * b) 36 := by
    rw [eval_sYk, dpt36]
  rw [h0, QPoly.eval_nil, Div14.eval_padM, QPoly.eval_sub, QPoly.eval_smul,
    eval_R1conic κ _ hX hY, eval_conicRhs, Algebra.algebraMap_self_apply] at e
  linear_combination -e

/-! ## `R₁` on the lines `X = -a` and `Y = -d` for `b = 0` -/

/-- `R₁` with `b = 0` and `X = -a` substituted. -/
def R1lineA : QPoly :=
  Univ.substVar 31 [] (Univ.substVar 35 (QPoly.neg (QPoly.var 37 30)) Div14.R1)

/-- `R₁` with `b = 0` and `Y = -d` substituted. -/
def R1lineD : QPoly :=
  Univ.substVar 31 [] (Univ.substVar 36 (QPoly.neg (QPoly.var 37 32)) Div14.R1)

/-- `(5/24) a²(a - 1)²(d + Y)³`. -/
def lineRhsA : QPoly :=
  QPoly.smul (5 / 24) (QPoly.mul (QPoly.mul (QPoly.pow 37 (QPoly.var 37 30) 2)
    (QPoly.pow 37 (QPoly.sub (QPoly.var 37 30) (QPoly.const 37 1)) 2))
    (QPoly.pow 37 (QPoly.add (QPoly.var 37 32) (QPoly.var 37 36)) 3))

/-- `(5/24) d²(d - 1)²(a + X)³`. -/
def lineRhsD : QPoly :=
  QPoly.smul (5 / 24) (QPoly.mul (QPoly.mul (QPoly.pow 37 (QPoly.var 37 32) 2)
    (QPoly.pow 37 (QPoly.sub (QPoly.var 37 32) (QPoly.const 37 1)) 2))
    (QPoly.pow 37 (QPoly.add (QPoly.var 37 30) (QPoly.var 37 35)) 3))

/-- `R₁(-a, Y) = (5/24) a²(a - 1)²(d + Y)³` for `b = 0` (Lemma 4.11(c)). -/
theorem lineChkA_ok :
    (Univ.normalize (Div14.padM 37 (QPoly.sub R1lineA lineRhsA))).isEmpty = true := by
  native_decide

/-- `R₁(X, -d) = (5/24) d²(d - 1)²(a + X)³` for `b = 0` (the exchanged identity). -/
theorem lineChkD_ok :
    (Univ.normalize (Div14.padM 37 (QPoly.sub R1lineD lineRhsD))).isEmpty = true := by
  native_decide

theorem eval_lineRhsA (a b d B C X Y : ℚ) :
    QPoly.eval (Div14.pt a b d B C X Y) lineRhsA = 5 / 24 * a ^ 2 * (a - 1) ^ 2 * (d + Y) ^ 3 := by
  simp only [lineRhsA, QPoly.eval_smul, QPoly.eval_mul, QPoly.eval_pow, QPoly.eval_sub,
    QPoly.eval_add, QPoly.eval_var, QPoly.eval_const, Algebra.algebraMap_self_apply, dpt30, dpt32,
    dpt36]
  ring

theorem eval_lineRhsD (a b d B C X Y : ℚ) :
    QPoly.eval (Div14.pt a b d B C X Y) lineRhsD = 5 / 24 * d ^ 2 * (d - 1) ^ 2 * (a + X) ^ 3 := by
  simp only [lineRhsD, QPoly.eval_smul, QPoly.eval_mul, QPoly.eval_pow, QPoly.eval_sub,
    QPoly.eval_add, QPoly.eval_var, QPoly.eval_const, Algebra.algebraMap_self_apply, dpt30, dpt32,
    dpt35]
  ring

theorem R1_lineA (a d B C Y : ℚ) :
    QPoly.eval (Div14.pt a 0 d B C (-a) Y) Div14.R1 = 5 / 24 * a ^ 2 * (a - 1) ^ 2 * (d + Y) ^ 3 := by
  have h0 : Univ.normalize (Div14.padM 37 (QPoly.sub R1lineA lineRhsA)) = [] :=
    List.isEmpty_iff.mp lineChkA_ok
  have e := Univ.eval_normalize (Div14.pt a 0 d B C (-a) Y)
    (Div14.padM 37 (QPoly.sub R1lineA lineRhsA))
  have h31 : QPoly.eval (Div14.pt a 0 d B C (-a) Y) ([] : QPoly) =
      Div14.pt a 0 d B C (-a) Y 31 := by
    rw [QPoly.eval_nil, dpt31]
  have h35 : QPoly.eval (Div14.pt a 0 d B C (-a) Y) (QPoly.neg (QPoly.var 37 30)) =
      Div14.pt a 0 d B C (-a) Y 35 := by
    rw [QPoly.eval_neg, QPoly.eval_var, dpt30, dpt35]
  rw [h0, QPoly.eval_nil, Div14.eval_padM, QPoly.eval_sub, R1lineA,
    eval_substVar_same _ 31 _ _ h31, eval_substVar_same _ 35 _ _ h35, eval_lineRhsA] at e
  linear_combination -e

theorem R1_lineD (a d B C X : ℚ) :
    QPoly.eval (Div14.pt a 0 d B C X (-d)) Div14.R1 = 5 / 24 * d ^ 2 * (d - 1) ^ 2 * (a + X) ^ 3 := by
  have h0 : Univ.normalize (Div14.padM 37 (QPoly.sub R1lineD lineRhsD)) = [] :=
    List.isEmpty_iff.mp lineChkD_ok
  have e := Univ.eval_normalize (Div14.pt a 0 d B C X (-d))
    (Div14.padM 37 (QPoly.sub R1lineD lineRhsD))
  have h31 : QPoly.eval (Div14.pt a 0 d B C X (-d)) ([] : QPoly) =
      Div14.pt a 0 d B C X (-d) 31 := by
    rw [QPoly.eval_nil, dpt31]
  have h36 : QPoly.eval (Div14.pt a 0 d B C X (-d)) (QPoly.neg (QPoly.var 37 32)) =
      Div14.pt a 0 d B C X (-d) 36 := by
    rw [QPoly.eval_neg, QPoly.eval_var, dpt32, dpt36]
  rw [h0, QPoly.eval_nil, Div14.eval_padM, QPoly.eval_sub, R1lineD,
    eval_substVar_same _ 31 _ _ h31, eval_substVar_same _ 36 _ _ h36, eval_lineRhsD] at e
  linear_combination -e

/-! ## `f_r ≠ 0` -/

/-- **Lemma 4.11(d).** For `a > 0` and `ad - b² > 0`, `f_r ≠ 0` unless `b = 0` and `a = d = 1`. -/
theorem fr_ne_zero {a b d B C r : ℚ} (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2)
    (hne : ¬ (b = 0 ∧ a = 1 ∧ d = 1)) : fr a b d B C r ≠ 0 := by
  intro hf
  have hd : 0 < d := by nlinarith [sq_nonneg b]
  have hval : ∀ X₀ Y₀ : ℚ, QPoly.eval (Div14.pt a b d B C X₀ Y₀) Div14.R1 =
      r * ((a + X₀) * (d + Y₀) - b * b) ^ 3 := by
    intro X₀ Y₀
    have h := aeval_fr_rat a b d B C r X₀ Y₀
    rw [hf, map_zero] at h
    linear_combination -h
  by_cases hb : b = 0
  · -- the lines `X = -a` and `Y = -d`
    subst hb
    have h1 := hval (-a) (1 - d)
    rw [R1_lineA] at h1
    have h2 := hval (1 - a) (-d)
    rw [R1_lineD] at h2
    have ha2 : a ^ 2 * (a - 1) ^ 2 = 0 := by linear_combination (24 / 5) * h1
    have hd2 : d ^ 2 * (d - 1) ^ 2 = 0 := by linear_combination (24 / 5) * h2
    have ha1 : a = 1 := by
      rcases mul_eq_zero.mp ha2 with h | h
      · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h) ha.ne'
      · linarith [(pow_eq_zero_iff two_ne_zero).mp h]
    have hd1 : d = 1 := by
      rcases mul_eq_zero.mp hd2 with h | h
      · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h) hd.ne'
      · linarith [(pow_eq_zero_iff two_ne_zero).mp h]
    exact hne ⟨rfl, ha1, hd1⟩
  · -- the determinant conic
    have hq : ∀ κ ∈ ([1, -1, 2, -2] : List ℚ), qhat a b d κ = 0 := by
      intro κ hκ
      have e1 := R1_conic hκ a b d B C
      have hκ0 : κ ≠ 0 := by
        rintro rfl
        norm_num at hκ
      have hinv : κ * κ⁻¹ = 1 := mul_inv_cancel₀ hκ0
      have hzero : (a + (-a - κ * b)) * (d + (-d - κ⁻¹ * b)) - b * b = 0 := by
        linear_combination (b * b) * hinv
      rw [hval, hzero] at e1
      have h3 : b ^ 3 * qhat a b d κ ^ 2 = 0 := by linear_combination (24 / 5) * e1
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd ((pow_eq_zero_iff (by norm_num)).mp h) hb
      · exact (pow_eq_zero_iff two_ne_zero).mp h
    have q1 := hq 1 (by norm_num)
    have q2 := hq (-1) (by norm_num)
    have q3 := hq 2 (by norm_num)
    have q4 := hq (-2) (by norm_num)
    simp only [qhat] at q1 q2 q3 q4
    have c3 : d * (d - 1) = 0 := by linear_combination (q3 - q4) / 12 - (q1 - q2) / 6
    have c2 : b * (2 * d - 1 + b) = 0 := by linear_combination (q3 + q4) / 6 - (q1 + q2) / 6
    have c0 : a * (a - 1) = 0 := by linear_combination 2 / 3 * (q1 + q2) - (q3 + q4) / 6
    have hd1 : d = 1 := by
      rcases mul_eq_zero.mp c3 with h | h
      · exact absurd h hd.ne'
      · linarith
    have ha1 : a = 1 := by
      rcases mul_eq_zero.mp c0 with h | h
      · exact absurd h ha.ne'
      · linarith
    subst hd1 ha1
    have hb1 : b = -1 := by
      rcases mul_eq_zero.mp c2 with h | h
      · exact absurd h hb
      · linarith
    subst hb1
    norm_num at hΔ

/-- **The component through the Nahm point.** If `λ₁ = r` and not `b = 0, a = d = 1`, then `f_r`
has an irreducible factor `G` that vanishes at the Nahm point. -/
theorem exists_component {a b d B C r : ℚ} (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2)
    (hne : ¬ (b = 0 ∧ a = 1 ∧ d = 1)) {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (h1 : lamAt a b d B C x y 1 = r) :
    ∃ G : MvPolynomial (Fin 2) ℚ, Irreducible G ∧ G ∣ fr a b d B C r ∧
      aeval ![x / (1 - x), y / (1 - y)] G = 0 := by
  have hD : hessDet (a : ℝ) b d (x / (1 - x)) (y / (1 - y)) ≠ 0 :=
    (hessDet_pos ha hΔ (div_pos hx.1 (sub_pos.mpr hx.2)) (div_pos hy.1 (sub_pos.mpr hy.2))).ne'
  exact exists_irreducible_dvd_of_aeval_eq_zero (fr_ne_zero ha hΔ hne) (aeval_fr_eq_zero hD h1)

end NahmDR.D24
