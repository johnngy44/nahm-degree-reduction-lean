import NahmDR.FamilyHQ

/-!
# Family H: `Q₂(X) = Q₃(X) = 0` at the Nahm point

Row E1a.H of Table 6 (Section 7 of "A complete classification of modular Nahm sums of rank two",
arXiv:2611.12868). From the identities of `FamilyHQ.lean`,

  `(1 - X)^{3j} Ψⱼ(X, Y) = facⱼ · Qⱼ(X) + ((1 - X) Y - X) · Wⱼ(X, Y)`,

evaluated at `Y = X/(1 - X)` with `λⱼ = 0` (so `Ψⱼ = D^{3j} λⱼ = 0`), and `facⱼ(X) ≠ 0` for
`0 < X < 1`, we get `Qⱼ(X) = 0` (`famH_Q_root`). `Qⱼ` is stated in the variables `z₁ z₂ X τ B C`;
`eval_liftY` compares the two layouts.
-/

set_option linter.unusedSectionVars false

namespace NahmDR

namespace FamilyH

open Calc QPoly

/-- Variable `k ≥ 3` of the six-variable layout is variable `k + 1` of the seven-variable one. -/
def unlift {R : Type*} (w : ℕ → R) : ℕ → R := fun k => if k < 3 then w k else w (k + 1)

section Lift

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem evalMonAux_unlift_ge (w : ℕ → R) : ∀ (i : ℕ) (m : Mon), 3 ≤ i →
    evalMonAux (unlift w) i m = evalMonAux w (i + 1) m
  | _, [], _ => rfl
  | i, e :: es, hi => by
    simp only [evalMonAux]
    rw [evalMonAux_unlift_ge w (i + 1) es (by omega)]
    simp [unlift, show ¬ i < 3 by omega]

theorem liftMon_cons3 (a b c : ℕ) (rest : Mon) :
    liftMon (a :: b :: c :: rest) = a :: b :: c :: 0 :: rest := rfl

theorem evalMon_liftMon (w : ℕ → R) : ∀ m : Mon, evalMon w (liftMon m) = evalMon (unlift w) m
  | [] => by simp [liftMon, evalMon, evalMonAux]
  | [a] => by simp [liftMon, evalMon, evalMonAux, unlift]
  | [a, b] => by simp [liftMon, evalMon, evalMonAux, unlift]
  | a :: b :: c :: rest => by
    have h1 : evalMon w (a :: b :: c :: 0 :: rest) =
        w 0 ^ a * (w 1 ^ b * (w 2 ^ c * evalMonAux w 4 rest)) := by
      simp [evalMon, evalMonAux]
    have h2 : evalMon (unlift w) (a :: b :: c :: rest) =
        unlift w 0 ^ a * (unlift w 1 ^ b * (unlift w 2 ^ c * evalMonAux (unlift w) 3 rest)) := by
      simp [evalMon, evalMonAux]
    rw [liftMon_cons3, h1, h2, evalMonAux_unlift_ge w 3 rest le_rfl]
    simp [unlift]

theorem eval_liftY (w : ℕ → R) : ∀ Q : QPoly, eval w (liftY Q) = eval (unlift w) Q
  | [] => rfl
  | (m, c) :: Q => by
    show eval w ((liftMon m, c) :: liftY Q) = eval (unlift w) ((m, c) :: Q)
    rw [eval_cons, eval_cons, evalMon_liftMon, eval_liftY w Q]

end Lift

theorem unlift_wH {F : Type*} [Field F] (X Y τ B C : F) :
    unlift (FamilyOne.wH X Y τ B C) = FamilyOne.wT X τ B C := by
  funext k
  simp only [unlift, FamilyOne.wH, FamilyOne.wT]
  split_ifs <;> first | rfl | (exfalso; omega)

/-! ## The equations -/

/-- **`Qⱼ(X) = 0`** for `j = 2, 3`, from `λⱼ = 0`. -/
theorem famH_Q_root (X τ B C : ℝ) (hX0 : 0 < X) (hX1 : X < 1)
    (hD : hessDet 1 (-1) τ X (X / (1 - X)) ≠ 0) (Q W : QPoly) {j : ℕ} (hj : j = 2 ∨ j = 3)
    (hchk : sub (mul (pow 7 omX (3 * j)) (get psiH3 j))
      (add (mul (facH j) (liftY Q)) (mul gY W)) = [])
    (hlam : lam 1 (-1) τ B C X (X / (1 - X)) j = 0) :
    eval (FamilyOne.wT X τ B C) Q = 0 := by
  have hX1' : (1 : ℝ) - X ≠ 0 := by
    intro h0
    linarith
  set w := FamilyOne.wH X (X / (1 - X)) τ B C with hw
  have eX : eval w (var 7 2) = X := by simp [eval_var, hw, FamilyOne.wH]
  have eY : eval w (var 7 3) = X / (1 - X) := by simp [eval_var, hw, FamilyOne.wH]
  have e4 : eval w (var 7 4) = τ := by simp [eval_var, hw, FamilyOne.wH]
  have e5 : eval w (var 7 5) = B := by simp [eval_var, hw, FamilyOne.wH]
  have e6 : eval w (var 7 6) = C := by simp [eval_var, hw, FamilyOne.wH]
  have e1 : eval w (const 7 1) = 1 := by simp [eval_const]
  have em : eval w (const 7 (-1)) = -1 := by simp [eval_const]
  have eom : eval w omX = 1 - X := by
    rw [omX, eval_sub, e1, eX]
  have egY : eval w gY = 0 := by
    rw [gY, eval_sub, eval_mul, eom, eY, eX, mul_div_assoc', mul_div_cancel_left₀ X hX1',
      sub_self]
  have hD' : hessDet (eval w (const 7 1)) (eval w (const 7 (-1))) (eval w (var 7 4))
      (eval w (var 7 2)) (eval w (var 7 3)) ≠ 0 := by
    rw [e1, em, e4, eX, eY]
    exact hD
  have hj3 : j ≤ 3 := by
    rcases hj with rfl | rfl <;> norm_num
  have hc := PsiL_correct w 7 (const 7 1) (const 7 (-1)) (var 7 4) (var 7 5) (var 7 6)
    (var 7 2) (var 7 3) (by decide) (by decide) (by decide) (by decide) 3 famH_degAll hD' hj3
  rw [e1, em, e4, e5, e6, eX, eY] at hc
  have hc' : eval w (get psiH3 j) = Psi 1 (-1) τ B C X (X / (1 - X)) j := hc
  have hP : Psi 1 (-1) τ B C X (X / (1 - X)) j = 0 := by
    rw [Psi, hlam, mul_zero]
  have hk := congrArg (eval w) hchk
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_nil, sub_eq_zero] at hk
  rw [hc', hP, mul_zero, egY, zero_mul, add_zero] at hk
  have hfac : eval w (facH j) ≠ 0 := by
    rcases hj with rfl | rfl
    · rw [facH, if_pos (show (2 : ℕ) = 2 from rfl), eX]
      exact hX0.ne'
    · rw [facH, if_neg (show (3 : ℕ) ≠ 2 by norm_num), eval_mul, eval_mul, eom, eval_add, e1,
        eX]
      have h2 : (1 : ℝ) + X ≠ 0 := by
        intro h0
        linarith
      exact mul_ne_zero hX0.ne' (mul_ne_zero hX1' h2)
  have hQ : eval w (liftY Q) = 0 := (mul_eq_zero.mp hk.symm).resolve_left hfac
  rw [eval_liftY, hw, unlift_wH] at hQ
  exact hQ

end FamilyH

end NahmDR
