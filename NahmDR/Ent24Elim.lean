import NahmDR.Ent24Soft
import NahmDR.Ent24ElimData

/-!
# The entry table for a shift pole: the linear elimination

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.3,
step 2. Let `w` be an integral point with `X = w 6`, `1 + X` and `X − τB = w 6 − w 7` units, at
which the determinant relation `S X + Λ ≡ X` and the reduced equations `R′₂, R′₃, R′₄ ≡ 0` hold
(`mid_reduced`). With `a = A(X, τB)`, `β̃`, `Δ̃`, `Φ₃`, `Φ₄` the values at `w` of the forms of
`Ent24ElimData.lean` (`elim_forms`):

* `a S + (X + 1) β̃ ≡ 0`   (this is `R′₂`),
* `Δ̃ ≡ a X`   (from `X R′₂ − a (S X + Λ − X)`),
* `a Φ₃ ≡ 0` and `a² Φ₄ ≡ 0`.

So when `a` is a unit, the two forms `Φ₃` and `Φ₄`, linear in the direction of the matrix,
vanish modulo the open unit disc; this is one condition on `X` for each of them.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.Lemma223 NahmDR.BP

namespace NahmDR.Ent24

theorem eval_softF (w : ℕ → C7) : eval w softF = w 6 - w 7 := by
  unfold softF
  rw [eval_sub, eval_xA, eval_xA]

theorem eval_uF (w : ℕ → C7) : eval w uF = (w 6 + 1) * (w 6 - w 7) := by
  unfold uF
  rw [eval_mul, eval_add, eval_xA, eval_cA, map_one, eval_softF]

theorem eval_lamP (w : ℕ → C7) :
    eval w lamP = w 0 + w 2 * w 6 ^ 2 - 2 * (w 1 * w 6) := by
  unfold lamP
  rw [eval_sub, eval_add, eval_mul, eval_mul, eval_mul, eval_pow, eval_xA, eval_xA, eval_xA,
    eval_xA, eval_cA, map_ofNat]

theorem eval_dtP (w : ℕ → C7) :
    eval w dtP = eval w aP * eval w lamP - w 6 * (w 6 + 1) * eval w btP := by
  unfold dtP
  rw [eval_sub, eval_mul, eval_mul, eval_mul, eval_add, eval_xA, eval_cA, map_one]

theorem norm_five : ‖(5 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 5) (by decide)

/-- The facts of `elimChk_ok`. -/
theorem elim_facts :
    smallOK (normalize (sub (Rr 2) (add (mul aP (xA 3)) (mul (add (xA 6) (cA 1)) btP)))) = true ∧
    smallOK (normalize (sub (mul (pow nvA aP 2) (Rr 3))
      (add (mul (Rr 2) K3) (mul (cA 5) (mul uF (mul dtP Phi3)))))) = true ∧
    smallOK (normalize (sub (mul (pow nvA aP 3) (Rr 4))
      (add (mul (Rr 2) K4) (mul (cA 2) (mul uF (mul (pow nvA dtP 2) Phi4)))))) = true ∧
    intOK aP = true ∧ intOK btP = true ∧ intOK dtP = true ∧ intOK K3 = true ∧
    intOK K4 = true ∧ intOK Phi3 = true ∧ intOK Phi4 = true := by
  have h := elimChk_ok
  unfold elimChk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

set_option maxHeartbeats 1000000 in
/-- **The linear elimination** at an integral point with the reduced equations. -/
theorem elim_forms {w : ℕ → C7} (iw : ∀ k, ‖w k‖ ≤ 1) (u6 : ‖w 6‖ = 1)
    (u61 : ‖w 6 + 1‖ = 1) (us : ‖w 6 - w 7‖ = 1)
    (hG : ‖w 3 * w 6 + (w 0 + w 2 * w 6 ^ 2 - 2 * (w 1 * w 6)) - w 6‖ < 1)
    (hR : ∀ j ∈ [2, 3, 4], ‖eval w (Rr j)‖ < 1) :
    ‖eval w aP * w 3 + (w 6 + 1) * eval w btP‖ < 1 ∧
      ‖eval w dtP - eval w aP * w 6‖ < 1 ∧ ‖eval w aP * eval w Phi3‖ < 1 ∧
      ‖eval w aP ^ 2 * eval w Phi4‖ < 1 := by
  obtain ⟨c2, c3, c4, iaP, ibP, idP, iK3, iK4, iP3, iP4⟩ := elim_facts
  have hR2 : ‖eval w (Rr 2)‖ < 1 := hR 2 (by simp)
  have hR3 : ‖eval w (Rr 3)‖ < 1 := hR 3 (by simp)
  have hR4 : ‖eval w (Rr 4)‖ < 1 := hR 4 (by simp)
  have ia : ‖eval w aP‖ ≤ 1 := Deriv7.norm_eval_int iw _ iaP
  have ib : ‖eval w btP‖ ≤ 1 := Deriv7.norm_eval_int iw _ ibP
  have idt : ‖eval w dtP‖ ≤ 1 := Deriv7.norm_eval_int iw _ idP
  have ik3 : ‖eval w K3‖ ≤ 1 := Deriv7.norm_eval_int iw _ iK3
  have ik4 : ‖eval w K4‖ ≤ 1 := Deriv7.norm_eval_int iw _ iK4
  have ip3 : ‖eval w Phi3‖ ≤ 1 := Deriv7.norm_eval_int iw _ iP3
  have ip4 : ‖eval w Phi4‖ ≤ 1 := Deriv7.norm_eval_int iw _ iP4
  have i6 : ‖w 6‖ ≤ 1 := u6.le
  -- `R′₂`
  have e2 := Deriv7.norm_eval_small iw _ c2
  rw [eval_normalize, eval_sub, eval_add, eval_mul, eval_mul, eval_add, eval_xA, eval_xA,
    eval_cA, map_one] at e2
  have s2 : ‖eval w aP * w 3 + (w 6 + 1) * eval w btP‖ < 1 := small_of_sub hR2 e2
  -- `Δ̃ ≡ a X`
  have hG' : ‖eval w lamP - w 6 + w 3 * w 6‖ < 1 := by
    have e : eval w lamP - w 6 + w 3 * w 6 =
        w 3 * w 6 + (w 0 + w 2 * w 6 ^ 2 - 2 * (w 1 * w 6)) - w 6 := by
      rw [eval_lamP]
      ring
    rw [e]
    exact hG
  have sd : ‖eval w dtP - eval w aP * w 6‖ < 1 := by
    have e : eval w dtP - eval w aP * w 6 =
        eval w aP * (eval w lamP - w 6 + w 3 * w 6) -
          w 6 * (eval w aP * w 3 + (w 6 + 1) * eval w btP) := by
      rw [eval_dtP]
      ring
    rw [e]
    exact Frob24.lt_sub (lt_of_le_of_lt (Frob24.small_mul ia le_rfl) hG')
      (lt_of_le_of_lt (Frob24.small_mul i6 le_rfl) s2)
  have uu : ‖eval w uF‖ = 1 := by
    rw [eval_uF, norm_mul, u61, us, one_mul]
  -- `R′₃`
  have e3 := Deriv7.norm_eval_small iw _ c3
  rw [eval_normalize, eval_sub, eval_mul, eval_pow, eval_add, eval_mul, eval_mul, eval_mul,
    eval_mul, eval_cA, map_ofNat] at e3
  have t3 : ‖(5 : C7) * (eval w uF * (eval w dtP * eval w Phi3))‖ < 1 := by
    have e : (5 : C7) * (eval w uF * (eval w dtP * eval w Phi3)) =
        eval w aP ^ 2 * eval w (Rr 3) - eval w (Rr 2) * eval w K3 -
          (eval w aP ^ 2 * eval w (Rr 3) -
            (eval w (Rr 2) * eval w K3 + 5 * (eval w uF * (eval w dtP * eval w Phi3)))) := by
      ring
    rw [e]
    refine Frob24.lt_sub (Frob24.lt_sub ?_ ?_) e3
    · exact lt_of_le_of_lt (Frob24.small_mul (Cubic22.i_pow ia 2) le_rfl) hR3
    · exact lt_of_le_of_lt (Frob24.mul_small le_rfl ik3) hR2
  rw [norm_mul, norm_five, one_mul, norm_mul, uu, one_mul] at t3
  have a3 : ‖eval w aP * eval w Phi3‖ < 1 := by
    have h : ‖eval w aP * w 6 * eval w Phi3‖ < 1 := by
      have e : eval w aP * w 6 * eval w Phi3 =
          eval w dtP * eval w Phi3 - (eval w dtP - eval w aP * w 6) * eval w Phi3 := by ring
      rw [e]
      exact Frob24.lt_sub t3 (lt_of_le_of_lt (Frob24.mul_small le_rfl ip3) sd)
    have e : eval w aP * w 6 * eval w Phi3 = w 6 * (eval w aP * eval w Phi3) := by ring
    rw [e, norm_mul, u6, one_mul] at h
    exact h
  -- `R′₄`
  have e4 := Deriv7.norm_eval_small iw _ c4
  rw [eval_normalize, eval_sub, eval_mul, eval_pow, eval_add, eval_mul, eval_mul, eval_mul,
    eval_mul, eval_pow, eval_cA, map_ofNat] at e4
  have t4 : ‖(2 : C7) * (eval w uF * (eval w dtP ^ 2 * eval w Phi4))‖ < 1 := by
    have e : (2 : C7) * (eval w uF * (eval w dtP ^ 2 * eval w Phi4)) =
        eval w aP ^ 3 * eval w (Rr 4) - eval w (Rr 2) * eval w K4 -
          (eval w aP ^ 3 * eval w (Rr 4) -
            (eval w (Rr 2) * eval w K4 +
              2 * (eval w uF * (eval w dtP ^ 2 * eval w Phi4)))) := by
      ring
    rw [e]
    refine Frob24.lt_sub (Frob24.lt_sub ?_ ?_) e4
    · exact lt_of_le_of_lt (Frob24.small_mul (Cubic22.i_pow ia 3) le_rfl) hR4
    · exact lt_of_le_of_lt (Frob24.mul_small le_rfl ik4) hR2
  rw [norm_mul, Val7.norm_two, one_mul, norm_mul, uu, one_mul] at t4
  have a4 : ‖eval w aP ^ 2 * eval w Phi4‖ < 1 := by
    have iax : ‖eval w aP * w 6‖ ≤ 1 := Cubic22.i_mul ia i6
    have h : ‖(eval w aP * w 6) ^ 2 * eval w Phi4‖ < 1 := by
      have e : (eval w aP * w 6) ^ 2 * eval w Phi4 =
          eval w dtP ^ 2 * eval w Phi4 -
            (eval w dtP - eval w aP * w 6) *
              ((eval w dtP + eval w aP * w 6) * eval w Phi4) := by ring
      rw [e]
      refine Frob24.lt_sub t4 (lt_of_le_of_lt (Frob24.mul_small le_rfl ?_) sd)
      exact Cubic22.i_mul (Cubic22.i_add idt iax) ip4
    have e : (eval w aP * w 6) ^ 2 * eval w Phi4 =
        w 6 ^ 2 * (eval w aP ^ 2 * eval w Phi4) := by ring
    rw [e, norm_mul, norm_pow, u6, one_pow, one_mul] at h
    exact h
  exact ⟨s2, sd, a3, a4⟩

end NahmDR.Ent24
