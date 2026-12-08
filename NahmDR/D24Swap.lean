import NahmDR.D24Zero
import NahmDR.D24End
import NahmDR.D24SwapData

/-!
# The component of degree `(2, 2)`: the algebraic core

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4. The exchange symmetry `(a, B, X) ↔ (d, C, Y)` (`rename_fr`, `rename_Psi2`) and the
assembly of the cases `b = 0` (`core22_zero`), `b ≠ 0`, `d ≠ 1` (`core22_generic`,
`core22_endpoint`) and `d = 1` (by the exchange) into `core22 : Core22`: an irreducible common
factor of `f_r` and `Ψ₂` of degree `2` in `X` and in `Y` exists only on the five parameter loci.
With `initial_bound_of_core`, Theorem 4.1 follows from the case of a common component
(`initial_bound_of_common`).
-/

noncomputable section

namespace NahmDR.D24

open MvPolynomial

/-! ## The exchange symmetry -/

/-- A symmetric compiled polynomial under the exchange of `X` and `Y`. -/
theorem swap_eval (a b d B Cq : ℚ) {q : QPoly}
    (hq : usesOnly [30, 31, 32, 33, 34, 35, 36] q = true) (hs : eqOK (swapQ q) q = true) :
    rename (Equiv.swap (0 : Fin 2) 1) (QPoly.eval (vXY a b d B Cq) q) =
      QPoly.eval (vXY d b a Cq B) q := by
  rw [eval_algHom, ← eval_eq_of_eqOK hs (vXY d b a Cq B)]
  simp only [swapQ, Univ.eval_normalize, Univ.eval_substVar, QPoly.eval_var]
  refine eval_congr_usesOnly hq fun k hk => ?_
  simp at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Function.update_apply, vXY, rename_C, rename_X]

section Swap

variable (a b d B Cq r : ℚ)

theorem rename_R1xy :
    rename (Equiv.swap (0 : Fin 2) 1) (R1xy a b d B Cq) = R1xy d b a Cq B :=
  swap_eval a b d B Cq R1_uses swapR1_ok

theorem rename_Dxy : rename (Equiv.swap (0 : Fin 2) 1) (Dxy a b d B Cq) = Dxy d b a Cq B :=
  swap_eval a b d B Cq Dq_uses swapDq_ok

theorem rename_AGxy :
    rename (Equiv.swap (0 : Fin 2) 1) (AGxy a b d B Cq) = AGxy d b a Cq B :=
  swap_eval a b d B Cq AG_uses swapAG_ok

theorem rename_J2xy :
    rename (Equiv.swap (0 : Fin 2) 1) (J2xy a b d B Cq) = J2xy d b a Cq B :=
  swap_eval a b d B Cq J2_uses swapJ2_ok

theorem rename_fr :
    rename (Equiv.swap (0 : Fin 2) 1) (fr a b d B Cq r) = fr d b a Cq B r := by
  unfold fr
  rw [map_sub, map_mul, map_pow, rename_R1xy, rename_Dxy, rename_C]

theorem rename_Psi2 :
    rename (Equiv.swap (0 : Fin 2) 1) (Psixy 2 a b d B Cq) = Psixy 2 d b a Cq B := by
  rw [Psixy_two, Psixy_two, Psi2xy_div a b d B Cq, Psi2xy_div d b a Cq B]
  simp only [map_add, map_mul, map_pow, rename_R1xy, rename_Dxy, rename_AGxy, rename_J2xy,
    rename_C]

end Swap

theorem rename_swap_swap (G : MvPolynomial (Fin 2) ℚ) :
    rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) G) = G := by
  have h : (⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = id := by
    funext i
    simp
  rw [rename_rename, h, rename_id_apply]

theorem irreducible_rename_swap {G : MvPolynomial (Fin 2) ℚ} (hG : Irreducible G) :
    Irreducible (rename (Equiv.swap (0 : Fin 2) 1) G) := by
  have h := (MulEquiv.irreducible_iff (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1))).mpr hG
  rwa [renameEquiv_apply] at h

/-! ## The algebraic core -/

/-- The case `b ≠ 0`, `d ≠ 1`. -/
theorem core22_of_ne {a b d B Cq r : ℚ} {G : MvPolynomial (Fin 2) ℚ} (ha : 0 < a)
    (hΔ : 0 < a * d - b ^ 2) (hb : b ≠ 0) (hd1 : d ≠ 1) (hG : Irreducible G)
    (hGf : G ∣ fr a b d B Cq r) (hGP : G ∣ Psixy 2 a b d B Cq) (hw : degreeOf 0 G = 2)
    (hh : degreeOf 1 G = 2) :
    a = d ∨ (b = a ∧ d = a + 1) ∨ (b = d ∧ a = d + 1) ∨ (a = 1 ∧ b = -1) ∨ (d = 1 ∧ b = -1) := by
  rcases core22_generic ha hΔ hb hd1 hG hGf hGP hw hh with h | ⟨ha1, hd⟩
  · exact h
  · subst ha1
    subst hd
    by_cases hb1 : b = 1
    · subst hb1
      exact Or.inr (Or.inl ⟨rfl, by norm_num⟩)
    · by_cases hbm : b = -1
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hbm⟩)))
      · exact (core22_endpoint hb hb1 hbm hG hGf hGP hw hh).elim

/-- **The algebraic core of the degree-`(2, 2)` case.** -/
theorem core22 : Core22 := by
  unfold Core22
  intro a b d B Cq r G ha hΔ hdec hG hGf hGP hw hh
  have hd0 : 0 < d := by nlinarith [sq_nonneg b]
  by_cases hb : b = 0
  · subst hb
    have ha1 : a ≠ 1 := fun h => hdec ⟨rfl, Or.inl h⟩
    have hd1 : d ≠ 1 := fun h => hdec ⟨rfl, Or.inr h⟩
    exact (core22_zero ha hd0 ha1 hd1 hG hGf hGP hw hh).elim
  · by_cases had : a = d
    · exact Or.inl had
    · by_cases hd1 : d = 1
      · have ha1 : a ≠ 1 := fun h => had (h.trans hd1.symm)
        have hΔ' : 0 < d * a - b ^ 2 := by
          rw [mul_comm]
          exact hΔ
        have hGf' : rename (Equiv.swap (0 : Fin 2) 1) G ∣ fr d b a Cq B r := by
          rw [← rename_fr a b d B Cq r]
          exact map_dvd _ hGf
        have hGP' : rename (Equiv.swap (0 : Fin 2) 1) G ∣ Psixy 2 d b a Cq B := by
          rw [← rename_Psi2 a b d B Cq]
          exact map_dvd _ hGP
        have hw' : degreeOf 0 (rename (Equiv.swap (0 : Fin 2) 1) G) = 2 :=
          (degreeOf_one_eq G).symm.trans hh
        have hh' : degreeOf 1 (rename (Equiv.swap (0 : Fin 2) 1) G) = 2 := by
          rw [degreeOf_one_eq, rename_swap_swap]
          exact hw
        rcases core22_of_ne hd0 hΔ' hb ha1 (irreducible_rename_swap hG) hGf' hGP' hw' hh' with
          h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
      · exact core22_of_ne ha hΔ hb hd1 hG hGf hGP hw hh

/-- **Theorem 4.1 from the case of a common component.** -/
theorem initial_bound_of_common (hc : CaseCommon) : InitialBoundStatement :=
  initial_bound_of_core core22 hc

end NahmDR.D24
