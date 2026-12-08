import NahmDR.D24Fr
import NahmDR.StatementInitialProp

/-!
# Theorem 4.1: reduction to the three cases with `G ∣ Ψ₂`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4, proof of Theorem 4.1.

* `Psixy j`: `Ψⱼ ∈ ℚ[X, Y]` for `j ≤ 4`, from the universal `Ψⱼ` of `BPPsi` with the substitution
  of `Div14`; `aeval_Psixy` gives its value `Ψⱼ` at a real point with `D ≠ 0`.
* `degenerate_bound`: for `b = 0`, `a = d = 1` the Nahm equations give `x = y = 1/2`, so
  `ℚ(x, y) = ℚ`.
* `initial_bound_of_cases`: `InitialBoundStatement` (Theorem 4.1) follows from the three
  propositions `CaseJ3`, `CaseJ4`, `CaseCommon`. Outside the degenerate case, `f_r ≠ 0` has an
  irreducible factor `G` through the Nahm point (`exists_component`); if `G ∤ Ψ₂` the bound is
  `bound_j2`; otherwise `G ∤ Ψ₃` (`CaseJ3`), `G ∣ Ψ₃` and `G ∤ Ψ₄` (`CaseJ4`), or `G` divides `Ψ₂`,
  `Ψ₃`, `Ψ₄` (`CaseCommon`).
-/

noncomputable section

namespace NahmDR.D24

open MvPolynomial

/-! ## `Ψⱼ` in `ℚ[X, Y]` -/

/-- `Ψⱼ` in the seven variables `a, b, d, B, C, X, Y` (numbered `30, …, 36`). -/
def Sj (j : ℕ) : QPoly := Univ.substAll Div14.Lsub (BP.psiLit j)

/-- `Ψⱼ ∈ ℚ[X, Y]` for rational `a, b, d, B, C`. -/
def Psixy (j : ℕ) (a b d B C : ℚ) : MvPolynomial (Fin 2) ℚ := QPoly.eval (vXY a b d B C) (Sj j)

theorem Psixy_two (a b d B C : ℚ) : Psixy 2 a b d B C = Psi2xy a b d B C := rfl

/-- The universal `Ψ₃, Ψ₄` only involve the variables `0, …, 29`. -/
theorem lenChk34_ok :
    ([3, 4].all fun j => (BP.psiLit j).all fun t => decide (t.1.length ≤ 30)) = true := by
  native_decide

section Field

variable {F : Type*} [Field F] [CharZero F]

theorem eval_Sj {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) (a b d B C X Y : F) :
    QPoly.eval (Div14.pt a b d B C X Y) (Sj j) =
      QPoly.eval (Top5.uval5 a b d B C X Y) (BP.psiLit j) := by
  have hj' : j ∈ [1, 2] ∨ j ∈ [3, 4] := by
    simp at hj ⊢
    omega
  have hlen : ∀ t ∈ BP.psiLit j, t.1.length ≤ 30 := by
    intro t ht
    rcases hj' with h | h
    · exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp Div14.lenChk_ok j h) t ht)
    · exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp lenChk34_ok j h) t ht)
  rw [Sj, Univ.eval_substAll (Div14.pt a b d B C X Y) (n := 30) Div14.Lsub (BP.psiLit j)
    Div14.Lsub_pre]
  apply Univ.eval_congr
  intro t ht k hk
  have hk30 : k < 30 := by
    by_contra hc
    exact hk (List.getD_eq_default _ _ (by have := hlen t ht; omega))
  rw [Div14.applyAll_Lsub _ hk30, Div14.eval_sig _ _ _ _ _ _ _ hk30]

theorem Psi_eq_Sj {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) (a b d B C X Y : F)
    (hD : hessDet a b d X Y ≠ 0) :
    Psi a b d B C X Y j = QPoly.eval (Div14.pt a b d B C X Y) (Sj j) := by
  rw [eval_Sj hj, Div14.eval_psiLit' hj, Wt22.eval_psi4 hD hj]

end Field

theorem aeval_Psixy {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) (a b d B C : ℚ) (X₀ Y₀ : ℝ)
    (hD : hessDet (a : ℝ) b d X₀ Y₀ ≠ 0) :
    aeval ![X₀, Y₀] (Psixy j a b d B C) = Psi (a : ℝ) b d B C X₀ Y₀ j := by
  rw [Psixy, aeval_eval_vXY]
  exact (Psi_eq_Sj hj _ _ _ _ _ _ _ hD).symm

/-! ## The degenerate case `b = 0`, `a = d = 1` -/

/-- For `b = 0` and `a = d = 1` the Nahm equations give `x = y = 1/2`, so `ℚ(x, y) = ℚ`. -/
theorem degenerate_bound {a b d : ℚ} (hdeg : b = 0 ∧ a = 1 ∧ d = 1) {x y : ℝ}
    (hN1 : 1 - x = x ^ (a : ℝ) * y ^ (b : ℝ)) (hN2 : 1 - y = x ^ (b : ℝ) * y ^ (d : ℝ)) :
    FiniteDimensional ℚ (jointField x y) ∧ Module.finrank ℚ (jointField x y) ≤ 24 := by
  obtain ⟨rfl, rfl, rfl⟩ := hdeg
  simp only [Rat.cast_zero, Rat.cast_one, Real.rpow_zero, Real.rpow_one, mul_one, one_mul]
    at hN1 hN2
  have hx2 : x = algebraMap ℚ ℝ (1 / 2) := by
    rw [eq_ratCast]
    push_cast
    linarith
  have hy2 : y = algebraMap ℚ ℝ (1 / 2) := by
    rw [eq_ratCast]
    push_cast
    linarith
  have hbot : jointField x y = ⊥ := by
    show IntermediateField.adjoin ℚ ({x, y} : Set ℝ) = ⊥
    rw [IntermediateField.adjoin_eq_bot_iff]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz
    · rw [hz]
      exact IntermediateField.mem_bot.mpr ⟨1 / 2, hx2.symm⟩
    · rw [hz]
      exact IntermediateField.mem_bot.mpr ⟨1 / 2, hy2.symm⟩
  have h1 : Module.finrank ℚ (jointField x y) = 1 := by
    rw [hbot]
    exact IntermediateField.finrank_bot
  exact ⟨Module.finite_of_finrank_pos (by rw [h1]; norm_num), by rw [h1]; norm_num⟩

/-! ## The three remaining cases -/

/-- The data of Theorem 4.1 with `λ₁ = r`, outside the degenerate case, together with an
irreducible factor `G` of `f_r` that vanishes at the Nahm point. -/
def CaseHyp (a b d B C r : ℚ) (x y : ℝ) (G : MvPolynomial (Fin 2) ℚ) : Prop :=
  0 < a ∧ 0 < a * d - b ^ 2 ∧ ¬ (b = 0 ∧ a = 1 ∧ d = 1) ∧
    x ∈ Set.Ioo (0 : ℝ) 1 ∧ y ∈ Set.Ioo (0 : ℝ) 1 ∧
    1 - x = x ^ (a : ℝ) * y ^ (b : ℝ) ∧ 1 - y = x ^ (b : ℝ) * y ^ (d : ℝ) ∧
    lamAt a b d B C x y 1 = r ∧ lamAt a b d B C x y 2 = 0 ∧ lamAt a b d B C x y 3 = 0 ∧
    lamAt a b d B C x y 4 = 0 ∧
    Irreducible G ∧ G ∣ fr a b d B C r ∧ aeval ![x / (1 - x), y / (1 - y)] G = 0

/-- The conclusion of Theorem 4.1. -/
def Bound24 (x y : ℝ) : Prop :=
  FiniteDimensional ℚ (jointField x y) ∧ Module.finrank ℚ (jointField x y) ≤ 24

/-- **The case `j = 3`**: `G` divides `Ψ₂` but not `Ψ₃` (width Lemma 4.13 and Corollary 4.25). -/
def CaseJ3 : Prop :=
  ∀ (a b d B C r : ℚ) (x y : ℝ) (G : MvPolynomial (Fin 2) ℚ), CaseHyp a b d B C r x y G →
    G ∣ Psixy 2 a b d B C → ¬ G ∣ Psixy 3 a b d B C → Bound24 x y

/-- **The case `j = 4`**: `G` divides `Ψ₂` and `Ψ₃` but not `Ψ₄` (Lemma 4.13, Proposition 4.18
and Theorem 4.17). -/
def CaseJ4 : Prop :=
  ∀ (a b d B C r : ℚ) (x y : ℝ) (G : MvPolynomial (Fin 2) ℚ), CaseHyp a b d B C r x y G →
    G ∣ Psixy 2 a b d B C → G ∣ Psixy 3 a b d B C → ¬ G ∣ Psixy 4 a b d B C → Bound24 x y

/-- **A common component**: `G` divides `Ψ₂`, `Ψ₃` and `Ψ₄` (Theorem 4.19 and Proposition 4.18). -/
def CaseCommon : Prop :=
  ∀ (a b d B C r : ℚ) (x y : ℝ) (G : MvPolynomial (Fin 2) ℚ), CaseHyp a b d B C r x y G →
    G ∣ Psixy 2 a b d B C → G ∣ Psixy 3 a b d B C → G ∣ Psixy 4 a b d B C → Bound24 x y

/-- **Theorem 4.1 from the three cases with `G ∣ Ψ₂`.** -/
theorem initial_bound_of_cases (h3 : CaseJ3) (h4 : CaseJ4) (hc : CaseCommon) :
    InitialBoundStatement := by
  unfold InitialBoundStatement
  intro a b d B C ha hΔ x y hx hy hN1 hN2 hr hlam
  obtain ⟨r, h1⟩ := hr
  have h2 : lamAt a b d B C x y 2 = 0 := hlam 2 (by simp)
  have h3' : lamAt a b d B C x y 3 = 0 := hlam 3 (by simp)
  have h4' : lamAt a b d B C x y 4 = 0 := hlam 4 (by simp)
  by_cases hdeg : b = 0 ∧ a = 1 ∧ d = 1
  · exact degenerate_bound hdeg hN1 hN2
  obtain ⟨G, hG, hGf, hGP⟩ := exists_component ha hΔ hdeg hx hy h1
  have hyp : CaseHyp a b d B C r x y G :=
    ⟨ha, hΔ, hdeg, hx, hy, hN1, hN2, h1, h2, h3', h4', hG, hGf, hGP⟩
  by_cases g2 : G ∣ Psixy 2 a b d B C
  · by_cases g3 : G ∣ Psixy 3 a b d B C
    · by_cases g4 : G ∣ Psixy 4 a b d B C
      · exact hc a b d B C r x y G hyp g2 g3 g4
      · exact h4 a b d B C r x y G hyp g2 g3 g4
    · exact h3 a b d B C r x y G hyp g2 g3
  · rw [Psixy_two] at g2
    exact bound_j2 ha hΔ hx hy h1 h2 (fr_ne_zero ha hΔ hdeg) hG hGf hGP g2

end NahmDR.D24
