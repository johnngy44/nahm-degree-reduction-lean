import NahmDR.Div14Data

/-!
# The divided form of `Ψ₂` (Section 14, the single-point test)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
The single-point test uses `Ψ₂` in the divided form

  `Ψ₂ = 36/5 Ψ₁² + D Ψ₁ A_G + D² J₂`,   `D = (a + X)(d + Y) - b²`,

with polynomials `A_G` (79 terms) and `J₂` (3124 terms) in `a, b, d, B, C, X, Y` whose
coefficients are `7`-integral.

**Statement (`psi2_div`).** For `a, b, d, B, C, X, Y` in a field of characteristic zero with
`D ≠ 0`, `Ψ₂ = 36/5 Ψ₁² + D Ψ₁ A_G(…) + D² J₂(…)`, and `Ψ₁ = R₁(…)` (`psi_one`).

**Proof.** `Ψⱼ` is the universal polynomial `BP.psiLit j` at the universal point `Top5.uval5`
(`Wt22.eval_psi4`, `BP.psiLit_ok`). Substituting for the universal variables their values as
polynomials in the seven variables (`sig`: `D`, `d + Y`, `-b`, `a + X`, `B`, `C`, `P_k(X)`,
`P_k(Y)`; the seven variables are numbered `30, …, 36`) gives `R₁` and `S₂` with the same values
(`eval_subst_psi`), and one compiled run checks the polynomial identity
`S₂ = 36/5 R₁² + D R₁ A_G + D² J₂` (`divChk_ok`). `A_G`, `J₂` are data (a term is
`i^e.i^e…:p/q`; terms are separated by `;`).
-/

namespace NahmDR.Div14

open QPoly Calc Univ

/-! ## Values -/

section General

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem evalMonAux_append_zeros (v : ℕ → R) (k : ℕ) :
    ∀ (m : Mon) (i : ℕ), evalMonAux v i (m ++ List.replicate k 0) = evalMonAux v i m
  | [], i => by simp [evalMonAux_replicate, evalMonAux]
  | e :: m, i => by
    simp only [List.cons_append, evalMonAux, evalMonAux_append_zeros v k m (i + 1)]

theorem eval_padM (v : ℕ → R) (n : ℕ) : ∀ p : QPoly, eval v (padM n p) = eval v p
  | [] => rfl
  | (m, c) :: p => by
    show algebraMap ℚ R c * evalMon v (m ++ List.replicate (n - m.length) 0) +
        eval v (padM n p) = algebraMap ℚ R c * evalMon v m + eval v p
    rw [evalMon, evalMon, evalMonAux_append_zeros, eval_padM v n p]

/-- `BP.psiLit j` has the values of `Wt22.psi4s j`. -/
theorem eval_psiLit' {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) (w : ℕ → R) :
    eval w (BP.psiLit j) = eval w (get Wt22.psi4s j) := by
  have h := List.all_eq_true.mp BP.psiLit_ok j hj
  have h0 : normalize (sub (BP.psiLit j) (get Wt22.psi4s j)) = [] := List.isEmpty_iff.mp h
  have e := eval_normalize w (sub (BP.psiLit j) (get Wt22.psi4s j))
  rw [h0, eval_nil, eval_sub] at e
  exact sub_eq_zero.mp e.symm

theorem applyAll_map (v : ℕ → R) (σ : ℕ → QPoly) :
    ∀ (l : List ℕ) (k : ℕ), k ∈ l → applyAll v (l.map fun i => (i, σ i)) k = eval v (σ k)
  | [], k, hk => by simp at hk
  | i :: l, k, hk => by
    rw [List.map_cons, applyAll, Function.update_apply]
    by_cases h : k = i
    · rw [if_pos h, h]
    · rw [if_neg h]
      exact applyAll_map v σ l k ((List.mem_cons.mp hk).resolve_left h)

theorem applyAll_Lsub (v : ℕ → R) {k : ℕ} (hk : k < 30) : applyAll v Lsub k = eval v (sig k) :=
  applyAll_map v sig (List.range 30) k (List.mem_range.mpr hk)

theorem Lsub_pre : ∀ is ∈ Lsub, is.1 < 30 ∧ ∀ t ∈ is.2, ∀ k < 30, t.1.getD k 0 = 0 := by
  intro is h
  have h1 := List.all_eq_true.mp substChk_ok is h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h1
  exact ⟨h1.1, fun t ht k hk => h1.2 t ht k hk⟩

end General

section Field

variable {F : Type*} [Field F] [CharZero F]

/-- The point: the variables `30, …, 36` are `a, b, d, B, C, X, Y`. -/
def pt (a b d B C X Y : F) (i : ℕ) : F :=
  if i = 30 then a else if i = 31 then b else if i = 32 then d else if i = 33 then B else
    if i = 34 then C else if i = 35 then X else if i = 36 then Y else 0

theorem eval_Dq (a b d B C X Y : F) : eval (pt a b d B C X Y) Dq = hessDet a b d X Y := by
  simp [Dq, eval_sub, eval_mul, eval_add, eval_var, pt, hessDet]
  ring

theorem eval_evalPQ' (w : ℕ → F) (nv k : ℕ) (u : QPoly) :
    eval w (evalPQ nv k u) = evalP k (eval w u) := by
  rw [evalPQ, eval_hornerQ, evalP_eq_hornerVal]

theorem eval_sig (a b d B C X Y : F) {i : ℕ} (hi : i < 30) :
    eval (pt a b d B C X Y) (sig i) = Top5.uval5 a b d B C X Y i := by
  interval_cases i <;>
    simp [sig, Top5.uval5, eval_Dq, eval_add, eval_neg, eval_var, eval_evalPQ', pt]

/-- **Substitution keeps the values.** -/
theorem eval_subst_psi {j : ℕ} (hj : j ∈ [1, 2]) (a b d B C X Y : F) :
    eval (pt a b d B C X Y) (substAll Lsub (BP.psiLit j)) =
      eval (Top5.uval5 a b d B C X Y) (BP.psiLit j) := by
  rw [eval_substAll (pt a b d B C X Y) (n := 30) Lsub (BP.psiLit j) Lsub_pre]
  apply eval_congr
  intro t ht k hk
  have hlen : t.1.length ≤ 30 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp lenChk_ok j hj) t ht)
  have hk30 : k < 30 := by
    by_contra hc
    exact hk (List.getD_eq_default _ _ (by omega))
  rw [applyAll_Lsub _ hk30, eval_sig _ _ _ _ _ _ _ hk30]

theorem psi_eq {j : ℕ} (hj : j ∈ [1, 2]) (a b d B C X Y : F) (hD : hessDet a b d X Y ≠ 0) :
    Psi a b d B C X Y j = eval (pt a b d B C X Y) (substAll Lsub (BP.psiLit j)) := by
  have hj4 : j ∈ [1, 2, 3, 4] := by
    rcases List.mem_cons.mp hj with h | h
    · rw [h]; decide
    · rw [List.mem_singleton.mp h]; decide
  rw [eval_subst_psi hj, eval_psiLit' hj4, Wt22.eval_psi4 hD hj4]

theorem psi_one (a b d B C X Y : F) (hD : hessDet a b d X Y ≠ 0) :
    Psi a b d B C X Y 1 = eval (pt a b d B C X Y) R1 := by
  rw [R1, eval_normalize, eval_padM]
  exact psi_eq (by simp) a b d B C X Y hD

theorem psi_two (a b d B C X Y : F) (hD : hessDet a b d X Y ≠ 0) :
    Psi a b d B C X Y 2 = eval (pt a b d B C X Y) S2 :=
  psi_eq (by simp) a b d B C X Y hD

/-- **The divided form of `Ψ₂`.** -/
theorem psi2_div (a b d B C X Y : F) (hD : hessDet a b d X Y ≠ 0) :
    Psi a b d B C X Y 2 = 36 / 5 * Psi a b d B C X Y 1 ^ 2 +
      hessDet a b d X Y * Psi a b d B C X Y 1 * eval (pt a b d B C X Y) AG +
        hessDet a b d X Y ^ 2 * eval (pt a b d B C X Y) J2 := by
  have h0 : normalize (padM 37 (sub S2 rhs2)) = [] := List.isEmpty_iff.mp divChk_ok
  have e := eval_normalize (pt a b d B C X Y) (padM 37 (sub S2 rhs2))
  rw [h0, eval_nil, eval_padM, eval_sub] at e
  have e36 : algebraMap ℚ F (36 / 5) = 36 / 5 := by rw [map_div₀, map_ofNat, map_ofNat]
  simp only [rhs2, eval_add, eval_smul, eval_mul, eval_Dq, e36] at e
  rw [psi_two a b d B C X Y hD, psi_one a b d B C X Y hD]
  linear_combination -e

end Field

end NahmDR.Div14
