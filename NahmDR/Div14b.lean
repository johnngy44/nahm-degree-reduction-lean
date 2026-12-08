import NahmDR.Div14bData
import NahmDR.Div14

/-!
# The divided form of `Ψ₃` (Section 14, the valuation analysis at a centre)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.1.

**Statement (`psi3_div`).** For `a, b, d, B, C, X, Y` in a field of characteristic zero with
`D = (a + X)(d + Y) - b² ≠ 0`,

  `Ψ₃ = 2652/25 Ψ₁³ + D Ψ₁² · (138/5 A_G) + D² Ψ₁ V_G + D³ J₃`

with the polynomials `A_G` (`Div14.AG`), `V_G`, `J₃` (`Div14b.VG`, `Div14b.J3`) of `7`-integral
coefficients (`Div14Data.intChk_ok`, `intChk3_ok`) evaluated at the point.

**Proof.** As for `Div14.psi2_div`: `Ψ₃` is the universal `BP.psiLit 3` at the universal point.
The universal polynomial is the sum of its seven chunks (`eval_split`); each chunk, substituted
into the seven variables, is the data polynomial `k3Strᵢ` (`chunkOkᵢ`); their sum `S3` is the
right side (`div3Chk_ok`).
-/

namespace NahmDR.Div14b

open QPoly Calc Univ NahmDR.Div14

section General

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Splitting a polynomial by a key.** -/
theorem eval_split (v : ℕ → R) (κ : Mon → ℕ) (n : ℕ) (hκ : ∀ m, κ m < n) :
    ∀ p : QPoly, eval v p = ∑ i ∈ Finset.range n, eval v (p.filter fun t => κ t.1 == i)
  | [] => by simp
  | (m, c) :: p => by
    rw [eval_cons, eval_split v κ n hκ p]
    have e : ∀ i ∈ Finset.range n, eval v (((m, c) :: p).filter fun t => κ t.1 == i) =
        (if κ m = i then algebraMap ℚ R c * evalMon v m else 0) +
          eval v (p.filter fun t => κ t.1 == i) := by
      intro i _
      by_cases h : κ m = i
      · rw [List.filter_cons_of_pos (by simp [h]), eval_cons, if_pos h]
      · rw [List.filter_cons_of_neg (by simp [h]), if_neg h, zero_add]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq,
      if_pos (Finset.mem_range.mpr (hκ m))]

theorem eval_chunks (v : ℕ → R) :
    eval v (BP.psiLit 3) = ∑ i ∈ Finset.range 7, eval v (chunk3 i) :=
  eval_split v key3 7 key3_lt (BP.psiLit 3)

/-- A checked chunk. -/
theorem eval_chunk {p q : QPoly} (h : (normalize (padM 37 (sub p q))).isEmpty = true)
    (v : ℕ → R) : eval v p = eval v q := by
  have h0 : normalize (padM 37 (sub p q)) = [] := List.isEmpty_iff.mp h
  have e := eval_normalize v (padM 37 (sub p q))
  rw [h0, eval_nil, eval_padM, eval_sub] at e
  exact sub_eq_zero.mp e.symm

/-- `Ψ₃` in the seven variables, chunk by chunk. -/
theorem eval_S3 (v : ℕ → R) :
    eval v S3 = ∑ i ∈ Finset.range 7, eval v (substAll Lsub (chunk3 i)) := by
  rw [S3, TData.eval_bsum]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.sum_range_succ,
    Finset.sum_range_zero]
  rw [eval_chunk chunkOk0 v, eval_chunk chunkOk1 v, eval_chunk chunkOk2 v, eval_chunk chunkOk3 v,
    eval_chunk chunkOk4 v, eval_chunk chunkOk5 v, eval_chunk chunkOk6 v]
  ring

end General

section Field

variable {F : Type*} [Field F] [CharZero F]

/-- **Substitution keeps the values** (`Ψ₃`). -/
theorem eval_subst_psi3 (a b d B C X Y : F) :
    eval (pt a b d B C X Y) S3 = eval (Top5.uval5 a b d B C X Y) (BP.psiLit 3) := by
  rw [eval_S3, eval_chunks]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_substAll (pt a b d B C X Y) (n := 30) Lsub (chunk3 i) Lsub_pre]
  apply eval_congr
  intro t ht k hk
  have ht' : t ∈ BP.psiLit 3 := (List.mem_filter.mp ht).1
  have hlen : t.1.length ≤ 30 := of_decide_eq_true (List.all_eq_true.mp lenChk3_ok t ht')
  have hk30 : k < 30 := by
    by_contra hc
    exact hk (List.getD_eq_default _ _ (by omega))
  rw [applyAll_Lsub _ hk30, eval_sig _ _ _ _ _ _ _ hk30]

theorem psi_three (a b d B C X Y : F) (hD : hessDet a b d X Y ≠ 0) :
    Psi a b d B C X Y 3 = eval (pt a b d B C X Y) S3 := by
  have hj4 : (3 : ℕ) ∈ [1, 2, 3, 4] := by decide
  rw [eval_subst_psi3, eval_psiLit' hj4, Wt22.eval_psi4 hD hj4]

/-- **The divided form of `Ψ₃`.** -/
theorem psi3_div (a b d B C X Y : F) (hD : hessDet a b d X Y ≠ 0) :
    Psi a b d B C X Y 3 = 2652 / 25 * Psi a b d B C X Y 1 ^ 3 +
      hessDet a b d X Y * Psi a b d B C X Y 1 ^ 2 * (138 / 5 * eval (pt a b d B C X Y) AG) +
        hessDet a b d X Y ^ 2 * Psi a b d B C X Y 1 * eval (pt a b d B C X Y) VG +
          hessDet a b d X Y ^ 3 * eval (pt a b d B C X Y) J3 := by
  have e := eval_chunk div3Chk_ok (pt a b d B C X Y)
  have e1 : algebraMap ℚ F (2652 / 25) = 2652 / 25 := by rw [map_div₀, map_ofNat, map_ofNat]
  have e2 : algebraMap ℚ F (138 / 5) = 138 / 5 := by rw [map_div₀, map_ofNat, map_ofNat]
  simp only [rhs3, R1sq, Dq2, Dq3, eval_add, eval_smul, eval_mul, eval_Dq, e1, e2] at e
  rw [psi_three a b d B C X Y hD, psi_one a b d B C X Y hD, e]
  ring

end Field

end NahmDR.Div14b
