import NahmDR.QuintTTab

/-!
# Family T: the quintic minimal polynomial (identities)

Row E1a.T of Table 6 (Section 7 of the paper). The definitions and the `native_decide` tables are
in `QuintTTab.lean`. `F_T` gives `[K : ℚ] ≤ 5` (`FamilyOne.famT_finrank_le_five`). If
`[K : ℚ] = 5`, the minimal polynomial `μ ∈ ℤ[X]` of `X` is `F_T / c₅` (`c₅ = 1/12 - r`), and
`12 F_T = W + (1 - 12 r) H` coefficientwise (`cT_rel`), so

  `μ = H + ψ · W`,   `ψ = 1/(1 - 12 r)`,

and after scaling the shifts by `l` (`B̂ = l B`, `Ĉ = l C`), `μ = H + ψ · W_l` with
`W_l = Wf h B̂ Ĉ l`, `ψ = 1/((1 - 12 r) l²)` (`Wf_scale`). The identities `idI`, `idII` are used in
the matrix-pole chart.
-/

set_option linter.unusedSectionVars false

namespace NahmDR

namespace QuintT

open Polynomial FPoly Residue7 QPoly FamilyT

section Coeffs

variable {R : Type*} [CommRing R]

theorem map_Hf {S : Type*} [CommRing S] (f : R →+* S) (h : R) {i : ℕ} (hi : i ≤ 5) :
    f (Hf h i) = Hf (f h) i := by
  interval_cases i <;> simp [Hf, map_ofNat]

theorem map_Wf {S : Type*} [CommRing S] (f : R →+* S) (h B C l : R) {i : ℕ} (hi : i ≤ 5) :
    f (Wf h B C l i) = Wf (f h) (f B) (f C) (f l) i := by
  interval_cases i <;> simp [Wf, map_ofNat]

end Coeffs

/-- Scaling the shifts: `l² W(h, B, C) = W(h, l B, l C)` (with the scale variable `l`). -/
theorem Wf_scale {F : Type*} [Field F] (h B C l : F) {i : ℕ} (hi : i ≤ 5) :
    l ^ 2 * Wf h B C 1 i = Wf h (l * B) (l * C) l i := by
  interval_cases i <;> simp only [Wf] <;> ring

/-- The coefficients of `F_T` by index. -/
noncomputable def cTf (h B C r : ℚ) : ℕ → ℚ
  | 0 => FamilyOne.cT0 h B C r
  | 1 => FamilyOne.cT1 h B C r
  | 2 => FamilyOne.cT2 h B C r
  | 3 => FamilyOne.cT3 h B C r
  | 4 => FamilyOne.cT4 h B C r
  | 5 => FamilyOne.cT5 h B C r
  | _ => 0

/-- `12 F_T = W + (1 - 12 r) H`, coefficientwise. -/
theorem cT_rel (h B C r : ℚ) {i : ℕ} (hi : i ≤ 5) :
    12 * cTf h B C r i = Wf h B C 1 i + (1 - 12 * r) * Hf h i := by
  interval_cases i <;>
    simp only [cTf, Wf, Hf, FamilyOne.cT0, FamilyOne.cT1, FamilyOne.cT2, FamilyOne.cT3,
      FamilyOne.cT4, FamilyOne.cT5] <;> ring

theorem FTpoly_coeff (h B C r : ℚ) {i : ℕ} (hi : i ≤ 5) :
    (FamilyOne.FTpoly h B C r).coeff i = cTf h B C r i := by
  interval_cases i <;> simp [FamilyOne.FTpoly, cTf, coeff_X, coeff_X_pow, coeff_C]

/-- The two identities of the matrix-pole chart (`Y = 1 + X`). -/
theorem idI (h B C r : ℚ) :
    h ^ 2 * (FamilyOne.cT3 h B C r - 4 * FamilyOne.cT4 h B C r + 10 * FamilyOne.cT5 h B C r)
      + (FamilyOne.cT1 h B C r - 2 * FamilyOne.cT2 h B C r + 3 * FamilyOne.cT3 h B C r
        - 4 * FamilyOne.cT4 h B C r + 5 * FamilyOne.cT5 h B C r)
      + h ^ 4 * FamilyOne.cT5 h B C r = h ^ 3 * (4 * h - 1) * (h - 1) / 12 := by
  simp only [FamilyOne.cT1, FamilyOne.cT2, FamilyOne.cT3, FamilyOne.cT4, FamilyOne.cT5]
  ring

theorem idII (h B C r : ℚ) :
    h ^ 4 * (FamilyOne.cT4 h B C r - 5 * FamilyOne.cT5 h B C r)
      + h ^ 2 * (FamilyOne.cT2 h B C r - 3 * FamilyOne.cT3 h B C r + 6 * FamilyOne.cT4 h B C r
        - 10 * FamilyOne.cT5 h B C r)
      + (FamilyOne.cT0 h B C r - FamilyOne.cT1 h B C r + FamilyOne.cT2 h B C r
        - FamilyOne.cT3 h B C r + FamilyOne.cT4 h B C r - FamilyOne.cT5 h B C r)
      = h ^ 4 * (h - 1) * (h - 4) / 12 := by
  simp only [FamilyOne.cT0, FamilyOne.cT1, FamilyOne.cT2, FamilyOne.cT3, FamilyOne.cT4,
    FamilyOne.cT5]
  ring

theorem quintL_getD (h b c l ψ : ZMod 7) {n : ℕ} (hn : n ≤ 5) :
    (quintL h b c l ψ).getD n 0 = Hf h n + ψ * Wf h b c l n := by
  interval_cases n <;> simp [quintL]

theorem quintL_length (h b c l ψ : ZMod 7) : (quintL h b c l ψ).length = 6 := rfl

theorem mem_seven (ψ : ZMod 7) : ψ ∈ [(0 : ZMod 7), 1, 2, 3, 4, 5, 6] := by
  revert ψ
  decide

theorem caseI_table (h b c ψ : ZMod 7) (hbc : b ≠ 0 ∨ c ≠ 0) :
    caseOK (quintL h b c 0 ψ) (topsT h b c) = true := by
  have hr := caseI_rows h b c hbc
  simp only [caseIrow] at hr
  exact List.all_eq_true.mp hr ψ (mem_seven ψ)

theorem topdeg_of {Q : QPoly} {D : ℕ} (h : (Q.all fun t => decide (deg45 0 t.1 ≤ D)) = true) :
    ∀ t ∈ Q, deg45 0 t.1 ≤ D := by
  intro t ht
  have h1 := List.all_eq_true.mp h t ht
  simpa using h1

end QuintT

end NahmDR
