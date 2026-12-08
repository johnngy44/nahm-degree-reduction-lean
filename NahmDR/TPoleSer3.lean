import NahmDR.TPoleData

/-!
# The full monomial list of `24·Fpole` (Section 11.24, Strassmann setup)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.24. The
principal part `Fprin24` is the sum of five explicit monomials (`FprinMonos`); together with the
269 error monomials (`Ecert`) they are the monomial list `allMonos` of `24·Fpole`
(`fpole_monoSum`). This is the algebraic identity underlying the power series `fSer = Σ termSeries`
whose zeros count the nonunit places.
-/

namespace NahmDR.Shift11

/-- The five monomials of `24·Fprin`:
`12 J² U² τ³ v³ − U² τ³ v³ − 12 h K² U³ τ³ v³ + 12 h K² U³ τ³ v⁴ + 24 R h U³ τ³ v⁴`. -/
def FprinMonos : List PMono :=
  [⟨12, 3, 2, 0, 3, 2, 0, 0⟩, ⟨-1, 3, 2, 0, 3, 0, 0, 0⟩, ⟨-12, 3, 3, 1, 3, 0, 2, 0⟩,
    ⟨12, 4, 3, 1, 3, 0, 2, 0⟩, ⟨24, 4, 3, 1, 3, 0, 0, 1⟩]

/-- The complete monomial list of `24·Fpole`: the five principal monomials and the 269 error ones. -/
def allMonos : List PMono := FprinMonos ++ Ecert

section Field

variable {F : Type*} [Field F] [CharZero F]

/-- `Fprin24` is the sum of its five monomials. -/
theorem Fprin24_eq (v U h τ J K R : F) :
    Fprin24 v U h τ J K R = (FprinMonos.map fun m => m.eval v U h τ J K R).sum := by
  simp only [FprinMonos, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, PMono.eval,
    Fprin24]
  push_cast
  ring

/-- **`24·Fpole` is the sum over `allMonos`.** -/
theorem fpole_monoSum (v U h τ J K R : F) :
    (allMonos.map fun m => m.eval v U h τ J K R).sum = 24 * Fpole v U h τ J K R := by
  rw [allMonos, List.map_append, List.sum_append, ← Fprin24_eq, pole_identity, E24]

end Field

end NahmDR.Shift11
