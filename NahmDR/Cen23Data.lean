import NahmDR.Cen23Defs

/-!
# The leading census of Lemma 23.8: the check

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.8.
`census23All_ok` runs the census of `Cen23Defs.lean`: for each of the 147 matrix residues of
`M23`, the 8 directions and the 7 values of `ρ`, the fibre is one of the 81 curve fibres of
`curveFibs23`, or its derivation is accepted by the checker of `Deriv7.lean` and ends with the
constant `1` (no determinant-unit residue point) or with `X - x₀`, `Y - y₀` (one point).

The proof is `native_decide`: besides Lean's kernel it trusts the Lean compiler.
-/

namespace NahmDR

namespace Cen23

/-- A look at the first 112 fibres (not part of the proof). The Python prototype gives
`([106, 4, 2, 0, 0, 0, 0], [])`: 106 fibres without a point, 4 with one point, 2 curve fibres,
and no fibre whose derivation is missing or rejected. -/
def probe : List ℕ × List (List ℕ) := stats23Of Cen22.cp0 ((fibs23Of 0).take 112)

#eval probe

theorem census23All_ok : census23All = true := by
  native_decide

end Cen23

end NahmDR
