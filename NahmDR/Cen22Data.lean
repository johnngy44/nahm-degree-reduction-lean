import NahmDR.Cen22Defs

/-!
# The leading census of Lemma 22.3: the check

`censusAll_ok` runs the census of `Cen22Defs.lean`: for each of the 100 regular matrix residues,
the 8 directions and the 7 values of `ρ`, the fibre is one of the 32 curve fibres of
`curveFibs`, or its derivation is accepted by the checker of `Deriv7.lean` and ends with the
constant `1` (no determinant-unit residue point) or with `X - x₀`, `Y - y₀` (one point).

`chartChk_ok` checks the side conditions of the substitution into the chart (`Cen22Defs.lean`).

The proofs are `native_decide`: besides Lean's kernel they trust the Lean compiler.
-/

namespace NahmDR

namespace Cen22

/-- A look at the first 112 fibres (not part of the proof). The Python prototype gives
`([104, 7, 1, 0, 0, 0, 0], [])`: 104 fibres without a point, 7 with one point, 1 curve fibre, and
no fibre whose derivation is missing or rejected. -/
def probe : List ℕ × List (List ℕ) := statsOf cp0 ((fibsOf 0).take 112)

#eval probe

theorem censusAll_ok : censusAll = true := by
  native_decide

theorem chartChk_ok : chartChk = true := by
  native_decide

end Cen22

end NahmDR
