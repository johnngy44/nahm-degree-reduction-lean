import NahmDR.TPoleGamDefs

/-!
# Theorem 11.16: the gamma family with `α = 5`

One `native_decide` (`Sec16.famAllG`): the generic checks of the family `famGam 5` (the base
point is exact up to the constant term `7 c₂` of the third equation, which is moved to the
coordinate `u`), phase A, and for each of the 343 directions `(0, c₂, c₃, c₅, 0)` a checked
derivation of the rows `1, 2, 3` ending with `1`, with a radical of degree at most `1`, or with
a radical of degree `2` for which the two norm conditions fail.
-/

namespace NahmDR.Sec16

theorem famAllG_5 : famAllG 7 false 5 = true := by native_decide

end NahmDR.Sec16
