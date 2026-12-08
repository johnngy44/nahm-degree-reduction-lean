import NahmDR.Con24R2Defs

/-!
# The chart `R2`: the census, evaluated

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 15.5.
The census `r2OK` of `Con24R2Defs.lean`, evaluated by compiled code (`native_decide`).
-/

namespace NahmDR

namespace Con24

/-- **The `R2` census** (`49` shifts). -/
theorem r2OK_ok : r2OK = true := by native_decide

end Con24

end NahmDR
