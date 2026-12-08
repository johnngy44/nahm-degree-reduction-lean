import NahmDR.Con24Defs

/-!
# The conic chart of the integral zero-cubic rows: the check for `j = 2`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 17. The
Boolean check `conOne 2` of `Con24Defs.lean`, evaluated by compiled code (`native_decide`).
-/

namespace NahmDR

namespace Con24

theorem conOne2 : conOne 2 = true := by native_decide

end Con24

end NahmDR
