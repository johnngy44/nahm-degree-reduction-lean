import NahmDR.Uch24Defs

/-!
# The determinant-unit chart: the checks

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 17 and 20.2.
The checks `ucChk` of `Uch24Defs.lean` (`chartN j` computed once for each `j`), evaluated by
compiled code (`native_decide`).
-/

namespace NahmDR

namespace Con24

theorem ucChk_ok : ucChk = true := by native_decide

end Con24

end NahmDR
