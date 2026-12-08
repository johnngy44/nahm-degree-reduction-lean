import NahmDR.Con24UDefs

/-!
# The conic chart: the check of the exact first two equations

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 17. The
check `uChk` of `Con24UDefs.lean`, evaluated by compiled code (`native_decide`).
-/

namespace NahmDR

namespace Con24

theorem uChk_ok : uChk = true := by native_decide

end Con24

end NahmDR
