import NahmDR.Int24Defs

/-!
# The second coefficient in powers of the determinant: the check

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 15. The
Boolean check of `Int24Defs.lean`, evaluated by compiled code (`native_decide`).
-/

namespace NahmDR

namespace Cusp24

theorem allChk2_ok : allChk2 = true := by native_decide

end Cusp24

end NahmDR
