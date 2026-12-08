import NahmDR.UCen24Defs

/-!
# The determinant-unit census: the check

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 17 and 20.2.
The census `uCenOK` of `UCen24Defs.lean` over all `343` fibres `(B̄, C̄, r̄)`, with the rank test at
the twelve exceptional fibres, evaluated by compiled code (`native_decide`).
-/

namespace NahmDR

namespace Con24

namespace UC

theorem uCenOK_ok : uCenOK = true := by native_decide

end UC

end Con24

end NahmDR
