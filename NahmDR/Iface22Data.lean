import NahmDR.Iface22Defs

/-!
# The shallow and interface places: the checks, evaluated

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.2. The
Boolean checks of `Iface22Defs.lean`, evaluated by compiled code (`native_decide`). They concern
the table of coefficients of `C₁, …, C₄` and the small polynomial `W = HD`.
-/

namespace NahmDR

namespace Iface22

theorem ifaceChk_ok : ifaceChk = true := by native_decide

end Iface22

end NahmDR
