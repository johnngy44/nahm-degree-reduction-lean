import NahmDR.Con24LDefs

/-!
# The conic census: the literals of `P₁`, `P₂` and of the minor

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 17. The
checks `chkP 1`, `chkP 2` and `chkQ` of `Con24LDefs.lean`, evaluated by compiled code
(`native_decide`).
-/

namespace NahmDR

namespace Con24

theorem chkP1_ok : chkP 1 sP1 = true := by native_decide

theorem chkP2_ok : chkP 2 sP2 = true := by native_decide

theorem chkQ_ok : chkQ = true := by native_decide

end Con24

end NahmDR
