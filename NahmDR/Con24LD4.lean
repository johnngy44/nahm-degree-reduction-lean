import NahmDR.Con24L2Defs

/-!
# The conic census: the literals of `P₄` and of `H₄`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 15 and 17.
The check `chkB 4` of `Con24L2Defs.lean` (the literals `sP4` of `Con24LDefs.chkWith` and `sH4`
of `Con24L2Defs.chk2With`, with one computation of `H₄`), evaluated by compiled code
(`native_decide`). This is the longest check: it computes the leading form `H₄` from `Ψ₄`.
-/

namespace NahmDR

namespace Con24

theorem chkB4_ok : chkB 4 sP4 sH4 = true := by native_decide

theorem chkP4_ok : chkP 4 sP4 = true := (chkB_facts chkB4_ok).1

theorem chk2H4_ok : chk2With 4 (hP 4) sH4 = true := (chkB_facts chkB4_ok).2

end Con24

end NahmDR
