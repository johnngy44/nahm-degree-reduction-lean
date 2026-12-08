import NahmDR.Con24L2Defs

/-!
# The conic census: the literals of `P₃` and of `H₃`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 15 and 17.
The check `chkB 3` of `Con24L2Defs.lean` (the literals `sP3` of `Con24LDefs.chkWith` and `sH3`
of `Con24L2Defs.chk2With`, with one computation of `H₃`), evaluated by compiled code
(`native_decide`).
-/

namespace NahmDR

namespace Con24

theorem chkB3_ok : chkB 3 sP3 sH3 = true := by native_decide

theorem chkP3_ok : chkP 3 sP3 = true := (chkB_facts chkB3_ok).1

theorem chk2H3_ok : chk2With 3 (hP 3) sH3 = true := (chkB_facts chkB3_ok).2

end Con24

end NahmDR
