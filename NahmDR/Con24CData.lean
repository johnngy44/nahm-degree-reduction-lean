import NahmDR.Con24CDefs

/-!
# The conic census: the check

"Classification of symmetric rank-two modular Nahm sums" (arXiv:2611.12868), Section 17. The
census `censusOK` of `Con24CDefs.lean` (`19551` residue data), evaluated by compiled code
(`native_decide`).
-/

namespace NahmDR

namespace Con24

theorem censusOK_ok : censusOK = true := by native_decide

end Con24

end NahmDR
