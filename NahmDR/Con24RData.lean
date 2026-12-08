import NahmDR.Con24RDefs

/-!
# The chart `R1`: the census, evaluated

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 15.6(iii).
The census `r1OK` of `Con24RDefs.lean`, evaluated by compiled code (`native_decide`).
-/

namespace NahmDR

namespace Con24

theorem r1OK_ok : r1OK = true := by native_decide

end Con24

end NahmDR
