import NahmDR.Flat24LDefs

/-!
# The flat fibres: the exact loci, evaluated

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 15.13.
The check `locusOK` of `Flat24LDefs.lean`, evaluated by compiled code (`native_decide`).
-/

namespace NahmDR

namespace Con24

/-- **The exact loci.** -/
theorem locusOK_ok : locusOK = true := by native_decide

end Con24

end NahmDR
