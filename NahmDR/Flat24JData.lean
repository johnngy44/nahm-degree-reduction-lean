import NahmDR.Flat24JDefs

/-!
# The flat fibres: the Jacobian census, evaluated

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 15.15.
The census `jacOK` of `Flat24JDefs.lean`, evaluated by compiled code (`native_decide`).
-/

namespace NahmDR

namespace Con24

/-- **The Jacobian census of the flat fibres.** -/
theorem jacOK_ok : jacOK = true := by native_decide

end Con24

end NahmDR
