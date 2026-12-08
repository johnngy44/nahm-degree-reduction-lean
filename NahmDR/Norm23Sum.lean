import NahmDR.Norm23Defs

/-!
# The normal census of Lemma 23.8: the sum family

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.8.
The generic checks of the sum family (as in `Norm22Sum.lean`) and the census of its 11 non-flat
curve fibres of Lemma 23.8, 400 directions each, by `native_decide`.
-/

namespace NahmDR.Norm23

open Norm22

/-- **The sum family**: the generic checks, and for each of the 11 fibres the unit coefficient of
phase A and a checked derivation for each of the 400 directions. -/
theorem famAll_sum23 : famAll false famSum sumFibs23 = true := by native_decide

end NahmDR.Norm23
