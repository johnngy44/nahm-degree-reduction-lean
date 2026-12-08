import NahmDR.Norm23Defs

/-!
# The normal census of Lemma 23.8: the dual-sum family

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.8.
The generic checks of the dual-sum family (as in `Norm22Dual.lean`) and the census of its 10 non-flat
curve fibres of Lemma 23.8, 400 directions each, by `native_decide`.
-/

namespace NahmDR.Norm23

open Norm22

/-- **The dual-sum family**: the generic checks, and for each of the 10 fibres the unit coefficient of
phase A and a checked derivation for each of the 400 directions. -/
theorem famAll_dual23 : famAll true famDual dualFibs23 = true := by native_decide

end NahmDR.Norm23
