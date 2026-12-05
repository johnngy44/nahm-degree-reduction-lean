import NahmDR.Norm22Defs

/-!
# The normal census of Lemma 22.3: the dual-sum family

"Classification of symmetric rank-two modular Nahm sums" (arXiv:2611.12868), Section 22.5.
The generic checks of the dual-sum family and the census of its 11 curve fibres, 400 directions
each, by `native_decide` (about half an hour; the expansion of the five equations alone takes
nine minutes).
-/

namespace NahmDR.Norm22

/-- **The dual-sum family**: the generic checks, and for each of the 11 fibres the unit
coefficient of phase A and a checked derivation for each of the 400 directions. -/
theorem famAll_dual : famAll true famDual dualFibs = true := by native_decide

end NahmDR.Norm22
