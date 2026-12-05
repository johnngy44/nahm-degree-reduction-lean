import NahmDR.Norm22Defs

/-!
# The normal census of Lemma 22.3: the sum family

"Classification of symmetric rank-two modular Nahm sums" (arXiv:2611.12868), Section 22.5.
The generic checks of the sum family and the census of its 13 curve fibres, 400 directions
each, by `native_decide` (about a quarter of an hour). The three families are in three files, so
that `lake` can build them at the same time.
-/

namespace NahmDR.Norm22

/-- **The sum family**: the generic checks, and for each of the 13 fibres the unit coefficient
of phase A and a checked derivation for each of the 400 directions. -/
theorem famAll_sum : famAll false famSum sumFibs = true := by native_decide

end NahmDR.Norm22
