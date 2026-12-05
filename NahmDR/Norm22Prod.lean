import NahmDR.Norm22Defs

/-!
# The normal census of Lemma 22.3: the product family

"Classification of symmetric rank-two modular Nahm sums" (arXiv:2611.12868), Section 22.5.
The generic checks of the product family and the census of its 8 curve fibres, 400 directions
each, by `native_decide` (about a quarter of an hour).
-/

namespace NahmDR.Norm22

/-- **The product family**: the generic checks, and for each of the 8 fibres the unit
coefficient of phase A and a checked derivation for each of the 400 directions. -/
theorem famAll_prod : famAll false famProd prodFibs = true := by native_decide

end NahmDR.Norm22
