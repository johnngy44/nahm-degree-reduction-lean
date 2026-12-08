import NahmDR.Rep14Defs

/-!
# Row U1.repeated.int: the census at the representative `(1, 3, 5)` (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Propositions 14.11
and 14.12 at the representative `(1, 3, 5)` (root of multiplicity two, local length four): all
`343` fibres pass `Rep14.leavesOK` on the leaves of `Elim14.solve` or of `DU14.refine4`.
-/

namespace NahmDR.Rep14

theorem rep_ok1 : repOK 1 3 5 = true := by native_decide

end NahmDR.Rep14
