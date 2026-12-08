import NahmDR.Rep14Defs

/-!
# Row U1.repeated.int: the census at the representative `(4, 6, 4)` (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Propositions 14.11,
14.12 and 14.15 at the representative `(4, 6, 4)` (root of multiplicity three, local length
five): all `343` fibres pass `Rep14.leavesOK` on the leaves of `Elim14.solve` or of
`DU14.refine4`; the three mixed fibres of `Mix14.mixEnts` carry the quadratic point.
-/

namespace NahmDR.Rep14

theorem rep_ok2 : repOK 4 6 4 = true := by native_decide

end NahmDR.Rep14
