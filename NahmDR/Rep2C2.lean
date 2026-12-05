import NahmDR.Rep2Defs

/-!
# Row E1b.u.int: the two-norm census at `(1, 5, 6)` (Section 11)

All `343` fibres of the repeated residue `(1, 5, 6)` pass `Rep2.leavesOK2` on the leaves of
`Elim14.solve` or of `DU14.refine4`.
-/

namespace NahmDR.Rep2

theorem rep2_ok2 : repOK2 ((1 : ℕ) : ZMod 7) ((5 : ℕ) : ZMod 7) ((6 : ℕ) : ZMod 7) = true := by
  native_decide

end NahmDR.Rep2
