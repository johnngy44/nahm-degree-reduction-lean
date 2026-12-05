import NahmDR.Rep2Defs

/-!
# Row E1b.u.int: the two-norm census at `(1, 3, 5)` (Section 11)

All `343` fibres of the repeated residue `(1, 3, 5)` pass `Rep2.leavesOK2` on the leaves of
`Elim14.solve` or of `DU14.refine4`; the cap is four there and at `(1, 5, 6)`.
-/

namespace NahmDR.Rep2

theorem rep2_ok1 : repOK2 ((1 : ℕ) : ZMod 7) ((3 : ℕ) : ZMod 7) ((5 : ℕ) : ZMod 7) = true := by
  native_decide

theorem capOK2_ok : capOK2 = true := by native_decide

end NahmDR.Rep2
