import NahmDR.BZDefs

/-!
# Row U1.bzero.int: the census at the representative `(3, 0, 5)` (Section 12)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 12: all
`343` fibres pass `BZ.leavesOKb` on the leaves of the stripped elimination or of their refinement
by `Ψ₄`.
-/

namespace NahmDR.BZ

theorem bz_ok4 :
    matOKb false ((3 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((5 : ℕ) : ZMod 7) = true := by
  native_decide

end NahmDR.BZ
