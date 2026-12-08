import NahmDR.BZDefs

/-!
# Row U1.bzero.int: the census at the representative `(2, 0, 2)` (Section 12)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 12: all
`343` fibres pass `BZ.leavesOKb` on the leaves of the stripped elimination or of their refinement
by `Ψ₄`, with the parity of the number of centre places (Lemma 12.2, `par = true`).
-/

namespace NahmDR.BZ

theorem bz_ok1 :
    matOKb true ((2 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((2 : ℕ) : ZMod 7) = true := by
  native_decide

end NahmDR.BZ
