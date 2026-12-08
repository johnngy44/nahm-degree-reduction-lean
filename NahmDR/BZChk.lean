import NahmDR.BZDefs

/-!
# Row U1.bzero.int: the transport check (Section 12)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868): the words of moves
`BZ.wordsB` take every fibre of a residue `(a₀, 0, d₀)` to a fibre of one of the eleven
representatives `BZ.repsB`.
-/

namespace NahmDR.BZ

theorem transOKB_ok : transOKB = true := by native_decide

end NahmDR.BZ
