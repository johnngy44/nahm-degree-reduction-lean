import NahmDR.Sec16W

/-!
# The census of Lemma 16.1 on the third locus

`famAllW true famL3 fibsL3W`: the generic checks of the third locus and, for the fibres
`(t, s) ≡ (0, 1), (0, 6), (0, 5)`, phase A and the 400 normalized directions with radical ends of
degree at most `4` (`Sec16W.lean`).
-/

namespace NahmDR.Sec16

theorem famAllW_L3 : famAllW true famL3 fibsL3W = true := by native_decide

end NahmDR.Sec16
