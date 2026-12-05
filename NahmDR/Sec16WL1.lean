import NahmDR.Sec16W

/-!
# The census of Lemma 16.1 on the first locus

`famAllW false famL1 fibsL1`: the generic checks of the first locus and, for its twelve fibres
`(t, s) ≡ (d, C)`, phase A and the 400 normalized directions with radical ends of degree at most
`k` (`Sec16W.lean`).
-/

namespace NahmDR.Sec16

theorem famAllW_L1 : famAllW false famL1 fibsL1 = true := by native_decide

end NahmDR.Sec16
