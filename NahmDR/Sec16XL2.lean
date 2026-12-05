import NahmDR.Sec16X

/-!
# The census of Lemma 16.1 on the second locus

`famAllX false ex5 famL2 fibsL2`: the generic checks of the second locus (five normal
coordinates, `Sec16X.lean`) and, for its fibres `t ≡ 1, 2, 3`, phase A and the normalized
directions with radical ends of degree at most `4`.
-/

namespace NahmDR.Sec16

theorem famAllX_L2 : famAllX false ex5 famL2 fibsL2 = true := by native_decide

end NahmDR.Sec16
