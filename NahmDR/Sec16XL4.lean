import NahmDR.Sec16X

/-!
# The census of Lemma 16.1 on the fourth locus

`famAllX true ex5 famL4 fibsL4`: the generic checks of the fourth locus (five normal
coordinates, `Sec16X.lean`) and, for its fibre `t ≡ 0`, phase A and the normalized directions
with radical ends of degree at most `4`.
-/

namespace NahmDR.Sec16

theorem famAllX_L4 : famAllX true ex5 famL4 fibsL4 = true := by native_decide

end NahmDR.Sec16
