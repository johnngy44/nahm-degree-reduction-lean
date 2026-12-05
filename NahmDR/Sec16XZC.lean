import NahmDR.Sec16X

/-!
# The census of Lemma 16.1 at the zero centre

`famAllX true ex6 famZC fibsZC`: the generic checks of the zero centre (six normal coordinates,
`Sec16X.lean`) and, for its fibre, phase A and the normalized directions of the six scaled
coordinates with radical ends of degree at most `4`.
-/

namespace NahmDR.Sec16

theorem famAllX_ZC : famAllX true ex6 famZC fibsZC = true := by native_decide

end NahmDR.Sec16
