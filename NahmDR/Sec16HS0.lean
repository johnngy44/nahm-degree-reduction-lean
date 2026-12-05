import NahmDR.Sec16H

/-!
# The census at the half-shift representative `(0, 0, 0, 4, 4, 0)`

`famAllH 7 true (famHS 0) [] 4`: the base point `(0, 0, 0, 1/2, 1/2, 0)`, the curve
`-2 XY + X + Y = 0`; phase A and every direction of `b, d, B, C, a` (no flat direction), with
radical ends of degree at most `4`.
-/

namespace NahmDR.Sec16

theorem famAllH_HS0 : famAllH 7 true (famHS 0) [] 4 = true := by native_decide

end NahmDR.Sec16
