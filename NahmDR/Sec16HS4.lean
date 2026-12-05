import NahmDR.Sec16H

/-!
# The census at the half-shift representative `(0, 0, 0, 4, 4, 4)`

`famAllH 7 true (famHS 4) [] 4`: the base point `(0, 0, 0, 1/2, 1/2, 4)`, the curve
`94 XY + X + Y = 0`; phase A and every direction of `b, d, B, C, a` (no flat direction), with
radical ends of degree at most `4`.
-/

namespace NahmDR.Sec16

theorem famAllH_HS4 : famAllH 7 true (famHS 4) [] 4 = true := by native_decide

end NahmDR.Sec16
