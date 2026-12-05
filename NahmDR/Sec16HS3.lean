import NahmDR.Sec16H

/-!
# The census at the half-shift representative `(0, 0, 0, 4, 4, 3)`, first normal order

`famAllH 7 false (famHS3 0 0 0 0 0 0 0) flat3 4`: the base point `(0, 0, 0, 1/2, 1/2, 1/12)`,
the curve `X + Y = 0`; phase A and every direction of `b, d, B, C, a` except the flat one
`(6, 1, 2, 2, 1)`, with radical ends of degree at most `4`.
-/

namespace NahmDR.Sec16

theorem famAllH_HS3 : famAllH 7 false (famHS3 0 0 0 0 0 0 0) flat3 4 = true := by native_decide

end NahmDR.Sec16
