import NahmDR.Soft24Defs

/-!
# Theorem 24.1: the truncated soft-point polynomials, `j = 2, 3`

One run of compiled code (`native_decide`) computes the truncated `P₂, P₃` of `Soft24Defs.lean`
from the universal `Ψ₂, Ψ₃` and compares them with the boundary forms (10 and 15 boundary
records). `Soft24Data4.lean` does `j = 4`.
-/

namespace NahmDR

namespace Soft24

theorem softChk_two : softChk 2 = true := by native_decide

theorem softChk_three : softChk 3 = true := by native_decide

end Soft24

end NahmDR
