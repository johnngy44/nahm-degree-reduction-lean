import NahmDR.Soft24Defs

/-!
# Theorem 24.1: the truncated soft-point polynomial, `j = 4`

One run of compiled code (`native_decide`) computes the truncated `P₄` of `Soft24Defs.lean` from
the universal `Ψ₄` (13,991 terms) and compares it with the boundary form (21 boundary records,
1,912 terms). The full `P₄` has 484,543 terms and is never formed.
-/

namespace NahmDR

namespace Soft24

theorem softChk_four : softChk 4 = true := by native_decide

end Soft24

end NahmDR
