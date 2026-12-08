import NahmDR.M24Defs

/-!
# The certificate of Section 24.9: the checks

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.9. The
Boolean checks of `M24Defs.lean`, evaluated by compiled code (`native_decide`). The polynomial
`24 q² X⁴ D³ λ₁` has `1491` terms in case 1 and `1385` in case 2.
-/

namespace NahmDR

namespace M24

/-- Case 1: `t² ∣ N4`, and `N4/t² - 12 z (U - zV)² w⁴` is `7`-integral with every term
containing `w⁵`, `t`, `ε`, `S` or `q`. -/
theorem chk1_ok : chk1 = true := by native_decide

/-- Case 2: `t² ∣ N4b`, and the remainder is `7`-integral with every term smaller than one of
the three leading terms. -/
theorem chk2_ok : chk2 = true := by native_decide

end M24

end NahmDR
