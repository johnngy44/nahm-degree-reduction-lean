import NahmDR.M24IntDefs

/-!
# The certificate of Lemma 15.9: the check

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 15.9. The
Boolean check of `M24IntDefs.lean`, evaluated by compiled code (`native_decide`).
-/

namespace NahmDR

namespace M24

/-- `N4/t² - 36 z³ (1 + z)² w² q²` is `7`-integral and every term contains `w³`, `t`, `ε` or
`S`, or has a coefficient divisible by `7`. -/
theorem chk3_ok : chk3 = true := by native_decide

end M24

end NahmDR
