import NahmDR.Bdry22Defs

/-!
# The ramified boundary for `k = 1`: the check, evaluated

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.3. The
Boolean check of `Bdry22Defs.lean`, evaluated by compiled code (`native_decide`). It computes
the fourth error term `E₄` again (about ten minutes); the rest is small: `325` terms of weight
nine, and a normal form with `426` terms.
-/

namespace NahmDR

namespace Bdry22

theorem bdryChk_ok : bdryChk = true := by native_decide

end Bdry22

end NahmDR
