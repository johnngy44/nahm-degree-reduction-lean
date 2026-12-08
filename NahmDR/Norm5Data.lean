import NahmDR.Norm5Defs

/-!
# The norm test of the whole-field assembly, evaluated

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.6. The
two Boolean checks of `Norm5Defs.lean` over the residues modulo `7`, evaluated by compiled code
(`native_decide`): `7⁴` residues and `16` choices of signs.
-/

namespace NahmDR

namespace Norm5

theorem norm5Chk_ok : norm5Chk = true := by native_decide

theorem regChk_ok : regChk = true := by native_decide

end Norm5

end NahmDR
