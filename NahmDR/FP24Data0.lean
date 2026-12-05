import NahmDR.FP24Chk

/-!
# The five flat pairs: the checks of the equation `E0`

"Classification of symmetric rank-two modular Nahm sums" (arXiv:2611.12868), Sections
24.13–24.14. One compiled run (`native_decide`) of `FP.fpChk 0` (`FP24Chk.lean`).
-/

namespace NahmDR

namespace FP

theorem fpChk_0 : fpChk 0 = true := by
  native_decide

end FP

end NahmDR
