import NahmDR.Con24L2Defs

/-!
# The two-variable literals of `H₁ − ρh³δ³` and `H₂`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 15 and 17.
The checks `chk2With 1`, `chk2With 2` of `Con24L2Defs.lean` (with `Hⱼ = hPs j`, `chartN j`
computed once), evaluated by compiled code (`native_decide`).
-/

namespace NahmDR

namespace Con24

theorem chk2H1s : chk2With 1 (hPs 1) sH1 = true := by native_decide

theorem chk2H2s : chk2With 2 (hPs 2) sH2 = true := by native_decide

theorem chk2H1_ok : chk2With 1 (hP 1) sH1 = true := by
  rw [← hPs_eq]
  exact chk2H1s

theorem chk2H2_ok : chk2With 2 (hP 2) sH2 = true := by
  rw [← hPs_eq]
  exact chk2H2s

end Con24

end NahmDR
