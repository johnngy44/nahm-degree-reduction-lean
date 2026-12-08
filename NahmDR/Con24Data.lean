import NahmDR.Con24D1
import NahmDR.Con24D2
import NahmDR.Con24D3
import NahmDR.Con24D4

/-!
# The conic chart of the integral zero-cubic rows: the checks

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 17. The
four checks `conOne j` (files `Con24D1` … `Con24D4`, which can be built in parallel) and the
integrality of `eP`.
-/

namespace NahmDR

namespace Con24

theorem eP_int : Deriv7.intOK eP = true := by native_decide

theorem conOne_ok {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) : conOne j = true := by
  have hj' : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by simpa using hj
  rcases hj' with rfl | rfl | rfl | rfl
  · exact conOne1
  · exact conOne2
  · exact conOne3
  · exact conOne4

end Con24

end NahmDR
