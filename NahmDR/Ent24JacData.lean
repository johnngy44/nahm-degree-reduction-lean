import NahmDR.Ent24JacDefs

/-!
# The isolated points of the entry table: the checks of the Jacobian test

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.3.
The checks of `Ent24JacDefs.lean`, by `native_decide`:

* `ddChk_ok`: the exact identity of divided differences for `R′₂, R′₃, R′₄`, with the
  integrality, the absent variables and the homogeneity;
* `jacChk_ok`: the Jacobian test at each of the `108` pairs with a point;
* `jacCount_ok`: the equations `(2, 4)` are used at `96` points and `(3, 4)` at `12`.
-/

namespace NahmDR

namespace Ent24

theorem ddChk_ok : ddChk = true := by native_decide

theorem jacChk_ok : jacChk = true := by native_decide

theorem jacCount_ok : (jacPickL.count 2, jacPickL.count 3) = (96, 12) := by native_decide

end Ent24

end NahmDR
