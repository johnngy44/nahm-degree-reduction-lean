import NahmDR.Cen14JDefs

/-!
# The jet census at the regular centres, matrices 39–54 (`Cen14JDefs.matOK`)
-/

namespace NahmDR.Cen14J

theorem cen14j_3 : ((mats.drop 39).take 16).all matOK = true := by
  native_decide

end NahmDR.Cen14J
