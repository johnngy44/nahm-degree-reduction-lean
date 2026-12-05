import NahmDR.Cen14JDefs

/-!
# The jet census at the regular centres, matrices 0–23 (`Cen14JDefs.matOK`)
-/

namespace NahmDR.Cen14J

theorem cen14j_1 : ((mats.drop 0).take 24).all matOK = true := by
  native_decide

end NahmDR.Cen14J
