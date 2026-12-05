import NahmDR.Cen14JDefs

/-!
# The jet census at the regular centres, matrices 24–38 (`Cen14JDefs.matOK`)
-/

namespace NahmDR.Cen14J

theorem cen14j_2 : ((mats.drop 24).take 15).all matOK = true := by
  native_decide

end NahmDR.Cen14J
