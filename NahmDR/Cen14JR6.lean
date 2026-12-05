import NahmDR.Cen14JDefs

/-!
# The jet census at the regular centres, matrices 85–99 (`Cen14JDefs.matOK`)
-/

namespace NahmDR.Cen14J

theorem cen14j_6 : ((mats.drop 85).take 15).all matOK = true := by
  native_decide

end NahmDR.Cen14J
