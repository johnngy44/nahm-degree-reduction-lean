import NahmDR.Cen14JDefs

/-!
# The jet census at the regular centres, matrices 55–68 (`Cen14JDefs.matOK`)
-/

namespace NahmDR.Cen14J

theorem cen14j_4 : ((mats.drop 55).take 14).all matOK = true := by
  native_decide

end NahmDR.Cen14J
