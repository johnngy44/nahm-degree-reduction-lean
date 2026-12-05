import NahmDR.Cen14JDefs

/-!
# The jet census at the regular centres, matrices 69–84 (`Cen14JDefs.matOK`)
-/

namespace NahmDR.Cen14J

theorem cen14j_5 : ((mats.drop 69).take 16).all matOK = true := by
  native_decide

end NahmDR.Cen14J
