import NahmDR.Cen14

/-! The census for the rational entries `36, …, 53` (one compiled run). -/

namespace NahmDR.Cen14

theorem rat_ok3 : ((ratEnts.drop 36).take 18).all checkEnt = true := by
  native_decide

end NahmDR.Cen14
