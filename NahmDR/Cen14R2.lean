import NahmDR.Cen14

/-! The census for the rational entries `18, …, 35` (one compiled run). -/

namespace NahmDR.Cen14

theorem rat_ok2 : ((ratEnts.drop 18).take 18).all checkEnt = true := by
  native_decide

end NahmDR.Cen14
