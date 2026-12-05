import NahmDR.Cen14

/-! The census for the rational entries `0, …, 17` (one compiled run). -/

namespace NahmDR.Cen14

theorem rat_ok1 : ((ratEnts.drop 0).take 18).all checkEnt = true := by
  native_decide

end NahmDR.Cen14
