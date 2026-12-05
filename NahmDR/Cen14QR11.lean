import NahmDR.Cen14Q

namespace NahmDR.Cen14Q

theorem q_ok11 : ((qEnts.drop 180).take 18).all checkQ = true := by
  native_decide

end NahmDR.Cen14Q
