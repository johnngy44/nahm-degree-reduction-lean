import NahmDR.Cen14Q

namespace NahmDR.Cen14Q

theorem q_ok8 : ((qEnts.drop 126).take 18).all checkQ = true := by
  native_decide

end NahmDR.Cen14Q
