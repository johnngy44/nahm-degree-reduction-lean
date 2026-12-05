import NahmDR.Cen14QR1
import NahmDR.Cen14QR2
import NahmDR.Cen14QR3
import NahmDR.Cen14QR4
import NahmDR.Cen14QR5
import NahmDR.Cen14QR6
import NahmDR.Cen14QR7
import NahmDR.Cen14QR8
import NahmDR.Cen14QR9
import NahmDR.Cen14QR10
import NahmDR.Cen14QR11
import NahmDR.Cen14QR12
import NahmDR.Cen14QR13

/-! The quadratic census: all `234` entries pass `checkQ` (`Cen14QR1` … `Cen14QR13`). -/

namespace NahmDR.Cen14Q

theorem qEnts_split :
    qEnts = (qEnts.drop 0).take 18 ++
      (qEnts.drop 18).take 18 ++
      (qEnts.drop 36).take 18 ++
      (qEnts.drop 54).take 18 ++
      (qEnts.drop 72).take 18 ++
      (qEnts.drop 90).take 18 ++
      (qEnts.drop 108).take 18 ++
      (qEnts.drop 126).take 18 ++
      (qEnts.drop 144).take 18 ++
      (qEnts.drop 162).take 18 ++
      (qEnts.drop 180).take 18 ++
      (qEnts.drop 198).take 18 ++
      (qEnts.drop 216).take 18 := by
  native_decide

theorem qEnts_all : qEnts.all checkQ = true := by
  rw [qEnts_split]
  simp only [List.all_append, q_ok1, q_ok2, q_ok3, q_ok4, q_ok5, q_ok6, q_ok7, q_ok8, q_ok9, q_ok10, q_ok11, q_ok12, q_ok13, Bool.and_self, Bool.true_and, Bool.and_true]

theorem qEnts_ok : ∀ E ∈ qEnts, checkQ E = true := fun E hE =>
  List.all_eq_true.mp qEnts_all E hE

end NahmDR.Cen14Q
