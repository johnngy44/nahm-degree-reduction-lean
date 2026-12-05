import NahmDR.Mix14Defs

/-!
# The mixed repeated-centre fibres: the centre and lift checks (Proposition 14.15)

`cenOK` at the three rational centre entries and `duOK` (the lift of the quadratic
determinant-unit point solves the Nahm equations modulo `49`), by `native_decide`.
-/

namespace NahmDR.Mix14

theorem mix_cen : (mixEnts.all fun M => cenOK (entC M)) = true := by native_decide

theorem mix_du : mixEnts.all duOK = true := by native_decide

end NahmDR.Mix14
