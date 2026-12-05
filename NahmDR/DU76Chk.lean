import NahmDR.DU76Defs

/-!
# The transport check and the five-point check (Section 14, Proposition 14.13)
-/

namespace NahmDR.U1S

/-- **Every fibre which is not excluded goes to a census fibre of a representative.** -/
theorem transOK_ok : transOK = true := by native_decide

/-- **The five-point check** at the 32 fibres. -/
theorem five32_ok : five32OK = true := by native_decide

end NahmDR.U1S
