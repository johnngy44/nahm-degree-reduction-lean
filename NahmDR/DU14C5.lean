import NahmDR.DU14Defs

/-!
# The determinant-unit census, chunk 5 of 5 (Proposition 14.13)

`chunkOK` over the regular matrix residues `(((regs.drop 20).drop 20).drop 20).drop 20`: every fibre
`(B, C, r)` modulo `7` has at most four determinant-unit points (`DU14Defs.fibOK`).
-/

namespace NahmDR.DU14

theorem du_c5 : chunkOK ((((regs.drop 20).drop 20).drop 20).drop 20) = true := by native_decide

end NahmDR.DU14
