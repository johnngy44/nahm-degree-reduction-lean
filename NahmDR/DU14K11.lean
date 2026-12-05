import NahmDR.DU14Defs

/-! The determinant-unit census, residues 50 to 54 of `regs` (Proposition 14.13). -/

namespace NahmDR.DU14

theorem du_k11 : chunkOK (((((((((((regs.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).take 5) = true := by
  native_decide

end NahmDR.DU14
