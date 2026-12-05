import NahmDR.DU14Defs

/-! The determinant-unit census, residues 95 to 99 (the rest) of `regs` (Proposition 14.13). -/

namespace NahmDR.DU14

theorem du_k20 : chunkOK (((((((((((((((((((regs.drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5).drop 5) = true := by
  native_decide

end NahmDR.DU14
