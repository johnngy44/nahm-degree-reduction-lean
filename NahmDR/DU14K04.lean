import NahmDR.DU14Defs

/-! The determinant-unit census, residues 15 to 19 of `regs` (Proposition 14.13). -/

namespace NahmDR.DU14

theorem du_k04 : chunkOK ((((regs.drop 5).drop 5).drop 5).take 5) = true := by
  native_decide

end NahmDR.DU14
