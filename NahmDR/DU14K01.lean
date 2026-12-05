import NahmDR.DU14Defs

/-! The determinant-unit census, residues 0 to 4 of `regs` (Proposition 14.13). -/

namespace NahmDR.DU14

theorem du_k01 : chunkOK (regs.take 5) = true := by
  native_decide

end NahmDR.DU14
