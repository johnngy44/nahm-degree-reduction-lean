import NahmDR.KBenchVariants

/-! Kernel benchmark E2 (not part of the proof): `exponent lists, integer coefficients`, squares of `lin⁴` (4 900 term
products) and `lin⁵` (15 876 term products). See `KBenchVariants.lean`. -/

set_option profiler true

namespace NahmDR.KB

def e2P4 : ZPoly := zpow 4 zlin 4
def e2P5 : ZPoly := zpow 4 zlin 5

theorem ke2_small : (zmul e2P4 e2P4).length = 495 ∧
    ((zmul e2P4 e2P4).map (·.2)).sum = (914 : ℤ) ^ 8 := by
  decide +kernel

theorem ke2_medium : (zmul e2P5 e2P5).length = 1001 ∧
    ((zmul e2P5 e2P5).map (·.2)).sum = (914 : ℤ) ^ 10 := by
  decide +kernel

end NahmDR.KB
