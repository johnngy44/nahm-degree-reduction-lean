import NahmDR.QPolyBench

/-! Kernel benchmark E1 (not part of the proof): `exponent lists, rational coefficients (current)`, squares of `lin⁴` (4 900 term
products) and `lin⁵` (15 876 term products). See `KBenchVariants.lean`. -/

set_option profiler true

namespace NahmDR.QPoly

def e1P4 : QPoly := pow 4 benchLin 4
def e1P5 : QPoly := pow 4 benchLin 5

theorem ke1_small : (mul e1P4 e1P4).length = 495 ∧
    ((mul e1P4 e1P4).map (·.2)).sum = (457 / 210 : ℚ) ^ 8 := by
  decide +kernel

theorem ke1_medium : (mul e1P5 e1P5).length = 1001 ∧
    ((mul e1P5 e1P5).map (·.2)).sum = (457 / 210 : ℚ) ^ 10 := by
  decide +kernel

end NahmDR.QPoly
