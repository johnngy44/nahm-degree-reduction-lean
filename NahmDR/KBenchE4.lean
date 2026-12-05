import NahmDR.KBenchVariants

/-! Kernel benchmark E4 (not part of the proof): `packed exponents, rational coefficients`, squares of `lin⁴` (4 900 term
products) and `lin⁵` (15 876 term products). See `KBenchVariants.lean`. -/

set_option profiler true

namespace NahmDR.KB

def e4P4 : PQ := pqpow pqlin 4
def e4P5 : PQ := pqpow pqlin 5

theorem ke4_small : (pqmul e4P4 e4P4).length = 495 ∧
    ((pqmul e4P4 e4P4).map (·.2)).sum = (457 / 210 : ℚ) ^ 8 := by
  decide +kernel

theorem ke4_medium : (pqmul e4P5 e4P5).length = 1001 ∧
    ((pqmul e4P5 e4P5).map (·.2)).sum = (457 / 210 : ℚ) ^ 10 := by
  decide +kernel

end NahmDR.KB
