import NahmDR.KBenchVariants

/-! Kernel benchmark D3 (not part of the proof): `p²` with packed exponents and rational
coefficients. See `KBenchVariants.lean`. -/

set_option profiler true

namespace NahmDR.KB

theorem kd3_packed_rat : (pqmul pqP pqP).length = 1820 ∧
    ((pqmul pqP pqP).map (·.2)).sum = (457 / 210 : ℚ) ^ 12 := by
  decide +kernel

end NahmDR.KB
