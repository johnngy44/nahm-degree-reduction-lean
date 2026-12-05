import NahmDR.QPolyBench

/-! Kernel benchmark D1 (not part of the proof): `p²` with the current `QPoly` (exponent lists,
rational coefficients, right fold). See `KBenchVariants.lean`. -/

set_option profiler true

namespace NahmDR.QPoly

theorem kd1_qpoly : benchP2.length = 1820 ∧ (benchP2.map (·.2)).sum = (457 / 210 : ℚ) ^ 12 := by
  decide +kernel

end NahmDR.QPoly
