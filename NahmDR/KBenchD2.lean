import NahmDR.KBenchVariants

/-! Kernel benchmark D2 (not part of the proof): `p²` with integer coefficients, exponent lists
versus packed exponents, right fold versus balanced sums. See `KBenchVariants.lean`. -/

set_option profiler true

namespace NahmDR.KB

theorem kd2_zlist : (zmul zP zP).length = 1820 ∧ ((zmul zP zP).map (·.2)).sum = (914 : ℤ) ^ 12 := by
  decide +kernel

theorem kd2_packed : (pzmul pzP pzP).length = 1820 ∧
    ((pzmul pzP pzP).map (·.2)).sum = (914 : ℤ) ^ 12 := by
  decide +kernel

theorem kd2_packed_balanced : (pzmulB pzP pzP).length = 1820 ∧
    ((pzmulB pzP pzP).map (·.2)).sum = (914 : ℤ) ^ 12 := by
  decide +kernel

end NahmDR.KB
