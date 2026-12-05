import NahmDR.KBenchVariants

/-! Kernel benchmark E3 (not part of the proof): `packed exponents, integer coefficients`, squares of `lin⁴` (4 900 term
products) and `lin⁵` (15 876 term products). See `KBenchVariants.lean`. -/

set_option profiler true

namespace NahmDR.KB

def e3P4 : PZ := pzpow pzlin 4
def e3P5 : PZ := pzpow pzlin 5

theorem ke3_small : (pzmul e3P4 e3P4).length = 495 ∧
    ((pzmul e3P4 e3P4).map (·.2)).sum = (914 : ℤ) ^ 8 := by
  decide +kernel

theorem ke3_medium : (pzmul e3P5 e3P5).length = 1001 ∧
    ((pzmul e3P5 e3P5).map (·.2)).sum = (914 : ℤ) ^ 10 := by
  decide +kernel

end NahmDR.KB
