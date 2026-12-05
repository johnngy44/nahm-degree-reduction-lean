import NahmDR.KBenchVariants

/-! Kernel benchmark E5 (not part of the proof): `packed exponents, integer coefficients, balanced sums`, squares of `lin⁴` (4 900 term
products) and `lin⁵` (15 876 term products). See `KBenchVariants.lean`. -/

set_option profiler true

namespace NahmDR.KB

def e5P4 : PZ := pzpow pzlin 4
def e5P5 : PZ := pzpow pzlin 5

theorem ke5_small : (pzmulB e5P4 e5P4).length = 495 ∧
    ((pzmulB e5P4 e5P4).map (·.2)).sum = (914 : ℤ) ^ 8 := by
  decide +kernel

theorem ke5_medium : (pzmulB e5P5 e5P5).length = 1001 ∧
    ((pzmulB e5P5 e5P5).map (·.2)).sum = (914 : ℤ) ^ 10 := by
  decide +kernel

end NahmDR.KB
