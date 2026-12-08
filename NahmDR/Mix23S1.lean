import NahmDR.Mix23Defs

/-!
# The mixed chart: the family `S1`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.8.
`mixAll_s1`: the exact family, the two chains, the division by the scale for the five
equations, and the census of the fibres. The proof is `native_decide`: besides Lean's kernel it
trusts the Lean compiler.
-/

namespace NahmDR

namespace Mix23

theorem mixAll_s1 : mixAll false mixS1 fibsS1 = true := by
  native_decide

end Mix23

end NahmDR
