import NahmDR.Mix23Defs

/-!
# The mixed chart: the family `P1`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.8.
`mixAll_p1`: the exact family, the two chains, the division by the scale for the five
equations, and the census of the fibres. The proof is `native_decide`: besides Lean's kernel it
trusts the Lean compiler.
-/

namespace NahmDR

namespace Mix23

theorem mixAll_p1 : mixAll false mixP1 fibsP = true := by
  native_decide

end Mix23

end NahmDR
