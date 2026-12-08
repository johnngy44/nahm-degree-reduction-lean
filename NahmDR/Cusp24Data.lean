import NahmDR.Cusp24Defs

/-!
# The rank-one cusp of the zero-cubic rows: the computation, run once

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 20 (row
`R1.int`). One run of compiled code (`native_decide`) evaluates `Cusp24.allChk`: the normal forms
of `h³ Ψ₁` and `h⁹ Ψ₃` have the shape `Σ_m D^m q^{2j-2m} K̃_{j,m}` with the orders in
`a, b - 1, d` that the scaling needs, and in each of the `245` classes `(H, B̄, C̄)` the leading
part `Γ₃` of `h⁹ Ψ₃ / (t⁶ s⁶)` is `385/864` up to terms that are divisible by `49`, or divisible
by `7` and of positive weight. `Cusp24Probe.lean` prints the intermediate results.
-/

namespace NahmDR

namespace Cusp24

/-- The checks of the rank-one cusp. -/
theorem allChk_ok : allChk = true := by native_decide

end Cusp24

end NahmDR
