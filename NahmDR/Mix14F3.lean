import NahmDR.Mix14Defs

/-!
# The mixed repeated-centre fibres: the verdict at entry 3 (Proposition 14.15)

`finalOK mixE3`: at every second digit vector of `a, b, d, B, C`, one coordinate of `Ψ₂, Ψ₃, Ψ₄`
at the determinant-unit point, or the comparison `G₁J₄ − G₅J₀` at the centre, is nonzero modulo
`49` (`native_decide`).
-/

namespace NahmDR.Mix14

theorem mix_final3 : finalOK mixE3 = true := by native_decide

end NahmDR.Mix14
