import NahmDR.Con24CDefs
import NahmDR.Con24L2Defs

/-!
# The chart `R2`: the census

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 15.5
("the chart `R2` is empty"). At a place with `‖t‖ < ‖D‖ < 1` the leading form of `h^{3j} Ψⱼ` is
`D^{2j} Hⱼ(h; 0, 0, 0; B, C; 1)`: the top `δ`-coefficient of `Hⱼ` (`Hⱼ` is homogeneous of degree
`2j` in `α, β, γ, δ`). Modulo `7` this is the two-variable literal `sHⱼ` of `Con24Lit2.lean` at
`δ = 1`, `α = β = γ = 0`, `ρ = 0`: the polynomial `r2P B C (parseN2 sHⱼ)` of `𝔽₇[h]`.

For each of the `49` shifts `(B, C)` a certificate (`r2Entry`) shows: `A₂P₂ + A₃P₃ + A₄P₄ = g =
hᵃ (h + 1)ᵇ gp` and either `gp` is a nonzero constant or `s gp + u P₁ = c ≠ 0`. So at a common root
`h̄ ≠ 0, −1` of `P₂, P₃, P₄` the polynomial `P₁` does not vanish. (A common root exists only for
`(B, C) ∈ {(0, 0), (0, 1), (1, 0)}`, at the roots of `(h² + h + 3)(h² + 4h + 1)(h² + 5h + 5)`.)
The certificates are computed by the untrusted `mkCertC` of `Con24CDefs.lean` (with `hL = 1`) and
checked by `certChk` and `bezChk`.
-/

namespace NahmDR

namespace Con24

open FPoly

/-- The residue polynomial of a two-variable literal at `δ = 1`, `α = β = γ = 0`, `ρ = 0`. -/
def r2P (B C : ZMod 7) : Nest2 → FP
  | [] => []
  | N :: M => fadd (fpC B C 0 (dirC 0 0 0 N)) (r2P B C M)

/-- The certificate of one shift: a gcd `g` of `P₂, P₃, P₄` is `hᵃ (h + 1)ᵇ gp`, and `gp` is a
nonzero constant or coprime to `P₁`. -/
def r2Entry (B C : ZMod 7) : Bool :=
  let Qs := [r2P B C (parseN2 sH2), r2P B C (parseN2 sH3), r2P B C (parseN2 sH4)]
  let k := mkCertC Qs [1]
  certChk Qs [1] 100 k && (decide (k.gp.length ≤ 1) || bezChk k.gp (r2P B C (parseN2 sH1)))

/-- **The `R2` census**: all `49` shifts. -/
def r2OK : Bool :=
  (List.range 7).all fun B => (List.range 7).all fun C => r2Entry (B : ZMod 7) (C : ZMod 7)

end Con24

end NahmDR
