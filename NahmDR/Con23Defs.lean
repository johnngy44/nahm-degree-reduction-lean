import NahmDR.Wt22Defs

/-!
# Lemma 23.6: the conic form of the weighted identities (definitions)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.6,
(23.14) and (23.15): in the seven-integral ring with only `h` inverted, after
`Y = (b² + D)/h - d` and `β₂ = (bβ₁ - s)/h`,

  `Q_{n,ℓ} ∈ (D, s)^ℓ`  (`n = 2, 3`),   `Q_{1,1} ∈ (D, s)`.

In the chart of `Wt22Defs.lean` (`U = DB`, `V = DC`) the shift-degree-`ℓ` part of `Ψₙ` is
`Q_{n,ℓ}(U, V)`, and `s` becomes `S = bU - hV`. Substitute `V = (bU - S)/h` in `Eⱼ` (the variable
`S` takes the slot `x₃₅` of `V`). The membership `Q_{n,ℓ} ∈ (D, s)^ℓ` then says that every term of
`Eⱼ` has degree in `U` at most its degree in `D`. For `j = 1` this holds except for the term
`h² D U²/2` of `Q_{1,2} = (s² + Dβ₁²)/(2h)` ("The exceptional `Q_{1,2}` term is handled by its
exact formula"), which `conE` subtracts first.

`conChk j`: `conE j` is `7`-integral, every term contains `D`, has `U`-degree at most its
`D`-degree, and degree at most `j + 1` in `U, S`. `Con23Data.lean` runs it for `j = 1, 2, 3`.
-/

namespace NahmDR

namespace Con23

open Calc QPoly Univ Univ5 Deriv7 FPoly Top5 Cen22 Trunc22 Wt22

/-- `V = (bU - S)/h`, with `S` in the slot `x₃₅` and `1/h` at `x₂₆`. -/
def wVS : QPoly := mul (xC 26) (sub (mul wb wU) (xC 35))

/-- `Eⱼ` in the variables `U, S`. -/
def errS (j : ℕ) : QPoly := cancelXW (substVarB 35 wVS (errN j))

/-- The exceptional term `h² D U²/2` of `E₁`. -/
def exc1 : QPoly := smul (1 / 2) (mul (mul (pow nvC wh 2) wD) (mul wU wU))

/-- `E₁ - h² D U²/2`, and `Eⱼ` for `j ≠ 1`, in the variables `U, S`. -/
def conE (j : ℕ) : QPoly := if j = 1 then normalize (sub (errS 1) exc1) else errS j

/-- In every term the degree in `U` is at most the degree in `D`. -/
def conicOK (p : QPoly) : Bool := p.all fun t => decide (t.1.getD 34 0 ≤ t.1.getD 33 0)

/-- **The conic check.** -/
def conChk (j : ℕ) : Bool :=
  let e := conE j
  intOK e && hasD e && conicOK e && uvLE (j + 1) e

end Con23

end NahmDR
