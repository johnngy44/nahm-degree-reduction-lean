import NahmDR.Cusp24Defs

/-!
# The second coefficient in powers of the determinant: the definitions

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 15 (the
exact polynomial structure). With the definitions of `Cusp24Defs.lean`,

  `h⁶ Ψ₂ = (5/16) q⁴ + D q² K̃₂₁ + D² K̃₂₂ + D³ K̃₂₃ + D⁴ K̃₂₄ + (terms of degree ≥ 5 in D)`,

and `K̃₂₁, K̃₂₂, K̃₂₃` have order at least `1, 2, 1` in `a, b - 1, d` (`chk2`).
`Int24Data.lean` evaluates the check and `Int24Cusp.lean` uses it.
-/

namespace NahmDR

namespace Cusp24

open Calc QPoly Univ Deriv7 Cen22 Trunc22 Wt22

/-- Every term has degree at least `o` in `a, β, d`. -/
def ordGE (o : ℕ) (K : QPoly) : Bool := K.all fun t => decide (o ≤ deg3 t.1)

/-- The checks for `Ψ₂`: the normal form is `7`-integral, the part of degree `m` in `D, U, V`
contains `Q^{4-2m}`, `K̃₂₀ = 5/16`, and the `K̃₂ₘ` are `7`-integral of order `1, 2, 1, 0`. -/
def chk2 (p K0 K1 K2 K3 K4 : QPoly) : Bool :=
  intOK p && (preOK 2 0 p && (preOK 2 1 p && (preOK 2 2 p && (preOK 2 3 p && (preOK 2 4 p &&
    (decide (K0 = const nvC (5 / 16)) && (intOK K1 && (ordGE 1 K1 && (intOK K2 && (ordGE 2 K2 &&
      (intOK K3 && (ordGE 1 K3 && intOK K4))))))))))))

/-- The check for the normal form of `h⁶ Ψ₂`. -/
def allChk2 : Bool :=
  chk2 (chartN 2) (kTil 2 0 (chartN 2)) (kTil 2 1 (chartN 2)) (kTil 2 2 (chartN 2))
    (kTil 2 3 (chartN 2)) (kTil 2 4 (chartN 2))

end Cusp24

end NahmDR
