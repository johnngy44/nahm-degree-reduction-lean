import NahmDR.Wt22Defs

/-!
# The flat fibres: the exact loci

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 15.13.
On the four exact loci (with `d = t`)

| family | `(a, b)` | `(B, C)` | `R* = t r*` |
|---|---|---|---|
| 1 | `(0, 1)` | `(1, c)` | `t/24 + c²/2` |
| 2 | `(0, 1)` | `(2, t − 1/2)` | `t/24 + (t − 1/2)²/2` |
| 3 | `(t, 1 − t)` | `(−c, c)` | `t/24 + c²/2` |
| 4 | `(t, 1 − t)` | `(−1/2, −1/2)` | `t/24 + 1/8` |

the curve `Γ = 0` of the conic chart is `XY = 1`, and on it

  `Ψ₂ = Ψ₃ = Ψ₄ = 0`,   `t Ψ₁ = R* D³`   (identically in `X`, `t`, `c`).

`locPoly f j` is the universal `Ψⱼ` (`Wt22.psi4s`) at the point of the locus, in the variables
`X = x₀`, `Y = x₁`, `t = x₃₂`, `c = x₃₃` (the substitution of `Cen22.chartOf`, with the matrix
and the shifts of the locus), with `Y` renamed to `x₂₆` and `X x₂₆ = 1` cancelled. The check
`locusOK` says that all these polynomials vanish.
-/

namespace NahmDR

namespace Con24

open Calc QPoly Univ Cen22 Wt22

/-! ## The loci -/

/-- `t`. -/
def lT : QPoly := xC 32

/-- `c`. -/
def lC : QPoly := xC 33

/-- A rational constant. -/
def lK (q : ℚ) : QPoly := const nvC q

/-- `a` on the locus. -/
def locA (f : ℕ) : QPoly := if f ≤ 2 then [] else lT

/-- `b` on the locus. -/
def locB (f : ℕ) : QPoly := if f ≤ 2 then lK 1 else sub (lK 1) lT

/-- `B` on the locus. -/
def locBs (f : ℕ) : QPoly :=
  if f = 1 then lK 1 else if f = 2 then lK 2 else if f = 3 then neg lC else lK (-1 / 2)

/-- `C` on the locus. -/
def locCs (f : ℕ) : QPoly :=
  if f = 1 ∨ f = 3 then lC else if f = 2 then sub lT (lK (1 / 2)) else lK (-1 / 2)

/-- `R* = t/24 + C²/2` on the locus. -/
def locR (f : ℕ) : QPoly := add (smul (1 / 24) lT) (smul (1 / 2) (mul (locCs f) (locCs f)))

/-- `D = (a + X)(d + Y) − b²` on the locus (`d = t`). -/
def locDet (f : ℕ) : QPoly :=
  sub (mul (add (locA f) (xC 0)) (add lT (xC 1))) (mul (locB f) (locB f))

/-- The substitution of the universal variables: `p_k = P_k(X)`, `q_k = P_k(Y)` first, then `C, B`,
the covariance numerators, and `𝔇` last (this order keeps every intermediate polynomial small:
at most about `7 · 10⁴` terms for `Ψ₄`, against millions when `𝔇` is expanded first). -/
def locSubs (f : ℕ) : List (ℕ × QPoly) :=
  ((List.range 11).map fun k => (8 + k, evalPQ nvC k (xC 0))) ++
    ((List.range 11).map fun k => (19 + k, evalPQ nvC k (xC 1))) ++
    [(7, locCs f), (6, locBs f), (5, add (locA f) (xC 0)), (4, neg (locB f)),
      (3, add lT (xC 1)), (2, locDet f)]

/-- `Ψⱼ` (resp. `t Ψ₁ − R* D³`) at the locus, in `X, Y, t, c`. -/
def locRaw (f j : ℕ) : QPoly :=
  if j = 1 then
    sub (mul lT (substAll (locSubs f) (padC (get psi4s 1))))
      (mul (locR f) (pow nvC (locDet f) 3))
  else substAll (locSubs f) (padC (get psi4s j))

/-- `Y ↦ x₂₆` and `X x₂₆ = 1`. -/
def locPoly (f j : ℕ) : QPoly := cancelXW (substVar 1 (xC 26) (locRaw f j))

/-- All coefficients vanish. -/
def allZero (p : QPoly) : Bool := p.all fun t => decide (t.2 = 0)

/-- The check for one family. -/
def locusFam (f : ℕ) : Bool :=
  subsChk 2 30 (locSubs f) && [1, 2, 3, 4].all fun j => midChk (get psi4s j) && allZero (locPoly f j)

/-- **The exact loci** (Proposition 15.13). -/
def locusOK : Bool := [1, 2, 3, 4].all locusFam

end Con24

end NahmDR
