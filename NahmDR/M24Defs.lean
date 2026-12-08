import NahmDR.Deep22Defs

/-!
# The certificate of Section 24.9: the polynomials and the checks

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.9. In the
deep chart

  `a = t(z² + ε)`,  `b = 1 + tz`,  `d = t`,  `X = z + w`,  `XY = 1 + tS`,  `U = qB`,  `V = qC`

the first coefficient gives a polynomial in the eight variables

  `x₀ = z`, `x₁ = w`, `x₂ = t`, `x₃ = ε`, `x₄ = S`, `x₅ = U`, `x₆ = V`, `x₇ = q`.

* `N4of U V` is `24 q² X⁴ D³ λ₁`, written with `XD`, `X(d + Y)`, `a + X` and `XY` so that no
  division occurs. It is divisible by `t²`; `M4 = N4/t²` is `X M`, where
  `M = 24 X³ q² Ψ₁/t²` is the polynomial of the paper (`1128` terms).
* Case 1 (`U - zV` a unit): `M4 = 12 z (U - zV)² w⁴ + Rem1`, and every term of `Rem1` contains
  `w⁵` or one of `t, ε, S, q` (`chk1`).
* Case 2 (`U = z + η`, `V = 1`; here `x₅ = η`): with `Q = XD/t`,
  `M4b - 12 X Q³ = z (-12 z S w⁴ - 24 η w⁵ + 24 q z (z + 1) w⁴) + Rem2`, and every term of
  `Rem2` is smaller than one of the three leading terms: it contains one of the products of the
  list `specs2` (`chk2`).

`M24Data.lean` evaluates the checks and `M24.lean` uses them. `tools/r1pole/n4.py` has the
python version.
-/

namespace NahmDR

namespace M24

open QPoly Deriv7 Deep22

/-! ## The chart -/

def zP : QPoly := var 8 0

def wP : QPoly := var 8 1

def tP : QPoly := var 8 2

def eP : QPoly := var 8 3

def SP : QPoly := var 8 4

def UP : QPoly := var 8 5

def VP : QPoly := var 8 6

def qP : QPoly := var 8 7

/-- A constant, in eight variables. -/
def c8 (c : ℚ) : QPoly := const 8 c

/-- `X = w + z`. -/
def XP : QPoly := add wP zP

/-- `XY = 1 + tS`. -/
def YP : QPoly := add (c8 1) (mul tP SP)

/-- `b = 1 + tz`. -/
def bP : QPoly := add (c8 1) (mul tP zP)

/-- `X(d + Y) = tX + XY`. -/
def hP : QPoly := add (mul tP XP) YP

/-- `a + X = t(z² + ε) + X`. -/
def AP : QPoly := add (mul tP (add (mul zP zP) eP)) XP

/-- `XD = (a + X) X(d + Y) - b² X`. -/
def DP : QPoly := sub (mul AP hP) (mul (mul bP bP) XP)

/-- `Q = w² + (1 + tX) ε + (X + t(z² + ε)) S`, which is `XD/t`. -/
def QP : QPoly :=
  add (add (mul wP wP) (mul (add (c8 1) (mul tP XP)) eP))
    (mul (add XP (mul tP (add (mul zP zP) eP))) SP)

/-- The product of a list of polynomials. -/
def prodL : List QPoly → QPoly
  | [] => c8 1
  | p :: ps => mul p (prodL ps)

/-- The sum of a list of polynomials. -/
def sumL : List QPoly → QPoly
  | [] => []
  | p :: ps => add p (sumL ps)

/-! ## The first coefficient -/

/-- `24 q² X⁴ D³ λ₁` for the shifts `B = U/q`, `C = V/q`: the sixteen terms of `λ₁` in closed
form, each multiplied by `X⁴ D³ q²`. -/
def N4of (Up Vp : QPoly) : QPoly :=
  let G1 := add Up (smul (1 / 2) (mul qP XP))
  let G2 := add (smul 2 (mul XP Vp)) (mul qP YP)
  let p := smul (1 / 6) (mul XP (add (c8 1) XP))
  let X1 := add (c8 1) XP
  let X2 := add (c8 1) (smul 2 XP)
  let Y1 := add XP YP
  let Y2 := add XP (smul 2 YP)
  let K := sub (smul (-9) (prodL [bP, hP, AP])) (smul 6 (prodL [bP, bP, bP, XP]))
  smul 24 (sumL [
    smul (-(1 / 8)) (prodL [qP, qP, XP, XP, X1, X2, hP, hP, DP]),
    smul (1 / 4) (prodL [qP, qP, XP, XP, X1, hP, DP, DP]),
    smul (-(1 / 12)) (prodL [qP, qP, XP, XP, DP, DP, DP]),
    smul (-(1 / 8)) (prodL [qP, qP, YP, Y1, Y2, AP, AP, DP]),
    smul (1 / 4) (prodL [qP, qP, YP, Y1, AP, DP, DP]),
    smul (-(1 / 12)) (prodL [qP, qP, YP, DP, DP, DP]),
    smul (15 / 2) (prodL [qP, qP, XP, p, p, hP, hP, hP]),
    smul (15 / 72) (prodL [qP, qP, YP, YP, Y1, Y1, AP, AP, AP]),
    smul (1 / 6) (prodL [qP, qP, XP, p, YP, Y1, K]),
    smul (1 / 2) (prodL [XP, G1, G1, hP, DP, DP]),
    smul (1 / 8) (prodL [G2, G2, AP, DP, DP]),
    smul (-(1 / 2)) (prodL [G1, G2, bP, XP, DP, DP]),
    smul (-3) (prodL [qP, XP, p, G1, hP, hP, DP]),
    smul (3 / 2) (prodL [qP, p, G2, hP, bP, XP, DP]),
    smul (1 / 2) (prodL [qP, YP, Y1, G1, bP, AP, XP, DP]),
    smul (-(1 / 4)) (prodL [qP, YP, Y1, G2, AP, AP, DP])])

/-! ## Terms that contain a product of two powers -/

/-- The term `m` contains `xᵢᵃ xⱼᵇ` for one of the quadruples `(i, a, j, b)` of the list. -/
def okS (specs : List (ℕ × ℕ × ℕ × ℕ)) (m : Mon) : Bool :=
  specs.any fun s => decide (s.2.1 ≤ m.getD s.1 0) && decide (s.2.2.2 ≤ m.getD s.2.2.1 0)

/-- Every term of `p` contains one of the products. -/
def allS (specs : List (ℕ × ℕ × ℕ × ℕ)) (p : QPoly) : Bool := p.all fun t => okS specs t.1

/-! ## Case 1: `U - zV` is a unit -/

/-- `24 q² X⁴ D³ λ₁`. -/
def N4 : QPoly := N4of UP VP

/-- `N4/t² = X M`. -/
def M4 : QPoly := lowerV 2 (lowerV 2 N4)

/-- `12 z (U - zV)² w⁴`. -/
def Lead1 : QPoly := smul 12 (prodL [zP, sub UP (mul zP VP), sub UP (mul zP VP), pow 8 wP 4])

def Rem1 : QPoly := sub M4 Lead1

/-- `w⁵`, `t`, `ε`, `S`, `q`. -/
def specs1 : List (ℕ × ℕ × ℕ × ℕ) := [(1, 5, 0, 0), (2, 1, 0, 0), (3, 1, 0, 0), (4, 1, 0, 0),
  (7, 1, 0, 0)]

def chk1 : Bool := hasV 2 N4 && hasV 2 (lowerV 2 N4) && intOK Rem1 && allS specs1 Rem1

/-! ## Case 2: `U = z + η`, `V = 1` -/

/-- `24 q² X⁴ D³ λ₁` at `U = z + η`, `V = 1`; the variable `x₅` is `η`. -/
def N4b : QPoly := N4of (add zP UP) (c8 1)

def M4b : QPoly := lowerV 2 (lowerV 2 N4b)

/-- `12 X Q³`. -/
def QQ : QPoly := smul 12 (prodL [XP, QP, QP, QP])

/-- `z (-12 z S w⁴ - 24 η w⁵ + 24 q z (z + 1) w⁴)`. -/
def Lead2 : QPoly :=
  sumL [smul (-12) (prodL [zP, zP, SP, pow 8 wP 4]), smul (-24) (prodL [zP, UP, pow 8 wP 5]),
    smul 24 (prodL [zP, qP, zP, add zP (c8 1), pow 8 wP 4])]

def Rem2 : QPoly := sub (sub M4b QQ) Lead2

/-- The products that are smaller than one of `S w⁴`, `η w⁵`, `q w⁴`:
`ε`, `S²`, `St`, `Sη`, `Sq`, `Sw⁵`, `η²`, `ηt`, `ηq`, `ηw⁶`, `q²`, `qt`, `qw⁵`. -/
def specs2 : List (ℕ × ℕ × ℕ × ℕ) := [(3, 1, 0, 0), (4, 2, 0, 0), (4, 1, 2, 1), (4, 1, 5, 1),
  (4, 1, 7, 1), (4, 1, 1, 5), (5, 2, 0, 0), (5, 1, 2, 1), (5, 1, 7, 1), (5, 1, 1, 6),
  (7, 2, 0, 0), (7, 1, 2, 1), (7, 1, 1, 5)]

def chk2 : Bool := hasV 2 N4b && hasV 2 (lowerV 2 N4b) && intOK Rem2 && allS specs2 Rem2

end M24

end NahmDR
