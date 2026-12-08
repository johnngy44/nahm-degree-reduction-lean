import NahmDR.Deep22Defs

/-!
# The ramified boundary for `k = 1`: the fourth error term

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.3. On
the ramified boundary `‖T‖² = ‖W‖` of a deep nonsoft place the fourth weighted identity needs
`‖E₄‖ < ‖T‖⁹` (for `k = 1`; for `k ≥ 2` the weights are enough). The terms of `E₄` have weight
at least nine; the terms with `U, V` and the terms of weight at least ten are smaller. The
shift-free terms of weight nine are

  `∑ₗ Q^{9-2l} Dˡ Aₗ`, `l = 1, 2, 3, 4`.

With `Q = 6T`, `HD = W = ζT²` this is `T⁹ H⁻⁴ ∑ₗ 6^{9-2l} ζˡ H^{4-l} Aₗ`, and `ζ ≡ 1`. The check
`chkB` says that the normal form of

  `R = ∑ₗ 6^{9-2l} H^{4-l} Aₗ`

has only terms that contain `Q` or have a coefficient divisible by `7`; so `R` is small where `Q`
is small.

This file has the pieces `Aₗ` of `E₄` and the checks; `Bdry22Data.lean` evaluates them and
`Bdry22.lean` uses them. `tools/bdry22/v2.py` is the python version.
-/

namespace NahmDR

namespace Bdry22

open Calc QPoly Univ Deriv7 FPoly Top5 Cen22 Trunc22 Wt22 Deep22

/-- A term without `U` and `V`. -/
def noUV (t : Mon × ℚ) : Bool := decide (t.1.getD 34 0 + t.1.getD 35 0 = 0)

/-- A term of weight nine. -/
def is9 (t : Mon × ℚ) : Bool := decide (wtOf t.1 = 9)

/-- A term with `D`-exponent `l`. -/
def dIs (l : ℕ) (t : Mon × ℚ) : Bool := decide (t.1.getD 33 0 = l)

/-- The shift-free terms of weight nine. -/
def sf9 (e : QPoly) : QPoly := (e.filter noUV).filter is9

def B1 (e : QPoly) : QPoly := (sf9 e).filter (dIs 1)

def r1 (e : QPoly) : QPoly := (sf9 e).filter fun t => !dIs 1 t

def B2 (e : QPoly) : QPoly := (r1 e).filter (dIs 2)

def r2 (e : QPoly) : QPoly := (r1 e).filter fun t => !dIs 2 t

def B3 (e : QPoly) : QPoly := (r2 e).filter (dIs 3)

def B4 (e : QPoly) : QPoly := (r2 e).filter fun t => !dIs 3 t

/-- Lower the exponent of the variable `i` by `n`. -/
def lowN (i : ℕ) : ℕ → QPoly → QPoly
  | 0, p => p
  | n + 1, p => lowN i n (lowerV i p)

/-- Every term has exponent at least `n` in the variable `i`. -/
def hasN (i : ℕ) : ℕ → QPoly → Bool
  | 0, _ => true
  | n + 1, p => hasV i p && hasN i n (lowerV i p)

/-- `Aₗ`: the terms `Q^{9-2l} Dˡ Aₗ` without `Q^{9-2l} Dˡ`. -/
def Al (l : ℕ) (B : QPoly) : QPoly := lowN 2 (9 - 2 * l) (lowN 33 l B)

/-- The terms of `B` contain `Q^{9-2l} Dˡ`, and `Aₗ` is `7`-integral. -/
def okB (l : ℕ) (B : QPoly) : Bool :=
  hasN 33 l B && hasN 2 (9 - 2 * l) (lowN 33 l B) && intOK (Al l B)

/-- `R = 6⁷ H³ A₁ + 6⁵ H² A₂ + 6³ H A₃ + 6 A₄`. -/
def Rof (e : QPoly) : QPoly :=
  add
    (add
      (add (mul (mul (cC (6 ^ 7)) (pow nvC wH 3)) (Al 1 (B1 e)))
        (mul (mul (cC (6 ^ 5)) (pow nvC wH 2)) (Al 2 (B2 e))))
      (mul (mul (cC (6 ^ 3)) wH) (Al 3 (B3 e))))
    (mul (cC 6) (Al 4 (B4 e)))

/-- The normal form of `R`. -/
def nR (e : QPoly) : QPoly := normalize (nfOf (Rof e))

/-- The checks for a polynomial `e`. -/
def chkB (e : QPoly) : Bool :=
  okB 1 (B1 e) && okB 2 (B2 e) && okB 3 (B3 e) && okB 4 (B4 e) && intOK (nR e) &&
    clsOK [2] [(1, 0), (0, 1)] (nR e)

/-- **The check for `E₄`.** -/
def bdryChk : Bool := chkB (errN 4)

end Bdry22

end NahmDR
