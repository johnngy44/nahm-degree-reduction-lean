import NahmDR.Norm22Data
import NahmDR.Cen23Defs

/-!
# The curve fibres of Lemma 23.8: the fibre lists

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.8.
The leading census of Lemma 23.8 (`Cen23Defs.lean`) leaves 81 curve fibres. The 69 with
direction `(1 : v)` lie on the three exact families of Lemma 22.3 (sum, product, dual sum); the
12 with direction `(0 : 1)` become fibres with direction `(1 : 0)` of the product and dual-sum
families under the exchange of the two coordinates.

The normal census of `Norm22Defs.lean` (first order around the family, with `Ψ₁, …, Ψ₅`) settles
31 of the 69 fibres (`sumFibs23`, `prodFibs23`, `dualFibs23`, checked in `Norm23Sum.lean`,
`Norm23Prod.lean`, `Norm23Dual.lean`). On the other 38 fibres (`sumFlat23`, `prodFlat23`,
`dualFlat23`) one direction of that census is flat: an exact family of the paper passes through
the fibre. They are treated by the mixed chart (`Mix23Defs.lean`).

`curveChk23`: every curve fibre with direction `(1 : v)` lies on one of the three families,
with `E₀` its curve, and the exchange of a curve fibre with direction `(0 : 1)` is a curve fibre
with direction `(1 : 0)`. Python: `tools/r2b/` (classification of the 81 curve fibres).
-/

namespace NahmDR

namespace Norm23

open Calc QPoly Univ Deriv7 FPoly Top5 Cen22 Trunc22 Norm22

/-! ## The fibre lists, as residues of `(a, f)` -/

/-- The 11 curve fibres of the sum family settled by the normal census (`f = b`). -/
def sumFibs23 : List (ℕ × ℕ) :=
  [(0, 1), (1, 6), (2, 0), (2, 5), (3, 0), (3, 1), (4, 0), (5, 0), (5, 6), (6, 0), (6, 2)]

/-- The 10 curve fibres of the product family settled by the normal census (`f = v`). -/
def prodFibs23 : List (ℕ × ℕ) :=
  [(1, 5), (2, 3), (3, 1), (3, 2), (4, 3), (4, 5), (5, 4), (5, 5), (6, 1), (6, 3)]

/-- The 10 curve fibres of the dual-sum family settled by the normal census (`f = v`). -/
def dualFibs23 : List (ℕ × ℕ) :=
  [(0, 5), (2, 1), (2, 3), (3, 4), (3, 5), (4, 3), (4, 5), (5, 1), (5, 2), (6, 3)]

/-- The 14 flat fibres of the sum family: `f = a` and `f = a - 1`. -/
def sumFlat23 : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6),
    (0, 6), (1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (6, 5)]

/-- The 12 flat fibres of the product family: `f = 0` and `f = 6`. -/
def prodFlat23 : List (ℕ × ℕ) :=
  [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (6, 6)]

/-- The 12 flat fibres of the dual-sum family: `f = 0` and `f = 6`. -/
def dualFlat23 : List (ℕ × ℕ) :=
  [(0, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (0, 6), (2, 6), (3, 6), (4, 6), (5, 6), (6, 6)]

/-! ## The curve fibres lie on the families -/

/-- The fibre lies on the sum family. The congruences are written without subtraction. -/
def onSum23 (f : Fib) : Bool :=
  decide ((f.d + f.a) % 7 = (1 + 2 * f.b) % 7) && f.v == 1 && f.rho == 0 &&
    (sumFibs23.contains (f.a, f.b) || sumFlat23.contains (f.a, f.b))

/-- The fibre lies on the product family. -/
def onProd23 (f : Fib) : Bool :=
  decide (f.b % 7 = (1 + f.a * f.v) % 7) && decide (f.d % 7 = (f.a * f.v * f.v) % 7) &&
    decide ((2 * f.a * f.rho) % 7 = 1) &&
    (prodFibs23.contains (f.a, f.v) || prodFlat23.contains (f.a, f.v))

/-- The fibre lies on the dual-sum family. -/
def onDual23 (f : Fib) : Bool :=
  decide ((f.b + 1 + f.v) % 7 = (f.v * f.a) % 7) &&
    decide ((f.d + f.v * f.v) % 7 = (1 + f.v * f.v * f.a) % 7) &&
    decide ((2 * f.a * f.rho) % 7 = (1 + 2 * f.rho) % 7) &&
    (dualFibs23.contains (f.a, f.v) || dualFlat23.contains (f.a, f.v))

/-- A curve fibre with direction `(1 : v)`: it lies on one of the three families, and `E₀` is the
curve of that family. -/
def curveOne23 (f : Fib) : Bool :=
  f.u == 1 &&
    ((onSum23 f && curveE0 f 0) || (onProd23 f && curveE0 f 1) || (onDual23 f && curveE0 f 2))

/-- A curve fibre: direction `(1 : v)` as above, or direction `(0 : 1)` and the exchanged fibre
`(d, b, a; 1 : 0; ρ)` is one of the first kind. -/
def curveOK23 (f : Fib) : Bool :=
  curveOne23 f || (f.u == 0 && f.v == 1 && curveOne23 ⟨f.d, f.b, f.a, 1, 0, f.rho⟩)

/-- All curve fibres of the leading census of Lemma 23.8. -/
def curveChk23 : Bool :=
  Cen23.curveFibs23.all fun c =>
    curveOK23 ⟨c.getD 0 0, c.getD 1 0, c.getD 2 0, c.getD 3 0, c.getD 4 0, c.getD 5 0⟩

end Norm23

end NahmDR
