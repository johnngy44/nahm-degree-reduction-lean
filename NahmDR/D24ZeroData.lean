import NahmDR.D24ConicData

/-!
# The component of degree `(2, 2)`: data for the decoupled case `b = 0`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4. In the coordinates `S = X + a`, `T = Y + d` (slots `35`, `36`) and at `b = 0`
(`Univ.groupAt 31 0`: the terms without `b`):

* `zeroFr1_ok`: `f_r(S, 0) = (5/24) d² (d - 1)² S³`;
* `zeroFrA0_ok`, …, `zeroFrA3_ok`: `f_r(0, T) = (5/24) a² (a - 1)² T³`, coefficient by coefficient;
* `zeroS20_ok`, `zeroS11_ok`: the coefficients of `S²` and of `S T` of `σ₂` are `0` and
  `-(5/8) a² (a - 1)² d² (d - 1)²`.
-/

namespace NahmDR.D24

open QPoly Univ Calc

/-- `X = S - a` (`S` in the slot `35`). -/
def sSX : QPoly := sub (var 37 35) (var 37 30)

/-- `Y = T - d` (`T` in the slot `36`). -/
def sSY : QPoly := sub (var 37 36) (var 37 32)

/-- A polynomial in `a, b, d, B, C, X, Y` (and `r`) in the coordinates `S, T`. -/
def toSh (p : QPoly) : QPoly := normalize (substVar 36 sSY (normalize (substVar 35 sSX p)))

/-- `(5/24) d² (d - 1)² S³`. -/
def zR1 : QPoly := smul (5 / 24) (mul (pow 37 c3K 2) (pow 37 (var 37 35) 3))

/-- `(5/24) a² (a - 1)²`. -/
def zR2 : QPoly := smul (5 / 24) (pow 37 c0K 2)

/-- `-(5/8) a² (a - 1)² d² (d - 1)²`. -/
def zR4 : QPoly := smul (-5 / 8) (mul (pow 37 c0K 2) (pow 37 c3K 2))

theorem zeroFr1_ok : eqOK (groupAt 31 0 (groupAt 36 0 (toSh frq))) zR1 = true := by native_decide

theorem zeroFrDeg : maxExp 36 (toSh frq) = 3 := by native_decide

theorem zeroFrA0_ok :
    eqOK (groupAt 35 0 (groupAt 31 0 (groupAt 36 0 (toSh frq)))) [] = true := by native_decide

theorem zeroFrA1_ok :
    eqOK (groupAt 35 0 (groupAt 31 0 (groupAt 36 1 (toSh frq)))) [] = true := by native_decide

theorem zeroFrA2_ok :
    eqOK (groupAt 35 0 (groupAt 31 0 (groupAt 36 2 (toSh frq)))) [] = true := by native_decide

theorem zeroFrA3_ok :
    eqOK (groupAt 35 0 (groupAt 31 0 (groupAt 36 3 (toSh frq)))) zR2 = true := by native_decide

theorem zeroS20_ok :
    eqOK (groupAt 31 0 (groupAt 35 2 (groupAt 36 0 (toSh sig2q)))) [] = true := by native_decide

theorem zeroS11_ok :
    eqOK (groupAt 31 0 (groupAt 35 1 (groupAt 36 1 (toSh sig2q)))) zR4 = true := by native_decide

end NahmDR.D24
