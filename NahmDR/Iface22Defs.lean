import NahmDR.Deep22Defs

/-!
# The shallow and interface places: the checks

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.2,
"Shallow and interface places". At a nonsoft place with `0 < v(D) ≤ k` the weighted identities
`Cⱼ(L, T, W) + Eⱼ` are read through their leading terms: `L³T` in `C₂` and `L⁴W` in `C₃` for
`v(D) < k` (where `‖L‖ > 1`), and `L²/2` in `C₁` on the interface `v(D) = k` (where `‖L‖ = 1`).
This file has the Boolean checks on the table of coefficients `cTab` that say which terms are
dominated; `Iface22Data.lean` evaluates them and `Iface22.lean` uses them.

A term `c Lⁱ Tᵐ Wˡ` is written `(c, i, m, l)`.
-/

namespace NahmDR

namespace Iface22

open Calc QPoly Univ Deriv7 FPoly Top5 Cen22 Trunc22 Wt22 Deep22

/-- The term `L³T` of `C₂`. -/
def isL31 (t : ℚ × ℕ × ℕ × ℕ) : Bool := t.2.1 == 3 && t.2.2.1 == 1 && t.2.2.2 == 0

/-- The term `L⁴W` of `C₃`. -/
def isL41 (t : ℚ × ℕ × ℕ × ℕ) : Bool := t.2.1 == 4 && t.2.2.1 == 0 && t.2.2.2 == 1

/-- The term `L²/2` of `C₁`. -/
def isL2 (t : ℚ × ℕ × ℕ × ℕ) : Bool := t.2.1 == 2 && t.2.2.1 == 0 && t.2.2.2 == 0

/-- The coefficients of the forms are `7`-integral. -/
def tabInt : Bool := [1, 2, 3, 4].all fun j => (cTab j).all fun t => decide (¬ 7 ∣ t.1.den)

/-- `C₂`: apart from `L³T`, every term has degree at most two in `L` and contains `T` or `W`. -/
def chkS2 : Bool :=
  (cTab 2).all fun t => isL31 t || (decide (t.2.1 ≤ 2) && decide (1 ≤ t.2.2.1 + t.2.2.2))

/-- `C₃`: apart from `L⁴W`, every term has degree at most four in `L` and degree at least two
in `T, W`. -/
def chkS3 : Bool :=
  (cTab 3).all fun t => isL41 t || (decide (t.2.1 ≤ 4) && decide (2 ≤ t.2.2.1 + t.2.2.2))

/-- `C₁`: apart from `L²/2`, every term contains `T` or `W`. -/
def chkI1 : Bool := (cTab 1).all fun t => isL2 t || decide (1 ≤ t.2.2.1 + t.2.2.2)

/-- `W = HD` as a polynomial of the chart: `7`-integral, and every term contains `D`. -/
def chkWD : Bool := intOK wW && hasV 33 wW

/-- All the checks of this file. -/
def ifaceChk : Bool := tabInt && chkS2 && chkS3 && chkI1 && chkWD

end Iface22

end NahmDR
