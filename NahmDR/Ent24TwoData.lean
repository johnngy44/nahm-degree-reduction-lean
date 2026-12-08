import NahmDR.Ent24RedData

/-!
# The isolated points of the entry table: the reduced forms inside `KA j`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.3. For
the comparison of two places (`Ent24Two.lean`) the exact division of `Ent24MidData.lean` and
`Ent24RedData.lean` is needed for the form `KA j` itself, with its terms in `τ`: modulo `7`,

  `KA j ≡ X^{eⱼ} G₀^{j+1} (X − τB)² · R′ⱼ + τ · (KA j)_τ`,   `j = 2, 3, 4`,

where `(KA j)_τ` (`tauQ`) collects the terms of `KA j` that contain `τ`, divided by `τ`
(`twoChk_ok`, one compiled run). A congruence modulo `7` between `7`-integral polynomials
contracts the difference of the values at two integral points by `7⁻¹`, so this identity can be
used at two places at once.
-/

namespace NahmDR

namespace Ent24

open Calc QPoly Univ Univ5 Deriv7 Soft24 BP

/-- The terms that contain `τ = x₈`, divided by `τ`. -/
def tauQ (p : QPoly) : QPoly :=
  (p.filter fun t => decide (1 ≤ t.1.getD 8 0)).map fun t => (t.1.set 8 (t.1.getD 8 0 - 1), t.2)

/-- The unit factor `X^{eⱼ} G₀^{j+1} (X − τB)²`. -/
def UF (j : ℕ) : QPoly :=
  mul (mul (pow nvA (xA 6) (xe j)) (pow nvA g0 (j + 1))) (pow nvA softF 2)

/-- The check for one form. -/
def twoK (j : ℕ) (K : QPoly) : Bool :=
  smallOK (normalize (sub K (add (mul (UF j) (Rr j)) (mul (xA 8) (tauQ K))))) &&
    intOK (tauQ K) && intOK (UF j)

/-- The check for `KA j` (computed once). -/
def twoOne (j : ℕ) : Bool := twoK j (KA j).1

/-- The check for `j = 2, 3, 4`. -/
def twoChk : Bool := [2, 3, 4].all twoOne

theorem twoChk_ok : twoChk = true := by native_decide

end Ent24

end NahmDR
