import NahmDR.Ent24PairDefs

/-!
# The isolated points of the entry table: `S₀` is a unit

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.3. At
each of the `108` pairs with a point `(x₀, T₀, S₀)` (`Ent24PairDefs.pairOut`, outcome `2`), the
residue `S₀` is not divisible by `7` (`sUnitChk_ok`, `native_decide`). So `S = (XY − 1)/D` is a
unit at a place over the point, and the place is at equal depth: `‖XY − 1‖ = ‖D‖ = ‖t‖`.
-/

namespace NahmDR

namespace Ent24

open Calc QPoly Univ Univ5 Deriv7 Soft24 BP

/-- An outcome without a point, or with `S₀` prime to `7`. -/
def sUnitO (o : ℕ × ℕ × ℕ × ℕ) : Bool := o.1 != 2 || o.2.2.2 % 7 != 0

/-- The check at all pairs. -/
def sUnitChk : Bool :=
  dirs57.all fun d => (List.range 7).all fun u => sUnitO (pairOut d.1 d.2.1 d.2.2 u)

theorem sUnitChk_ok : sUnitChk = true := by native_decide

end Ent24

end NahmDR
