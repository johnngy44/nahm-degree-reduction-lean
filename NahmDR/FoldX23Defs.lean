import NahmDR.Cen23Defs

/-!
# Section 23.9: a fold excludes the determinant-unit places (definitions)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.9,
"A fold excludes the determinant-unit part". By Lemma 23.6 a fold place with `θB ≡ 1` has
`θ²r ≡ ρ ≠ 0` and `bθB ≡ hθC`, `2hρ ≡ (θB)²`, so `θC ≡ 2bρ` (for `b ≡ 0` and the chart with
`h` a unit, `θC ≡ 0`). A determinant-unit place lies in the fibre `(a, b, d, 1, 2bρ, ρ)` of the
leading census of Lemma 23.8 (`Cen23Defs.lean`); for every such fibre the builder has no point
and the fibre is not a curve fibre (`foldX23All`), so there is no determinant-unit place.
-/

namespace NahmDR

namespace FoldX23

open Cen22 Cen23

/-- The fibre of a determinant-unit place beside a fold: direction `(1 : 2bρ)`, scalar `ρ`. -/
def foldFib (a b d rho : ℕ) : Fib := ⟨a, b, d, 1, (2 * b * rho) % 7, rho⟩

/-- **The check**: for every matrix residue of `M23` and `ρ ≠ 0` the fold fibre is not a curve
fibre and has no point. -/
def foldX23All : Bool :=
  M23.all fun t => ([1, 2, 3, 4, 5, 6] : List ℕ).all fun rho =>
    !isCurve23 (foldFib t.1 t.2.1 t.2.2 rho) &&
      (buildW23 cp0 (foldFib t.1 t.2.1 t.2.2 rho)).pt.isNone

end FoldX23

end NahmDR
