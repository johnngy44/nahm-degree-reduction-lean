import NahmDR.Norm23Sum
import NahmDR.Norm23Prod
import NahmDR.Norm23Dual

/-!
# The normal census of Lemma 23.8: the checked data

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.8.
The census of the 31 non-flat curve fibres (`Norm23Sum.lean`, `Norm23Prod.lean`,
`Norm23Dual.lean`), and the check that every curve fibre of the leading census lies on one of
the three families with `E₀` its curve (`curveChk23_ok`).
-/

namespace NahmDR.Norm23

open Calc QPoly Univ Deriv7 FPoly Top5 Cen22 Trunc22 Norm22

/-- **The normal census of the non-flat curve fibres**: 31 fibres, 400 directions each. -/
theorem census_sum23 : censusFam false famSum sumFibs23 = true := census_of_all famAll_sum23

theorem census_prod23 : censusFam false famProd prodFibs23 = true := census_of_all famAll_prod23

theorem census_dual23 : censusFam true famDual dualFibs23 = true := census_of_all famAll_dual23

theorem curveChk23_ok : curveChk23 = true := by native_decide

/-- **Every curve fibre of Lemma 23.8** lies on one of the three families with `E₀` its curve,
or is the exchange of such a fibre. -/
theorem curveOK23_of_isCurve {f : Fib} (h : Cen23.isCurve23 f = true) : curveOK23 f = true := by
  obtain ⟨a, b, d, u, v, rho⟩ := f
  have hm : [a, b, d, u, v, rho] ∈ Cen23.curveFibs23 := of_decide_eq_true h
  have h1 := curveChk23_ok
  unfold curveChk23 at h1
  have h2 := List.all_eq_true.mp h1 _ hm
  first
    | exact h2
    | simpa using h2

end NahmDR.Norm23
