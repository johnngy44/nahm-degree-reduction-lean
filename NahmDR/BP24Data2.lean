import NahmDR.BP24Lit

/-!
# The boundary pairs: the shape checks

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections
24.17–24.18. A second compiled run (`native_decide`, about twenty minutes, like `BP24Data`)
checks the shapes that the value lemmas need, so that the coefficients read off modulo `7` in
`BP24Data` are the coefficients of the actual equations:

* `wMax Ψⱼ = 4j`: the base carries exactly the factor `X^{4j}` (`colK` uses this exponent);
* the base `baseE z i` has only the variables `t, u, τ, X` (`X𝔇` is gone);
* the kept first-order part (before the filter `edeg = 1` of `linE`) has only the variables
  `X, 1/X, Q, εa, εb, εR` (the four `Aₖ` and `τB` are gone).
-/

namespace NahmDR

namespace BP

open Calc QPoly Univ Univ5 Deriv7 Soft24

/-- The base has only the variables `t, u, τ, X`. -/
def baseShape (p : QPoly) : Bool :=
  p.all fun t => decide (t.1.length ≤ 5) && t.1.getD 4 0 == 0

/-- The polynomial whose kept part `linE` filters. -/
def linPre (z i : ℕ) (K : QPoly × Bool) : QPoly :=
  if i = 0 then sub (linK z K).1 (e0x z).1 else (linK z K).1

/-- The kept first-order part has only the variables `X, 1/X, Q, εa, εb, εR` (and no `u, τ, t`,
by `keepL`). -/
def linShape (p : QPoly) : Bool :=
  (keepL p).all fun t => decide (t.1.length ≤ 14) && t.1.getD 9 0 == 0 &&
    t.1.getD 10 0 == 0 && t.1.getD 11 0 == 0 && t.1.getD 12 0 == 0 && t.1.getD 13 0 == 0

/-- All the shape checks. -/
def shapeChk : Bool :=
  ([1, 2, 3, 4].all fun j => wMax (psiLit j) == 4 * j) &&
    [0, 1, 2, 3].all fun i =>
      let K := KA (i + 1)
      baseShape (baseE 0 i) && baseShape (baseE 1 i) && linShape (linPre 0 i K) &&
        linShape (linPre 1 i K)

theorem shapeChk_ok : shapeChk = true := by
  native_decide

end BP

end NahmDR
