import NahmDR.BP24Data2

/-!
# The boundary pairs: the exponent ranges

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.18. The
coefficients modulo `7` of `BP24Data` (`laur7`) cover the exponents `−50, …, 49` of `X`. A third
compiled run (`native_decide`, about twenty minutes, like `BP24Data`) checks that every term of the
first-order part `linE` and of the base coefficient `K̄` has its exponent in that window, so that
the reductions of the actual coefficients are the literals.
-/

namespace NahmDR

namespace BP

open Calc QPoly Univ Univ5 Deriv7 Soft24

/-- The exponent `e` of a term satisfies `−50 ≤ e < 50`. -/
def inWin (e : ℤ) : Bool := decide (0 ≤ e + 50) && decide (e + 50 < 100)

/-- All the exponents of the first-order part and of `K̄` lie in the window. -/
def rangeChk : Bool :=
  [0, 1, 2, 3].all fun i =>
    let K := KA (i + 1)
    [0, 1].all fun z =>
      ((linE z i K).1.all fun t => inWin (expL t.1)) &&
        ((kbar (i + 1) (baseE z i)).all fun t =>
          inWin (Int.ofNat (t.1.getD 3 0) - Int.ofNat (4 * (i + 1))))

theorem rangeChk_ok : rangeChk = true := by
  native_decide

end BP

end NahmDR
