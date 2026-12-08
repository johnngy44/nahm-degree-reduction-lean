import NahmDR.FP24Defs
import NahmDR.FP24Lit
import NahmDR.BP24Data3
import NahmDR.BP24Data4

/-!
# The five flat pairs: the checks of the computations

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections
24.13–24.14. The check `fpChk i` of the equation `Eᵢ` (run by `native_decide` in
`FP24Data0`–`FP24Data3`, one file for each equation so that they compile in parallel) says, for
`c = 1, …, 5`:

* every term of the base contains `t^{2j} τ` (`j = i + 1`), the base is `7`-integral and has
  only the variables `t, u, τ, X`, and its coefficient of `t^{2j} τ` at `u = 0` is `fK c i`
  modulo `7`;
* the first-order computation has its flag, its kept part has only the variables
  `X, 1/X, Q, εa, εb, εR`, and its coefficients of `Q, εa, εb, εR` modulo `7` are
  `fN, fLa, fLb, fLR`;
* all exponents of `X` lie in the window `−50, …, 49` of the literals;
* the congruences in the form used by the residue argument (as in `BP24Data4.lean`):
  (coefficient of the variable `k`) `− X^{s−50} P(X)` has all its coefficients divisible by
  `7`, where `P` is the literal read as a polynomial and `s = shiftF c`; likewise for `K̄`.
-/

namespace NahmDR

namespace FP

open Calc QPoly Univ Univ5 Deriv7 Soft24 BP

/-- The common shift of the literals of the case `c`: their smallest index. -/
def shiftF (c : ℕ) : ℕ :=
  (((List.range 4).map fun i => fN c i ++ fLa c i ++ fLb c i ++ fLR c i ++ fK c i).flatten.map
    (·.1)).foldr min 100

/-- The coefficient of the first-order variable `k` of `L` is `X^{s−50} P(X)` modulo `7`. -/
def resLinF (c k : ℕ) (L : QPoly) (lit : List (ℕ × ℕ)) : Bool :=
  smallOK (normalize (sub (cancelL (groupAt k 1 L))
    (mul (pow nvL (xL 0) (shiftF c - 50)) (liftF nvL 0 (toF (shiftF c) lit)))))

/-- The base coefficient `K̄ᵢ` is `X^{4j+s−50} P_K(X)` modulo `7`. -/
def resKF (c i : ℕ) (B : QPoly) : Bool :=
  smallOK (normalize (sub (kbarF (i + 1) B)
    (mul (pow nvZ (xZ 3) (4 * (i + 1) + shiftF c - 50))
      (liftF nvZ 3 (toF (shiftF c) (fK c i))))))

/-- All the checks for one flat pair and one equation. -/
def eqChkF (c i : ℕ) (K : QPoly × Bool) : Bool :=
  let B := baseEF c i
  let P := linPreF c i K
  let L := (keepL P.1).filter fun t => edeg t.1 == 1
  baseOKF (i + 1) B && intOK B && baseShape B && colKF (i + 1) B == fK c i && P.2 &&
    linShape P.1 && colL 5 L == fN c i && colL 6 L == fLa c i && colL 7 L == fLb c i &&
    colL 8 L == fLR c i && (L.all fun t => inWin (expL t.1)) &&
    ((kbarF (i + 1) B).all fun t =>
      inWin (Int.ofNat (t.1.getD 3 0) - Int.ofNat (4 * (i + 1)))) &&
    resLinF c 5 L (fN c i) && resLinF c 6 L (fLa c i) && resLinF c 7 L (fLb c i) &&
    resLinF c 8 L (fLR c i) && resKF c i B

/-- The checks of the equation `Eᵢ` for the five flat pairs. -/
def fpChk (i : ℕ) : Bool :=
  let K := KA (i + 1)
  K.2 && [1, 2, 3, 4, 5].all fun c => eqChkF c i K

end FP

end NahmDR
