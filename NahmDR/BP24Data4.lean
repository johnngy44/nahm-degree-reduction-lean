import NahmDR.BP24Census

/-!
# The boundary pairs: the coefficients modulo `7`, as polynomial congruences

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.18. The
census of `BP24Census.lean` works with the lists of coefficients modulo `7` of `BP24Lit.lean`. A
compiled run (`native_decide`, about twenty minutes, like `BP24Data`) checks that these lists are
the reductions of the actual coefficients, in a form that the residue argument can use directly:
for the first-order variable `k` (`Q, εa, εb, εR`) of the equation `i`,

  (coefficient of the variable `k` in `linE z i`) `− X^{s−50} · P(X)`

has all its coefficients divisible by `7`, where `P` is the list `toF s lit` read as a polynomial
in `X` and `s = shiftZ z`; and likewise `K̄ᵢ − X^{4j+s−50} · P_K(X)` for the base coefficient.
-/

namespace NahmDR

namespace BP

open Calc QPoly Univ Univ5 Deriv7 Soft24

/-- A list of coefficients modulo `7`, as a polynomial in the variable `i` (of `nv`). -/
def liftF (nv i : ℕ) (P : List ℕ) : QPoly := hornerQ nv (var nv i) (P.map Int.ofNat)

/-- The coefficient of the first-order variable `k` of `L` is `X^{s−50} P(X)` modulo `7`. -/
def resLin (z k : ℕ) (L : QPoly) (lit : List (ℕ × ℕ)) : Bool :=
  smallOK (normalize (sub (cancelL (groupAt k 1 L))
    (mul (pow nvL (xL 0) (shiftZ z - 50)) (liftF nvL 0 (toF (shiftZ z) lit)))))

/-- The base coefficient `K̄ᵢ` is `X^{4j+s−50} P_K(X)` modulo `7`. -/
def resK (z i : ℕ) : Bool :=
  smallOK (normalize (sub (kbar (i + 1) (baseE z i))
    (mul (pow nvZ (xZ 3) (4 * (i + 1) + shiftZ z - 50))
      (liftF nvZ 3 (toF (shiftZ z) (litK z i))))))

/-- All the congruences. -/
def resChk : Bool :=
  [0, 1, 2, 3].all fun i =>
    let K := KA (i + 1)
    [0, 1].all fun z =>
      let L := (linE z i K).1
      resLin z 5 L (litN z i) && resLin z 6 L (litLa z i) && resLin z 7 L (litLb z i) &&
        resLin z 8 L (litLR z i) && resK z i

theorem resChk_ok : resChk = true := by
  native_decide

end BP

end NahmDR
