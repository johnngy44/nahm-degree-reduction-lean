import NahmDR.UnivDefs

/-!
# The product chart: definitions

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition
`canx:up:prop:unitpart`, the curve class `(τ, C/B, r/B²) ≡ (1, -1, 4)` of the product curve
`XY = 1`.

The chart of the universal `Ψⱼ` (`UnivDefs.lean`) on the product curve. `W = 1/X` is carried in
the variable `0`, which `PsiUs` does not use, so `Y₀ = W`. The transverse coordinates are
`δ = τ - (1 + h)²`, `e = 1/B`, `σ = C/B + 1 + h`. After the substitutions `prodSubs`, monomials
`Wᵇ Xᵃ` are cancelled (`cancelXW`, valid where `WX = 1`).

`prodChk`: `e^{j+1}Ψⱼ + X^{3j} Lⱼ(δ, -eh, σ; W)` consists of remainder terms (`flatOK`), where
`Lⱼ = Lflat j` is the linear part of the flat chart. So the product chart is the flat chart at
`X' = 1/X`, as the first-coordinate transformation of the paper predicts, and the linear algebra
of `UFlat.lean` applies again.
-/

namespace NahmDR

namespace Univ

open Calc QPoly

/-- `W = 1/X`, in the variable `0`. -/
def vW : QPoly := var nvU 0

/-- `C/B = σ - 1 - h`. -/
def sCp : QPoly := add vs (sub (const nvU (-1)) vh)

/-- `τ + Y₀ = δ + (1 + h)² + W`. -/
def s11p : QPoly := add vd (add (mul (add (const nvU 1) vh) (add (const nvU 1) vh)) vW)

/-- `D₀ = (1 + X)(τ + W) - h² = (1 + X)τ - h² + (W + 1)`, using `XW = 1`. -/
def sDp : QPoly :=
  add (sub (mul vX1 (add vd (mul (add (const nvU 1) vh) (add (const nvU 1) vh)))) (mul vh vh))
    (add vW (const nvU 1))

/-- The substitutions of the product chart, in order. -/
def prodSubs : List (ℕ × QPoly) :=
  [(6, const nvU 1), (7, sCp)] ++ (List.range 9).map (fun k => (8 + k, evalPQ nvU k vX)) ++
    (List.range 9).map (fun k => (17 + k, evalPQ nvU k vW)) ++
    [(4, vh), (5, vX1), (3, s11p), (2, sDp)]

/-- Cancel `Wᵇ Xᵃ` to `W^{b-m} X^{a-m}`, `m = min a b` (`W` is the variable `0`, `X` is `26`). -/
def cancelMon : Mon → Mon
  | [] => []
  | b :: es => (b - min (es.getD 25 0) b) :: es.set 25 (es.getD 25 0 - min (es.getD 25 0) b)

/-- Cancel `WX = 1` in every term, and sort. -/
def cancelXW (p : QPoly) : QPoly := normalize (p.map fun t => (cancelMon t.1, t.2))

/-- `e^{j+1} Ψⱼ` on the product chart. -/
def prodPoly (P : List QPoly) (j : ℕ) : QPoly :=
  cancelXW (substAll prodSubs (eHomog j (get P j)))

/-- `Lflat j` at `X := W`, `h := -h`. -/
def LflatW (j : ℕ) : QPoly := substVar 27 (neg vh) (substVar 26 vW (Lflat j))

/-- The linear part on the product chart: `-X^{3j} Lⱼ(δ, -eh, σ; W)`. -/
def Lprod (j : ℕ) : QPoly := cancelXW (mul (smul (-1) (pow nvU vX (3 * j))) (LflatW j))

/-- The exponents of the variables `2, …, 25` vanish. -/
def midZero (m : Mon) : Bool := (List.range 24).all fun k => decide (m.getD (k + 2) 0 = 0)

/-- The substituted polynomials involve only the chart variables and are `7`-integral; every
universal variable `2, …, 25` is substituted at most once. -/
def prodSubsChk : Bool :=
  (prodSubs.all fun is => decide (2 ≤ is.1 ∧ is.1 < 26) &&
    is.2.all fun t => midZero t.1 && decide (¬ 7 ∣ t.2.den)) &&
  decide ((prodSubs.map Prod.fst).Nodup)

/-- The product chart: the remainders. -/
def prodChk (P : List QPoly) : Bool :=
  [2, 3, 4].all fun j => (sub (prodPoly P j) (Lprod j)).all flatOK

/-- All checks of the product chart, run once. -/
def prodChecks : Bool := prodSubsChk && prodChk (psiFrom EU)

end Univ

end NahmDR
