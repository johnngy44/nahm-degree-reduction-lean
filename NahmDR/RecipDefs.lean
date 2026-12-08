import NahmDR.UnivProdDefs

/-!
# The canonical reciprocity: definitions

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section
`canx:reciprocity` and equation `deg:eq:entry-reciprocal`: the word `T₁, T₂, I, S` sends the
canonical datum `(1, -h; -h, τ)`, shifts `(B, C)`, point `(X, y)` to

`h* = 1/h`, `τ* = (1 + h² - τ)/h²`, `B* = 1/2 + (B - 1/2)/h`,
`C* = (τ - 1)(B - 1/2)/h² + C/h + (h - 1)/(2h)`, `X* = -y`, `Y* = -x`.

Here the identities for the coefficients are checked directly on the universal `Ψⱼ`
(`UnivDefs.lean`), without the single moves:

`Ψⱼ* = ((1 - x)(1 - y)/h²)^{3j} Ψⱼ` for `j = 2, 3, 4`, and
`Ψ₁* = ((1 - x)(1 - y)/h²)³ (Ψ₁ - κ D³)`,

i.e. `λⱼ* = (-1)ʲ λⱼ` and `λ₁* = κ - λ₁`, since `D* = -(1 - x)(1 - y) D/h²`.

The chart has nine variables, so monomials are padded to length `33`:
`0: 1 - x`, `1: 1 - y`, `26: 1 + X`, `27: 1 + Y`, `28: h`, `29: 1/h`, `30: τ`, `31: B`, `32: C`,
with the three monomial relations `(1 - x)(1 + X) = 1`, `(1 - y)(1 + Y) = 1`, `h · (1/h) = 1`,
cancelled by `cancel3`.
-/

namespace NahmDR

namespace Univ

open Calc QPoly

/-- The number of variables of the reciprocity chart. -/
abbrev nvR : ℕ := 33

/-- `1 - x`. -/
def rub : QPoly := var nvR 0

/-- `1 - y`. -/
def rwb : QPoly := var nvR 1

/-- `1 + X = 1/(1 - x)`. -/
def ru : QPoly := var nvR 26

/-- `1 + Y = 1/(1 - y)`. -/
def rwv : QPoly := var nvR 27

/-- `h`. -/
def rh : QPoly := var nvR 28

/-- `1/h`. -/
def rhb : QPoly := var nvR 29

/-- `τ`. -/
def rtau : QPoly := var nvR 30

/-- `B`. -/
def rB : QPoly := var nvR 31

/-- `C`. -/
def rC : QPoly := var nvR 32

/-- Pad every monomial to length `33`. -/
def pad (p : QPoly) : QPoly := p.map fun t => (mulMon t.1 (List.replicate nvR 0), t.2)

/-- `τ + Y`. -/
def s11o : QPoly := add rtau (sub rwv (const nvR 1))

/-- `D = (1 + X)(τ + Y) - h²`. -/
def sDo : QPoly := sub (mul ru s11o) (mul rh rh)

/-- The original datum in the chart variables. -/
def origSubs : List (ℕ × QPoly) :=
  (List.range 9).map (fun k => (8 + k, evalPQ nvR k (sub ru (const nvR 1)))) ++
    (List.range 9).map (fun k => (17 + k, evalPQ nvR k (sub rwv (const nvR 1)))) ++
    [(4, rh), (5, ru), (3, s11o), (2, sDo), (6, rB), (7, rC)]

/-- `τ* + Y* = 1/h² - τ/h² + (1 - x)`. -/
def s11s : QPoly := add (sub (mul rhb rhb) (mul rtau (mul rhb rhb))) rub

/-- `D* = (1 + X*)(τ* + Y*) - 1/h²`. -/
def sDs : QPoly := sub (mul rwb s11s) (mul rhb rhb)

/-- `B* = 1/2 + (B - 1/2)/h`. -/
def sBs : QPoly := add (const nvR (1 / 2)) (mul (sub rB (const nvR (1 / 2))) rhb)

/-- `C* = (τ - 1)(B - 1/2)/h² + C/h + 1/2 - 1/(2h)`. -/
def sCs : QPoly :=
  add (add (mul (mul (sub rtau (const nvR 1)) (sub rB (const nvR (1 / 2)))) (mul rhb rhb))
    (mul rC rhb)) (sub (const nvR (1 / 2)) (smul (1 / 2) rhb))

/-- The transformed datum in the chart variables. -/
def starSubs : List (ℕ × QPoly) :=
  (List.range 9).map (fun k => (8 + k, evalPQ nvR k (sub rwb (const nvR 1)))) ++
    (List.range 9).map (fun k => (17 + k, evalPQ nvR k (sub rub (const nvR 1)))) ++
    [(4, rhb), (5, rwb), (3, s11s), (2, sDs), (6, sBs), (7, sCs)]

/-- Cancel `vᵢᵃ vⱼᵇ` to `vᵢ^{a-m} vⱼ^{b-m}`, `m = min a b`. -/
def cancelPair (i j : ℕ) (m : Mon) : Mon :=
  (m.set i (m.getD i 0 - min (m.getD i 0) (m.getD j 0))).set j
    (m.getD j 0 - min (m.getD i 0) (m.getD j 0))

/-- Cancel the three relations of the chart in every term, and sort. -/
def cancel3 (p : QPoly) : QPoly :=
  normalize (p.map fun t => (cancelPair 28 29 (cancelPair 1 27 (cancelPair 0 26 t.1)), t.2))

/-- `Ψⱼ` of the original datum. -/
def origPoly (P : List QPoly) (j : ℕ) : QPoly := substAll origSubs (pad (get P j))

/-- `Ψⱼ` of the transformed datum. -/
def starPoly (P : List QPoly) (j : ℕ) : QPoly := substAll starSubs (pad (get P j))

/-- `((1 - x)(1 - y)/h²)^{3j}`. -/
def facR (j : ℕ) : QPoly := pow nvR (mul rub (mul rwb (mul rhb rhb))) (3 * j)

/-- `8h²κ = -4B²τ + 4B² - 8BCh + 4Bh + 4Bτ - 4B + 4Ch + 2h² - 2h - τ + 1`. -/
def kapNum : QPoly :=
  add (add (add (add (add (add (add (add (add (add
    (smul (-4) (mul (mul rB rB) rtau))
    (smul 4 (mul rB rB)))
    (smul (-8) (mul (mul rB rC) rh)))
    (smul 4 (mul rB rh)))
    (smul 4 (mul rB rtau)))
    (smul (-4) rB))
    (smul 4 (mul rC rh)))
    (smul 2 (mul rh rh)))
    (smul (-2) rh))
    (smul (-1) rtau))
    (const nvR 1)

/-- `κ`, with `λ₁* = κ - λ₁`. -/
def kapR : QPoly := smul (1 / 8) (mul (mul rhb rhb) kapNum)

/-- The substituted polynomials involve only the chart variables, and every universal variable
is substituted at most once. -/
def subsOK (L : List (ℕ × QPoly)) : Bool :=
  (L.all fun is => decide (2 ≤ is.1 ∧ is.1 < 26) && is.2.all fun t => midZero t.1) &&
  decide ((L.map Prod.fst).Nodup)

/-- The reciprocity identities for `Ψ₁, …, Ψ₄`. -/
def recipChk (P : List QPoly) : Bool :=
  ([2, 3, 4].all fun j =>
    decide (sub (cancel3 (starPoly P j)) (cancel3 (mul (facR j) (origPoly P j))) = [])) &&
  decide (sub (cancel3 (starPoly P 1))
    (cancel3 (mul (facR 1) (sub (origPoly P 1) (mul kapR (pow nvR sDo 3))))) = [])

/-- All checks of the reciprocity chart, run once. -/
def recipChecks : Bool := subsOK origSubs && subsOK starSubs && recipChk (psiFrom EU)

end Univ

end NahmDR
