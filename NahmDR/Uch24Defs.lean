import NahmDR.Con24L2Defs
import NahmDR.Uch24Lit

/-!
# The determinant-unit chart of the integral zero-cubic rows: the definitions

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 17 and 20.2.
For the matrix `(a, b; b, d)` with `a`, `β = b − 1`, `d` small and a unit `h = a + X`, the
determinant `D = hessDet` may be a unit. Splitting `h^{3j} Ψⱼ = chartN j` by the degree `m` in
`D, U, V` (`Cusp24Defs.grpD`), the part of degree `m` is `D^m q^{e_m} K̃ⱼₘ` with
`e_m = 2j − 2m` for `m < j`, and `q` is small. So to first order in `a, β, d`

  `h^{3j} Ψⱼ ≈ Σ_{j ≤ m ≤ 3j} D^m · (K̃ⱼₘ to first order)`   (`ucSum j`),

where the first-order part is computed by the truncated substitution `Con24Defs.toKT 1`, after
dropping the terms of degree at least two in `Q` (`keepQ`). The checks `ucOne j` say: the
degree in `D, U, V` is at most `3j`, the parts are `7`-integral, the flags of the truncated
substitutions hold, only the variables `h, a, β, d, B, C, 1/h` occur, and `ucSum j` agrees modulo
`7` with the literal `sUj` (`Uch24Lit.lean`). At the centres `(B₀, C₀) = (0,0), (0,1), (1,0)`
(`j = 2, 4`) the shifted polynomial `ucSum j (B₀ + B, C₀ + C)` has no constant part in
`a, β, d, B, C` (exactly), is integral, and its linear part agrees with `sGjc` modulo `7`.
-/

namespace NahmDR

namespace Con24

open Calc QPoly Univ Deriv7 Cen22 Trunc22 Wt22 Cusp24

/-- The terms of degree at most one in `Q` (variable `2`). -/
def keepQ (p : QPoly) : QPoly := p.filter fun t => decide (t.1.getD 2 0 ≤ 1)

/-- `Σ_{j ≤ m < M} D^m · (first-order part of K̃ⱼₘ)` (`D` at `x₁₈`), with the flag of the checks
of the parts `m < M`: `preOK`, integrality of `preK`, and for `m ≥ j` the flag of the truncated
substitution and the variables. Every part is computed once. -/
def ucAcc (j : ℕ) (p : QPoly) : ℕ → QPoly × Bool
  | 0 => ([], true)
  | M + 1 =>
    let S := ucAcc j p M
    let K := preK j M p
    let ok := S.2 && (preOK j M p && intOK K)
    if M < j then (S.1, ok) else
      let A := toKT 1 (keepQ K)
      (add S.1 (mul (pow nvC zdel M) A.1), ok && (A.2 && Norm22.varsOK varsH A.1))

/-- The first-order part of `h^{3j} Ψⱼ` in the determinant-unit chart. -/
def ucSum (j : ℕ) : QPoly := (ucAcc j (chartN j) (3 * j + 1)).1

/-- The degree in `a, β, d, B, C` (variables `3, …, 7`). -/
def deg5 (m : Mon) : ℕ := sdegL [3, 4, 5, 6, 7] m

/-- `B ↦ B₀ + B`, `C ↦ C₀ + C`. -/
def shiftBC (B0 C0 : ℕ) (p : QPoly) : QPoly :=
  normalize (substVarB 7 (add (cC C0) zC) (substVarB 6 (add (cC B0) zB) p))

/-- The checks at the centre `(B₀, C₀)`, given `U = ucSum j`. -/
def cenOK (U : QPoly) (B0 C0 : ℕ) (s : String) : Bool :=
  let T := shiftBC B0 C0 U
  intOK T && ((T.filter fun t => deg5 t.1 == 0).isEmpty &&
    smallOK (normalize (sub (padC (T.filter fun t => deg5 t.1 == 1))
      (padC (ofNest2 (parseN2 s))))))

/-- All checks for `j`, with the literal `s` and the centres `cs`; `chartN j` is computed
once. -/
def ucOne (j : ℕ) (s : String) (cs : List (ℕ × ℕ × String)) : Bool :=
  let p := chartN j
  let R := ucAcc j p (3 * j + 1)
  intOK p && ((restD (3 * j + 1) p).isEmpty && (R.2 &&
    (intOK R.1 && (smallOK (normalize (sub (padC R.1) (padC (ofNest2 (parseN2 s))))) &&
      cs.all fun c => cenOK R.1 c.1 c.2.1 c.2.2))))

/-- The four checks. -/
def ucChk : Bool :=
  ucOne 1 sU1 [] && (ucOne 2 sU2 [(0, 0, sG2a), (0, 1, sG2b), (1, 0, sG2c)] &&
    (ucOne 3 sU3 [] && ucOne 4 sU4 [(0, 0, sG4a), (0, 1, sG4b), (1, 0, sG4c)]))

end Con24

end NahmDR
