import NahmDR.Int24Defs

/-!
# The conic chart of the integral zero-cubic rows: the definitions

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 17. In the
chart `a = tα`, `b = 1 + tβ`, `d = tγ`, `D = tδ` (`q = tS`), the leading form of `h^{3j} Ψⱼ` is

  `Hⱼ(h, δ) = Σ_{m ≤ 2j} δ^m S₁(h)^{e_m} K̃ⱼₘ^{lo}`,   `e_m = max(2j − 2m, 0)`,

where `S₁ = −γh³ − (β + 2γ)h² + (2α + β)h + α` is `S` at `t = 0` and `K̃ⱼₘ^{lo}` is the part of
`K̃ⱼₘ` (`Cusp24Defs.kTil`) of degree `N_m = 2j − m − e_m` in `a, b − 1, d`, with `a, b − 1, d`
replaced by `α, β, γ`. The part is computed by a truncated substitution (`toKT`): after each
substitution only the terms of degree at most `N_m` are kept, and the flag records that the
polynomials so far were `7`-integral. `Con24Data.lean` checks that every kept term has degree
exactly `N_m`; `Con24.lean` proves `‖h^{3j} Ψⱼ − t^{2j} Hⱼ‖ ≤ ‖t‖^{2j+1}`.

Variables of `Hⱼ`: `0: h`, `3: α`, `4: β`, `5: γ`, `6: B`, `7: C`, `18: δ`, `26: 1/h`.
-/

namespace NahmDR

namespace Con24

open Calc QPoly Univ Deriv7 Cen22 Trunc22 Wt22 Cusp24

/-- The terms of degree at most `N` in `a, b − 1, d`. -/
def keep3 (N : ℕ) (p : QPoly) : QPoly := p.filter fun t => decide (deg3 t.1 ≤ N)

/-- Substitute `s` for the variable `i` and keep the terms of degree at most `N`; the flag says
that the polynomials so far were `7`-integral. -/
def step3 (N i : ℕ) (s : QPoly) (A : QPoly × Bool) : QPoly × Bool :=
  let r := substVarB i s A.1
  (keep3 N r, A.2 && intOK r)

/-- The truncated `toK`. -/
def toKT (N : ℕ) (p : QPoly) : QPoly × Bool :=
  let A := step3 N 30 zb (step3 N 32 sY0 (step3 N 31 sX (step3 N 2 qP (p, intOK p))))
  (cancelXW A.1, A.2)

/-- `N_m = 2j − m − e_m`. -/
def nN (j m : ℕ) : ℕ := 2 * j - m - qExp j m

/-- The leading part of `K̃ⱼₘ`. -/
def kLead (j m : ℕ) : QPoly × Bool := toKT (nN j m) (preK j m (chartN j))

/-- Every term has degree exactly `N`. -/
def loOK (N : ℕ) (K : QPoly) : Bool := K.all fun t => deg3 t.1 == N

/-- `δ`. -/
def zdel : QPoly := xC 18

/-- `S₁ = −γh³ − (β + 2γ)h² + (2α + β)h + α`. -/
def s1P : QPoly :=
  add (add (add (smul (-1) (mul zd (pow nvC zh 3)))
    (smul (-1) (mul (add zbe (smul 2 zd)) (pow nvC zh 2))))
    (mul (add (smul 2 za) zbe) zh)) za

/-- The term `δ^m S₁^{e_m} K̃ⱼₘ^{lo}`. -/
def hTerm (j m : ℕ) : QPoly :=
  mul (pow nvC zdel m) (mul (pow nvC s1P (qExp j m)) (kLead j m).1)

/-- `Σ_{m < M} δ^m S₁^{e_m} K̃ⱼₘ^{lo}`. -/
def hSum (j : ℕ) : ℕ → QPoly
  | 0 => []
  | M + 1 => add (hSum j M) (hTerm j M)

/-- The leading form `Hⱼ`. -/
def hP (j : ℕ) : QPoly := hSum j (2 * j + 1)

/-- The variables of `K̃^{lo}`. -/
def varsH : List ℕ := [0, 3, 4, 5, 6, 7, 26]

/-- The checks for one part, given `p = chartN j`. -/
def conPart (j m : ℕ) (p : QPoly) : Bool :=
  let A := toKT (nN j m) (preK j m p)
  preOK j m p && (A.2 && (intOK A.1 && (loOK (nN j m) A.1 && Norm22.varsOK varsH A.1)))

/-- The checks for `j`: `chartN j` is integral, its parts of degree `m ≤ 2j` contain `Q^{e_m}`, the
truncated substitutions were integral, and every kept term has degree `N_m` in the variables
`varsH`. The normal form is computed once. -/
def conOne (j : ℕ) : Bool :=
  let p := chartN j
  intOK p && (List.range (2 * j + 1)).all fun m => conPart j m p

/-- `c · Π xᵢ^{eᵢ}`. -/
def monP (c : ℚ) (l : List (ℕ × ℕ)) : QPoly :=
  smul c (l.foldr (fun p acc => mul (pow nvC (xC p.1) p.2) acc) (cC 1))

/-- A sum of polynomials. -/
def sumP (l : List QPoly) : QPoly := l.foldr add []

/-- `(S − S₁)/t` in `h, α, β, γ, t` (variables `0, 3, 4, 5, 16`). -/
def eP : QPoly :=
  sumP [monP (1) [(0, 3), (5, 2)],
    monP (-1) [(0, 2), (4, 3), (16, 1)],
    monP (-2) [(0, 2), (4, 2), (5, 1), (16, 1)],
    monP (-2) [(0, 2), (4, 2)],
    monP (-4) [(0, 2), (4, 1), (5, 1)],
    monP (2) [(0, 1), (3, 1), (4, 3), (16, 2)],
    monP (6) [(0, 1), (3, 1), (4, 2), (16, 1)],
    monP (6) [(0, 1), (3, 1), (4, 1)],
    monP (1) [(0, 1), (4, 4), (16, 2)],
    monP (3) [(0, 1), (4, 3), (16, 1)],
    monP (3) [(0, 1), (4, 2)],
    monP (-1) [(3, 2), (4, 3), (16, 3)],
    monP (-3) [(3, 2), (4, 2), (16, 2)],
    monP (-3) [(3, 2), (4, 1), (16, 1)],
    monP (-1) [(3, 2)],
    monP (1) [(3, 1), (4, 3), (16, 2)],
    monP (3) [(3, 1), (4, 2), (16, 1)],
    monP (3) [(3, 1), (4, 1)]]


end Con24

end NahmDR
