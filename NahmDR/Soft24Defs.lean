import NahmDR.Wt22Defs

/-!
# Theorem 24.1: the soft-point polynomials, truncated

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.1. At a
soft point the paper writes

  `X = h - a`,  `Y = (b² + D)/h - d`,  `B = (Z + hV)/(bπ)`,  `C = V/π`,

and studies `Pⱼ = π^{j+1} b^{j+1} h^{3j} Ψⱼ` (`j = 2, 3, 4`), a polynomial in `a, b - 1, d, D, Z, π`
with coefficients in `ℤ₍₇₎[h, 1/h, V]`. The record of a monomial is `(n, l, i, t)`: its total
degree in `a, b - 1, d` and its degrees in `D, Z, π`. All records lie in the convex hull of five
vertices `A, B, C, D, E` plus the positive orthant.

This file computes the part of `Pⱼ` whose records lie on the lower boundary of that polyhedron,
without computing `Pⱼ` (which has 484,543 terms for `j = 4`). Every product is truncated: a term
whose record dominates one of the generators `gensS j` is dropped. A generator lies strictly above
the convex hull of the vertices, so for every positive weight its weight exceeds the least weight
of a vertex (`Soft24Wt.lean`); the dropped terms are therefore smaller than the leading terms, and
`Soft24Approx.lean` bounds their contribution. The result `TS j` is compared with the explicit
boundary form `bdForm j`: `c Fⁿ hᵃ (1 + h)ᵇ Vᶜ Dˡ Zⁱ πᵗ` over the boundary records, with
`F = (2h + 1)a + (h - h²)(b - 1) - (h³ + 2h²)d` (`Soft24Data.lean`).

**Variables.** The universal variables `0, …, 29` of `Univ5`, and the chart: `a = x₃₀`,
`b - 1 = x₃₁`, `d = x₃₂`, `h = x₃₃`, `1/h = x₃₄`, `D = x₃₅`, `Z = x₃₆`, `V = x₃₇`, `π = x₃₈`,
and two auxiliary variables `ξ = x₃₉`, `η = x₄₀` standing for `X` and `Y`.

**Stage one** (`TS1`). A term `c 𝔇^{e₂} s₁₁^{e₃} s₁₂^{e₄} s₂₂^{e₅} Bⁱ Cᵏ ∏ pₖ^{…} ∏ qₖ^{…}` of the
universal `Ψⱼ` becomes `c π^{j+1-i-k} Vᵏ h^{3j} b^{j+1-i} (Z + hV)ⁱ` times the powers of the
substituted variables: `𝔇 ↦ D`, `s₁₁ ↦ η + d`, `s₁₂ ↦ -b`, `s₂₂ ↦ h`, `pₖ ↦ Pₖ(ξ)`,
`qₖ ↦ Pₖ(η)`. Its value at `ξ = X`, `η = Y` is `π^{j+1} b^{j+1} h^{3j}` times the value of the
universal term (`Soft24Approx`). The variables `ξ, η` do not enter the records.

**Stage two** (`TS`). Substitute `η ↦ (b² + D)/h - d`, then `ξ ↦ h - a`, by Horner's rule with
truncated products. Substitution only raises records, so truncating before it is harmless. For
`j = 4` this needs about six million products of terms, against two hundred million for the
direct substitution.
`tools/soft24/` has the python-flint prototypes (`trunc.py`, `two_h.py`).
-/

namespace NahmDR

namespace Soft24

open Calc QPoly Univ Univ5 Deriv7

/-! ## The chart -/

/-- The number of variables. -/
abbrev nvS : ℕ := 41

def xS (i : ℕ) : QPoly := var nvS i

def cS (c : ℚ) : QPoly := const nvS c

/-- `a`. -/
def sa : QPoly := xS 30

/-- `b - 1`. -/
def sbp : QPoly := xS 31

/-- `d`. -/
def sd : QPoly := xS 32

/-- `h`. -/
def sh : QPoly := xS 33

/-- `1/h`. -/
def shi : QPoly := xS 34

/-- `D`. -/
def sD : QPoly := xS 35

/-- `Z = bU - hV` (`U = πB`, `V = πC`). -/
def sZ : QPoly := xS 36

/-- `V = πC`. -/
def sV : QPoly := xS 37

/-- `π`. -/
def sp : QPoly := xS 38

/-- `b = 1 + (b - 1)`. -/
def sb : QPoly := add (cS 1) sbp

/-- `ξ = X`, kept as a variable until the second stage. -/
def sXi : QPoly := xS 39

/-- `η = Y`, kept as a variable until the second stage. -/
def sEta : QPoly := xS 40

/-- `X = h - a`. -/
def sX : QPoly := sub sh sa

/-- `d + Y = (b² + D)/h`. -/
def sS11 : QPoly := mul (add (mul sb sb) sD) shi

/-- `Y = (b² + D)/h - d`. -/
def sY : QPoly := sub sS11 sd

/-- `bπB = Z + hV`. -/
def sU : QPoly := add sZ (mul sh sV)

/-- `F = (2h + 1)a + (h - h²)(b - 1) - (h³ + 2h²)d`; `F/7ᵏ` reduces to the first-order cubic. -/
def sF : QPoly :=
  sub (add (mul (add (smul 2 sh) (cS 1)) sa) (mul (sub sh (mul sh sh)) sbp))
    (mul (add (pow nvS sh 3) (smul 2 (mul sh sh))) sd)

/-- The polynomial substituted for the universal variable `i`. -/
def baseS (i : ℕ) : QPoly :=
  if i = 2 then sD else if i = 3 then add sEta sd else if i = 4 then neg sb else
    if i = 5 then sh else
    if 8 ≤ i ∧ i ≤ 18 then evalPQ nvS (i - 8) sXi else
      if 19 ≤ i ∧ i ≤ 29 then evalPQ nvS (i - 19) sEta else []

/-- The universal variables that are substituted, in the order of multiplication. -/
def varsS : List ℕ := [2, 3, 4, 5] ++ List.range' 8 22

/-! ## Records and truncation -/

/-- `(n, l, i, t)`: the degree in `a, b - 1, d` and the degrees in `D, Z, π`. -/
def recOf (m : Mon) : ℕ × ℕ × ℕ × ℕ :=
  (m.getD 30 0 + m.getD 31 0 + m.getD 32 0, m.getD 35 0, m.getD 36 0, m.getD 38 0)

/-- `g ≤ e` coordinatewise. -/
def geR (e g : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (g.1 ≤ e.1) && decide (g.2.1 ≤ e.2.1) && decide (g.2.2.1 ≤ e.2.2.1) &&
    decide (g.2.2.2 ≤ e.2.2.2)

/-- The minimal records strictly above the convex hull of the five vertices of `Pⱼ`
(`tools/soft24/jgen.py`). -/
def gensS : ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | 2 => [(0, 4, 0, 2), (0, 4, 1, 1), (0, 4, 3, 0), (0, 5, 0, 1), (0, 5, 2, 0), (0, 6, 1, 0), (0, 7, 0, 0), (1, 3, 0, 2), (1, 3, 2, 1), (1, 3, 4, 0), (1, 4, 0, 1), (1, 4, 2, 0), (1, 5, 1, 0), (1, 6, 0, 0), (2, 2, 0, 3), (2, 2, 1, 2), (2, 2, 3, 1), (2, 3, 1, 1), (2, 3, 3, 0), (3, 1, 0, 3), (3, 1, 2, 2), (3, 2, 0, 2), (3, 2, 2, 1), (4, 0, 0, 4), (4, 0, 1, 3), (4, 1, 1, 2), (5, 0, 0, 3)]
  | 3 => [(0, 6, 0, 2), (0, 6, 1, 1), (0, 6, 3, 0), (0, 7, 0, 1), (0, 7, 2, 0), (0, 8, 1, 0), (0, 9, 0, 0), (1, 5, 0, 2), (1, 5, 2, 1), (1, 5, 4, 0), (1, 6, 0, 1), (1, 6, 2, 0), (1, 7, 1, 0), (1, 8, 0, 0), (2, 4, 0, 3), (2, 4, 1, 2), (2, 4, 3, 1), (2, 4, 5, 0), (2, 5, 1, 1), (2, 5, 3, 0), (3, 3, 0, 3), (3, 3, 2, 2), (3, 3, 4, 1), (3, 4, 0, 2), (3, 4, 2, 1), (3, 4, 4, 0), (4, 2, 0, 4), (4, 2, 1, 3), (4, 2, 3, 2), (4, 3, 1, 2), (4, 3, 3, 1), (5, 1, 0, 4), (5, 1, 2, 3), (5, 2, 0, 3), (5, 2, 2, 2), (6, 0, 0, 5), (6, 0, 1, 4), (6, 1, 1, 3), (7, 0, 0, 4)]
  | 4 => [(0, 8, 0, 2), (0, 8, 1, 1), (0, 8, 3, 0), (0, 9, 0, 1), (0, 9, 2, 0), (0, 10, 1, 0), (0, 11, 0, 0), (1, 7, 0, 2), (1, 7, 2, 1), (1, 7, 4, 0), (1, 8, 0, 1), (1, 8, 2, 0), (1, 9, 1, 0), (1, 10, 0, 0), (2, 6, 0, 3), (2, 6, 1, 2), (2, 6, 3, 1), (2, 6, 5, 0), (2, 7, 1, 1), (2, 7, 3, 0), (3, 5, 0, 3), (3, 5, 2, 2), (3, 5, 4, 1), (3, 5, 6, 0), (3, 6, 0, 2), (3, 6, 2, 1), (3, 6, 4, 0), (4, 4, 0, 4), (4, 4, 1, 3), (4, 4, 3, 2), (4, 4, 5, 1), (4, 5, 1, 2), (4, 5, 3, 1), (4, 5, 5, 0), (5, 3, 0, 4), (5, 3, 2, 3), (5, 3, 4, 2), (5, 4, 0, 3), (5, 4, 2, 2), (5, 4, 4, 1), (6, 2, 0, 5), (6, 2, 1, 4), (6, 2, 3, 3), (6, 3, 1, 3), (6, 3, 3, 2), (7, 1, 0, 5), (7, 1, 2, 4), (7, 2, 0, 4), (7, 2, 2, 3), (8, 0, 0, 6), (8, 0, 1, 5), (8, 1, 1, 4), (9, 0, 0, 5)]
  | _ => []

/-- A term is dropped if its record dominates a generator. -/
def dropS (j : ℕ) (m : Mon) : Bool := (gensS j).any (geR (recOf m))

/-- The terms that are kept. -/
def keepS (j : ℕ) (p : QPoly) : QPoly := p.filter fun t => !dropS j t.1

/-- Cancel `h · (1/h) = 1` in a monomial. -/
def cancelMonS (m : Mon) : Mon :=
  let k := min (m.getD 33 0) (m.getD 34 0)
  (m.set 33 (m.getD 33 0 - k)).set 34 (m.getD 34 0 - k)

/-- Cancel `h · (1/h) = 1`, and sort. -/
def cancelS (p : QPoly) : QPoly := normalize (p.map fun t => (cancelMonS t.1, t.2))

/-- The truncated product. -/
def tmul (j : ℕ) (p q : QPoly) : QPoly :=
  cancelS (TData.bsum 30 (p.map fun t => keepS j (mulTerm t.1 t.2 q)))

/-- The truncated product, with a flag: both factors and the product are `7`-integral. -/
def tmulF (j : ℕ) (p q : QPoly × Bool) : QPoly × Bool :=
  let r := tmul j p.1 q.1
  (r, p.2 && q.2 && intOK r)

/-- Truncated powers. -/
def tpow (j : ℕ) (b : QPoly) : ℕ → QPoly × Bool
  | 0 => (cS 1, true)
  | k + 1 => tmulF j (tpow j b k) (b, intOK b)

/-- The table of truncated powers `b⁰, …, bᴺ`. -/
def tabOf (j : ℕ) (b : QPoly) (N : ℕ) : List (QPoly × Bool) := (List.range (N + 1)).map (tpow j b)

/-- Look up the power `k`. -/
def look (L : List (QPoly × Bool)) (k : ℕ) : QPoly × Bool := L.getD k ([], false)

/-- The truncated value of one term of the universal `Ψⱼ`. `T` holds the tables of the
universal variables, `Tb` the powers of `b`, `TU` the powers of `Z + hV`. -/
def termT (j : ℕ) (T : List (List (QPoly × Bool))) (Tb TU : List (QPoly × Bool))
    (t : Mon × ℚ) : QPoly × Bool :=
  let m := t.1
  let e1 := m.getD 6 0
  let e2 := m.getD 7 0
  let s0 := smul t.2
    (mul (pow nvS sh (3 * j)) (mul (pow nvS sV e2) (pow nvS sp (j + 1 - e1 - e2))))
  let s : QPoly × Bool := (s0, intOK s0)
  let s1 := tmulF j s (look Tb (j + 1 - e1))
  let s2 := tmulF j s1 (look TU e1)
  varsS.foldl (fun acc i => if m.getD i 0 = 0 then acc else
    tmulF j acc (look (T.getD i []) (m.getD i 0))) s2

/-- The tables for `Ψⱼ`. -/
def tablesS (j : ℕ) (p : QPoly) : List (List (QPoly × Bool)) :=
  (List.range 30).map fun i => tabOf j (baseS i) (maxExp i p)

/-- **Stage one**: the truncated `Pⱼ` with `X, Y` kept as the variables `ξ, η`, and the flag of
all the products. -/
def TS1 (j : ℕ) : QPoly × Bool :=
  let p := get Wt22.psi4s j
  let T := tablesS j p
  let Tb := tabOf j sb (j + 1)
  let TU := tabOf j sU (j + 1)
  let rs := p.map (termT j T Tb TU)
  let S := TData.bsum 30 (rs.map Prod.fst)
  (S, rs.all Prod.snd && intOK S)

/-- Horner's rule `g₀ + s (g₁ + s (g₂ + ⋯))` with truncated products, and a flag. -/
def hornT (j : ℕ) (s : QPoly) : List QPoly → QPoly × Bool
  | [] => ([], true)
  | g :: gs =>
    let r := tmulF j (hornT j s gs) (s, intOK s)
    let q := add g r.1
    (q, r.2 && intOK g && intOK q)

/-- Substitute `s` for the variable `i` by truncated Horner. -/
def hornS (j i : ℕ) (s : QPoly) (A : QPoly × Bool) : QPoly × Bool :=
  let r := hornT j s ((List.range (maxExp i A.1 + 1)).map fun k => groupAt i k A.1)
  (r.1, A.2 && r.2)

/-- **The truncated `Pⱼ`**: stage one, then `η ↦ Y = (b² + D)/h - d` and `ξ ↦ X = h - a`. -/
def TS (j : ℕ) : QPoly × Bool := hornS j 39 sX (hornS j 40 sY (TS1 j))

/-! ## The boundary form -/

/-- The boundary records of `Pⱼ`: `(c, (n, l, i, t), (α, β, γ))` stands for
`c Fⁿ h^α (1 + h)^β V^γ Dˡ Zⁱ πᵗ` (`tools/soft24/fstruct.py`). -/
def bdData : ℕ → List (ℚ × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))
  | 2 => [
      (1 / 4, (0, 4, 0, 1), (6, 2, 2)),
      ((-1 / 2), (0, 4, 2, 0), (5, 1, 1)),
      ((-1 / 2), (0, 5, 1, 0), (6, 1, 2)),
      ((-1 / 6), (0, 6, 0, 0), (7, 1, 3)),
      ((-1), (1, 3, 1, 1), (4, 1, 1)),
      (1 / 6, (1, 3, 3, 0), (3, 0, 0)),
      ((-5 / 8), (2, 2, 0, 2), (3, 1, 1)),
      (1 / 2, (2, 2, 2, 1), (2, 0, 0)),
      (5 / 8, (3, 1, 1, 2), (1, 0, 0)),
      (5 / 16, (4, 0, 0, 3), (0, 0, 0))]
  | 3 => [
      ((-1 / 6), (0, 6, 0, 1), (9, 3, 3)),
      (1 / 2, (0, 6, 2, 0), (8, 2, 2)),
      (1 / 2, (0, 7, 1, 0), (9, 2, 3)),
      (1 / 8, (0, 8, 0, 0), (10, 2, 4)),
      (3 / 2, (1, 5, 1, 1), (7, 2, 2)),
      ((-1 / 2), (1, 5, 3, 0), (6, 1, 1)),
      (5 / 4, (2, 4, 0, 2), (6, 2, 2)),
      ((-2), (2, 4, 2, 1), (5, 1, 1)),
      (1 / 8, (2, 4, 4, 0), (4, 0, 0)),
      ((-25 / 8), (3, 3, 1, 2), (4, 1, 1)),
      (2 / 3, (3, 3, 3, 1), (3, 0, 0)),
      ((-15 / 8), (4, 2, 0, 3), (3, 1, 1)),
      (25 / 16, (4, 2, 2, 2), (2, 0, 0)),
      (15 / 8, (5, 1, 1, 3), (1, 0, 0)),
      (1105 / 1152, (6, 0, 0, 4), (0, 0, 0))]
  | 4 => [
      (1 / 8, (0, 8, 0, 1), (12, 4, 4)),
      ((-1 / 2), (0, 8, 2, 0), (11, 3, 3)),
      ((-1 / 2), (0, 9, 1, 0), (12, 3, 4)),
      ((-1 / 8), (0, 10, 0, 0), (13, 3, 5)),
      ((-2), (1, 7, 1, 1), (10, 3, 3)),
      (1, (1, 7, 3, 0), (9, 2, 2)),
      ((-25 / 12), (2, 6, 0, 2), (9, 3, 3)),
      (5, (2, 6, 2, 1), (8, 2, 2)),
      ((-5 / 8), (2, 6, 4, 0), (7, 1, 1)),
      (75 / 8, (3, 5, 1, 2), (7, 2, 2)),
      ((-4), (3, 5, 3, 1), (6, 1, 1)),
      (1 / 8, (3, 5, 5, 0), (5, 0, 0)),
      (105 / 16, (4, 4, 0, 3), (6, 2, 2)),
      ((-175 / 16), (4, 4, 2, 2), (5, 1, 1)),
      (1, (4, 4, 4, 1), (4, 0, 0)),
      ((-15), (5, 3, 1, 3), (4, 1, 1)),
      (175 / 48, (5, 3, 3, 2), (3, 0, 0)),
      ((-1105 / 128), (6, 2, 0, 4), (3, 1, 1)),
      (15 / 2, (6, 2, 2, 3), (2, 0, 0)),
      (1105 / 128, (7, 1, 1, 4), (1, 0, 0)),
      (565 / 128, (8, 0, 0, 5), (0, 0, 0))]
  | _ => []

/-- One boundary term as a polynomial. -/
def bdTerm (r : ℚ × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : QPoly :=
  smul r.1 (mul (pow nvS sF r.2.1.1) (mul (pow nvS sh r.2.2.1)
    (mul (pow nvS (add (cS 1) sh) r.2.2.2.1) (mul (pow nvS sV r.2.2.2.2)
      (mul (pow nvS sD r.2.1.2.1) (mul (pow nvS sZ r.2.1.2.2.1) (pow nvS sp r.2.1.2.2.2)))))))

/-- The boundary form of `Pⱼ`. -/
def bdForm (j : ℕ) : QPoly := TData.bsum 30 ((bdData j).map bdTerm)

/-! ## The checks -/

/-- The universal `Ψⱼ`: `7`-integral, only the universal variables `2, …, 29`, and shift degree at
most `j + 1`. -/
def psiChk (j : ℕ) (p : QPoly) : Bool :=
  intOK p && p.all fun t => decide (t.1.length ≤ 30) && t.1.getD 0 0 == 0 && t.1.getD 1 0 == 0 &&
    decide (t.1.getD 6 0 + t.1.getD 7 0 ≤ j + 1)

/-- **The check for `Pⱼ`**: the universal polynomial has the right shape, every truncated product
is `7`-integral, and the truncated `Pⱼ` is the boundary form. -/
def softChk (j : ℕ) : Bool :=
  let r := TS j
  psiChk j (get Wt22.psi4s j) && r.2 && (normalize (sub r.1 (bdForm j))).isEmpty

end Soft24

end NahmDR
