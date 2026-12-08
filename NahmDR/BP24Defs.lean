import NahmDR.Soft24Defs
import NahmDR.BPPsi

/-!
# The boundary pairs of Section 24: the computations

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections
24.17–24.18. For the two boundary pairs `z = 0, −1` the normalized equations

  `Eⱼ = τ^{j+1} X^{3j} Ψⱼ / t^{2j}`   (`j = 2, 3, 4`),
  `E₀ = τ² X³ Ψ₁ / t² − R X³ (D/t)³`

at `a = t(ℓ² + εa)`, `b = 1 + t(ℓ + εb)`, `d = t`, `Y = (1 + tQ)/X`, `τB = τ + u` (`z = 0`, `ℓ = u`)
or `τB = u − 1` (`z = −1`, `ℓ = u − 1`), `τC = 1`, are split in three parts.

* **The four small variables** (`KA`). With `A₁ = a`, `A₂ = b − 1`, `A₃ = d`, `A₄ = XY − 1`
  as variables (weight one), `τ^{j+1} X^{3j} Ψⱼ` truncated at weight `2j` is a form of weight
  exactly `2j` (the lower parts vanish: `Ψⱼ ∈ (a, b − 1, d, XY − 1)^{2j}`). Two stages: the
  determinant `𝔇` and `Y` are first kept as the variables `D` (weight one) and `η` (weight zero).
  Variables `A₁, A₂, A₃, A₄, D, η, X, τB, τ, 1/X = x₀, …, x₉`.
* **The base** (`baseE`). At `εa = εb = Q = εR = 0` the normalized equations are computed
  exactly, multiplied by `X^N` so that no `1/X` occurs: `X s₁₁ = tX + 1`,
  `X^{k+1} qₖ = Pₖ*(X)` (the reversed polynomial), and `X𝔇 = t(X − ℓ)²` substituted last.
  Variables `t, u, τ, X, X𝔇 = x₀, …, x₄`.

Products are merged without re-sorting; only the last stage of `KA`, where `1/X` enters,
cancels `X · (1/X)`. `tools/bp24/` has the python-flint prototypes (`acomp2.py`, `base2.py`,
`bp.py`, `census.py`).
-/

namespace NahmDR

namespace BP

open Calc QPoly Univ Univ5 Deriv7 Soft24

/-- The universal variables that are substituted, in order. -/
def varsB : List ℕ := [2, 3, 4, 5] ++ List.range' 8 22

/-! ## The four small variables -/

abbrev nvA : ℕ := 10

def xA (i : ℕ) : QPoly := var nvA i

def cA (c : ℚ) : QPoly := const nvA c

/-- The weight: the degree in `A₁, A₂, A₃, A₄, D`. -/
def wdegA (m : Mon) : ℕ := m.getD 0 0 + m.getD 1 0 + m.getD 2 0 + m.getD 3 0 + m.getD 4 0

/-- The terms of weight at most `M`. -/
def keepA (M : ℕ) (p : QPoly) : QPoly := p.filter fun t => decide (wdegA t.1 ≤ M)

/-- The product truncated at weight `M` (sorted factors give a sorted product). -/
def tmulA (M : ℕ) (p q : QPoly) : QPoly :=
  TData.bsum 30 (p.map fun t => keepA M (mulTerm t.1 t.2 q))

/-- With a flag: both factors and the product are `7`-integral. -/
def tmulAF (M : ℕ) (p q : QPoly × Bool) : QPoly × Bool :=
  let r := tmulA M p.1 q.1
  (r, p.2 && q.2 && intOK r)

def tpowA (M : ℕ) (b : QPoly) : ℕ → QPoly × Bool
  | 0 => (cA 1, true)
  | k + 1 => tmulAF M (tpowA M b k) (b, intOK b)

def tabA (M : ℕ) (b : QPoly) (N : ℕ) : List (QPoly × Bool) :=
  (List.range (N + 1)).map (tpowA M b)

/-- Cancel `X · (1/X)`. -/
def cancelMonA (m : Mon) : Mon :=
  let k := min (m.getD 6 0) (m.getD 9 0)
  (m.set 6 (m.getD 6 0 - k)).set 9 (m.getD 9 0 - k)

def cancelA (p : QPoly) : QPoly := normalize (p.map fun t => (cancelMonA t.1, t.2))

/-- The truncated product, then `X · (1/X)` cancelled. -/
def tmulACF (M : ℕ) (p q : QPoly × Bool) : QPoly × Bool :=
  let r := cancelA (tmulA M p.1 q.1)
  (r, p.2 && q.2 && intOK r)

/-- Horner's rule with truncated products. -/
def hornA (M : ℕ) (s : QPoly) : List QPoly → QPoly × Bool
  | [] => ([], true)
  | g :: gs =>
    let r := tmulAF M (hornA M s gs) (s, intOK s)
    let q := add g r.1
    (q, r.2 && intOK g && intOK q)

/-- Horner's rule with truncated products and `X · (1/X)` cancelled. -/
def hornAC (M : ℕ) (s : QPoly) : List QPoly → QPoly × Bool
  | [] => ([], true)
  | g :: gs =>
    let r := tmulACF M (hornAC M s gs) (s, intOK s)
    let q := add g r.1
    (q, r.2 && intOK g && intOK q)

def groupsOf (i : ℕ) (p : QPoly) : List QPoly :=
  (List.range (maxExp i p + 1)).map fun k => groupAt i k p

/-- Substitute `s` for the variable `i`, truncated at weight `M`. -/
def substA (M i : ℕ) (s : QPoly) (A : QPoly × Bool) : QPoly × Bool :=
  let r := hornA M s (groupsOf i A.1)
  (r.1, A.2 && r.2)

def substAC (M i : ℕ) (s : QPoly) (A : QPoly × Bool) : QPoly × Bool :=
  let r := hornAC M s (groupsOf i A.1)
  (r.1, A.2 && r.2)

/-- The substitution of stage one: `𝔇 ↦ D`, `s₁₁ ↦ A₃ + η`, `s₁₂ ↦ −(1 + A₂)`, `s₂₂ ↦ A₁ + X`,
`pₖ ↦ Pₖ(X)`, `qₖ ↦ Pₖ(η)`. -/
def baseA (i : ℕ) : QPoly :=
  if i = 2 then xA 4 else if i = 3 then add (xA 2) (xA 5) else
    if i = 4 then neg (add (cA 1) (xA 1)) else if i = 5 then add (xA 0) (xA 6) else
    if 8 ≤ i ∧ i ≤ 18 then evalPQ nvA (i - 8) (xA 6) else
      if 19 ≤ i ∧ i ≤ 29 then evalPQ nvA (i - 19) (xA 5) else []

/-- One term `c 𝔇^{e₂} … Bⁱ Cᵏ …` of `Ψⱼ`, times `τ^{j+1} X^{3j}`, truncated at weight `2j`. -/
def termA (j : ℕ) (T : List (List (QPoly × Bool))) (TB : List (QPoly × Bool))
    (t : Mon × ℚ) : QPoly × Bool :=
  let m := t.1
  let e1 := m.getD 6 0
  let e2 := m.getD 7 0
  let s0 := smul t.2 (mul (pow nvA (xA 6) (3 * j)) (pow nvA (xA 8) (j + 1 - e1 - e2)))
  let s1 := tmulAF (2 * j) (s0, intOK s0) (look TB e1)
  varsB.foldl (fun acc i => if m.getD i 0 = 0 then acc else
    tmulAF (2 * j) acc (look (T.getD i []) (m.getD i 0))) s1

def tablesA (j : ℕ) (p : QPoly) : List (List (QPoly × Bool)) :=
  (List.range 30).map fun i => tabA (2 * j) (baseA i) (maxExp i p)

/-- Stage one: `D` and `η` are variables. -/
def KA1 (j : ℕ) : QPoly × Bool :=
  let p := psiLit j
  let T := tablesA j p
  let TB := tabA (2 * j) (xA 7) (j + 1)
  let rs := p.map (termA j T TB)
  let S := TData.bsum 30 (rs.map Prod.fst)
  (S, rs.all Prod.snd && intOK S)

/-- `𝔇 = (A₁ + X)(A₃ + η) − (1 + A₂)²`. -/
def sDA : QPoly :=
  sub (mul (add (xA 0) (xA 6)) (add (xA 2) (xA 5))) (mul (add (cA 1) (xA 1)) (add (cA 1) (xA 1)))

/-- `Y = (1 + A₄)/X`. -/
def sYA : QPoly := mul (xA 9) (add (cA 1) (xA 3))

/-- **The weight-`2j` form** of `τ^{j+1} X^{3j} Ψⱼ` in the four small variables. -/
def KA (j : ℕ) : QPoly × Bool := substAC (2 * j) 5 sYA (substA (2 * j) 4 sDA (KA1 j))

/-- Every term has weight exactly `2j`, and `D, η` are gone. -/
def ordOK (j : ℕ) (p : QPoly) : Bool :=
  p.all fun t => wdegA t.1 == 2 * j && t.1.getD 4 0 == 0 && t.1.getD 5 0 == 0

/-! ## The base, exactly -/

abbrev nvZ : ℕ := 5

def xZ (i : ℕ) : QPoly := var nvZ i

def cZ (c : ℚ) : QPoly := const nvZ c

/-- `ℓ = u` (`z = 0`) or `ℓ = u − 1` (`z = −1`, written `z = 1`). -/
def ellZ (z : ℕ) : QPoly := if z = 0 then xZ 1 else sub (xZ 1) (cZ 1)

/-- `τB = τ + u` or `u − 1`. -/
def bpZ (z : ℕ) : QPoly := if z = 0 then add (xZ 2) (xZ 1) else sub (xZ 1) (cZ 1)

/-- The exact product (sorted factors give a sorted product). -/
def tmulZ (p q : QPoly) : QPoly := TData.bsum 30 (p.map fun t => mulTerm t.1 t.2 q)

def tpowZ (b : QPoly) : ℕ → QPoly
  | 0 => cZ 1
  | k + 1 => tmulZ (tpowZ b k) b

/-- `Pₖ*(X) = X^{k+1} Pₖ(1/X)`. -/
def revPQ (nv k : ℕ) (x : QPoly) : QPoly := hornerQ nv x (pnc k).reverse

/-- The base family, each factor times `X^w` with `w` its weight (`wZ`): `X𝔇`, `X s₁₁ = tX + 1`,
`s₁₂ = −(1 + tℓ)`, `s₂₂ = tℓ² + X`, `Pₖ(X)`, `Pₖ*(X)`. -/
def baseZ (z i : ℕ) : QPoly :=
  let l := ellZ z
  if i = 2 then xZ 4 else if i = 3 then add (mul (xZ 0) (xZ 3)) (cZ 1) else
    if i = 4 then neg (add (cZ 1) (mul (xZ 0) l)) else
    if i = 5 then add (mul (xZ 0) (mul l l)) (xZ 3) else
    if 8 ≤ i ∧ i ≤ 18 then evalPQ nvZ (i - 8) (xZ 3) else
      if 19 ≤ i ∧ i ≤ 29 then revPQ nvZ (i - 19) (xZ 3) else []

/-- The power of `X` that clears the denominators of one universal monomial. -/
def wZ (m : Mon) : ℕ :=
  m.getD 2 0 + m.getD 3 0 + ((List.range 11).map fun k => (k + 1) * m.getD (19 + k) 0).sum

/-- The largest `wZ` over the terms of `p`. -/
def wMax (p : QPoly) : ℕ := p.foldr (fun t a => max (wZ t.1) a) 0

def termZ (j N : ℕ) (T : List (List QPoly)) (TB : List QPoly) (t : Mon × ℚ) : QPoly :=
  let m := t.1
  let e1 := m.getD 6 0
  let e2 := m.getD 7 0
  let s0 := smul t.2 (mul (pow nvZ (xZ 3) (3 * j + N - wZ m)) (pow nvZ (xZ 2) (j + 1 - e1 - e2)))
  let s1 := tmulZ s0 (TB.getD e1 [])
  varsB.foldl (fun acc i => if m.getD i 0 = 0 then acc else
    tmulZ acc ((T.getD i []).getD (m.getD i 0) [])) s1

/-- Exact Horner substitution. -/
def substZ (i : ℕ) (s p : QPoly) : QPoly :=
  TData.hornerL s (groupsOf i p)

/-- `X𝔇 = t(X − ℓ)²` on the base family. -/
def sDZ (z : ℕ) : QPoly := mul (xZ 0) (mul (sub (xZ 3) (ellZ z)) (sub (xZ 3) (ellZ z)))

/-- `X^N τ^{j+1} X^{3j} Ψⱼ` on the base family (`N = wMax`), exactly, before division by
`t^{2j}`. -/
def baseP (z j : ℕ) : QPoly :=
  let p := psiLit j
  let N := wMax p
  let T := (List.range 30).map fun i => (List.range (maxExp i p + 1)).map (tpowZ (baseZ z i))
  let TB := (List.range (j + 2)).map (tpowZ (bpZ z))
  let S := TData.bsum 30 (p.map (termZ j N T TB))
  substZ 4 (sDZ z) S

/-- `R* = 1/2 + tτ²/24`. -/
def sRs : QPoly := add (cZ (1 / 2)) (smul (1 / 24) (mul (xZ 0) (mul (xZ 2) (xZ 2))))

/-- The base of `E₀` before division by `t²`, times `X^N`: `X^N (τ² X³ Ψ₁ − t² R* (X − ℓ)⁶)`
(on the base family `X³ δ³ = (X − ℓ)⁶`). -/
def baseE0 (z : ℕ) : QPoly :=
  sub (baseP z 1) (mul (pow nvZ (xZ 3) (wMax (psiLit 1)))
    (mul (mul (xZ 0) (xZ 0)) (mul sRs (pow nvZ (sub (xZ 3) (ellZ z)) 6))))

/-- The base of the `i`-th equation (`E₀, E₁, E₂, E₃`), before division by `t^{2j}`, times
`X^N`. -/
def baseE (z i : ℕ) : QPoly := if i = 0 then baseE0 z else baseP z (i + 1)

/-- Every term contains `t^{2j}`, `u` and `τ`. -/
def baseOK (j : ℕ) (p : QPoly) : Bool :=
  p.all fun t => decide (2 * j ≤ t.1.getD 0 0) && decide (1 ≤ t.1.getD 1 0) &&
    decide (1 ≤ t.1.getD 2 0)

/-- The coefficient of `t^{2j} u τ`, a polynomial in `X` (times `X^{-N}`). -/
def kbar (j : ℕ) (p : QPoly) : QPoly :=
  (p.filter fun t => t.1.getD 0 0 == 2 * j && t.1.getD 1 0 == 1 && t.1.getD 2 0 == 1).map
    fun t => (((t.1.set 0 0).set 1 0).set 2 0, t.2)

/-! ## The first-order part -/

abbrev nvL : ℕ := 14

/-- Variables `X, 1/X, u, τ, t, Q, εa, εb, εR, A₁, A₂, A₃, A₄, τB = x₀, …, x₁₃`. -/
def xL (i : ℕ) : QPoly := var nvL i

def cL (c : ℚ) : QPoly := const nvL c

/-- The first-order degree: in `Q, εa, εb, εR`. -/
def edeg (m : Mon) : ℕ := m.getD 5 0 + m.getD 6 0 + m.getD 7 0 + m.getD 8 0

/-- Dropped: a term with `u`, `τ` or `t`, or of first-order degree at least two. -/
def dropL (m : Mon) : Bool :=
  decide (1 ≤ m.getD 2 0) || decide (1 ≤ m.getD 3 0) || decide (1 ≤ m.getD 4 0) ||
    decide (2 ≤ edeg m)

def keepL (p : QPoly) : QPoly := p.filter fun t => !dropL t.1

def tmulL (p q : QPoly) : QPoly := TData.bsum 30 (p.map fun t => keepL (mulTerm t.1 t.2 q))

def tmulLF (p q : QPoly × Bool) : QPoly × Bool :=
  let r := tmulL p.1 q.1
  (r, p.2 && q.2 && intOK r)

def hornL (s : QPoly) : List QPoly → QPoly × Bool
  | [] => ([], true)
  | g :: gs =>
    let r := tmulLF (hornL s gs) (s, intOK s)
    let q := add g r.1
    (q, r.2 && intOK g && intOK q)

def substL (i : ℕ) (s : QPoly) (A : QPoly × Bool) : QPoly × Bool :=
  let r := hornL s (groupsOf i A.1)
  (r.1, A.2 && r.2)

/-- Cancel `X · (1/X)`. -/
def cancelMonL (m : Mon) : Mon :=
  let k := min (m.getD 0 0) (m.getD 1 0)
  (m.set 0 (m.getD 0 0 - k)).set 1 (m.getD 1 0 - k)

def cancelL (p : QPoly) : QPoly := normalize (p.map fun t => (cancelMonL t.1, t.2))

/-- A monomial of `KA` (variables `A₁, A₂, A₃, A₄, D, η, X, τB, τ, 1/X`) in the variables of the
first-order part. -/
def transMon (m : Mon) : Mon :=
  [m.getD 6 0, m.getD 9 0, 0, m.getD 8 0, 0, 0, 0, 0, 0, m.getD 0 0, m.getD 1 0, m.getD 2 0,
    m.getD 3 0, m.getD 7 0]

def transKA (p : QPoly) : QPoly := normalize (p.map fun t => (transMon t.1, t.2))

/-- `ℓ = u` or `u − 1`. -/
def ellL (z : ℕ) : QPoly := if z = 0 then xL 2 else sub (xL 2) (cL 1)

/-- `τB = τ + u` or `u − 1`. -/
def bpL (z : ℕ) : QPoly := if z = 0 then add (xL 3) (xL 2) else sub (xL 2) (cL 1)

/-- `K = KA j` at `A = (ℓ² + εa, ℓ + εb, 1, Q)`, truncated. -/
def linK (z : ℕ) (K : QPoly × Bool) : QPoly × Bool :=
  let l := ellL z
  let A0 := transKA K.1
  let r1 := substL 9 (add (mul l l) (xL 6)) (A0, K.2 && intOK A0)
  let r2 := substL 10 (add l (xL 7)) r1
  let r3 := substL 11 (cL 1) r2
  let r4 := substL 12 (xL 5) r3
  substL 13 (bpL z) r4

/-- `δ = D/t = (ℓ² + εa)/X + X + Q − 2(ℓ + εb) + t((ℓ² + εa)(1 + Q/X) − (ℓ + εb)²)`. -/
def sDel (z : ℕ) : QPoly :=
  let l := ellL z
  let a1 := add (mul l l) (xL 6)
  let a2 := add l (xL 7)
  add (sub (add (add (mul (xL 1) a1) (xL 0)) (xL 5)) (smul 2 a2))
    (mul (xL 4) (sub (mul a1 (add (cL 1) (mul (xL 1) (xL 5)))) (mul a2 a2)))

/-- `R = 1/2 + tτ²/24 + εR`. -/
def sR : QPoly := add (add (cL (1 / 2)) (smul (1 / 24) (mul (xL 4) (mul (xL 3) (xL 3))))) (xL 8)

/-- `R X³ δ³`, truncated. -/
def e0x (z : ℕ) : QPoly × Bool :=
  let d := (sDel z, intOK (sDel z))
  let c := fun (p q : QPoly × Bool) =>
    let r := cancelL (tmulL p.1 q.1)
    (r, p.2 && q.2 && intOK r)
  let d3 := c (c d d) d
  let x3 := pow nvL (xL 0) 3
  c (c (sR, intOK sR) (x3, true)) d3

/-- The truncated first-order part of the `i`-th equation (`K = KA (i + 1)`), with its flag. -/
def linE (z i : ℕ) (K : QPoly × Bool) : QPoly × Bool :=
  if i = 0 then
    let a := linK z K
    let b := e0x z
    let r := sub a.1 b.1
    ((keepL r).filter fun t => edeg t.1 == 1, a.2 && b.2 && intOK r)
  else
    let a := linK z K
    ((keepL a.1).filter fun t => edeg t.1 == 1, a.2)

/-! ## Reduction modulo `7` -/

/-- `q` modulo `7`, for `q` with denominator prime to `7`. -/
def modQ7 (q : ℚ) : ℕ := (((q.num % 7 + 7) * Int.ofNat ((q.den ^ 5) % 7)) % 7).toNat

/-- The coefficients modulo `7` of a Laurent polynomial in `X`, at the exponents
`e = −50, …, 49` (index `e + 50`), as pairs `(index, coefficient)` with nonzero coefficient. The
exponent of a term is `f m`. -/
def coefAt (p : QPoly) (f : Mon → ℤ) (k : ℕ) : ℚ :=
  (p.filter fun t => decide (f t.1 + 50 = Int.ofNat k)).foldr
    (fun (t : Mon × ℚ) (a : ℚ) => t.2 + a) 0

def laur7 (p : QPoly) (f : Mon → ℤ) : List (ℕ × ℕ) :=
  ((List.range 100).map fun (k : ℕ) => ((k, modQ7 (coefAt p f k)) : ℕ × ℕ)).filter
    fun e => e.2 != 0

/-- The exponent of `X` in the first-order part. -/
def expL (m : Mon) : ℤ := Int.ofNat (m.getD 0 0) - Int.ofNat (m.getD 1 0)

/-- The coefficient of the first-order variable `k` (`5, 6, 7, 8` for `Q, εa, εb, εR`). -/
def colL (k : ℕ) (p : QPoly) : List (ℕ × ℕ) := laur7 (p.filter fun t => t.1.getD k 0 == 1) expL

/-- The coefficient `K̄` of the base, modulo `7` (the base carries the factor `X^{4j}`). -/
def colK (j : ℕ) (p : QPoly) : List (ℕ × ℕ) :=
  laur7 (kbar j p) fun m => Int.ofNat (m.getD 3 0) - Int.ofNat (4 * j)

end BP

end NahmDR
