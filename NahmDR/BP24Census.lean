import NahmDR.BP24Lit

/-!
# The boundary pairs: the transverse census modulo `7`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.18.
For `z = 0, −1` (written `0, 1`) the reduced first-order equations are

  `n̄ᵢ(x) w + L̄ᵢ(x)(η) = 0`,   `L̄ᵢ(η) = ηa L̄ᵢa + ηb L̄ᵢb + ηR L̄ᵢR + ηρ K̄ᵢ`   (`i = 0, …, 3`),

with the coefficients of `BP24Lit` (Laurent polynomials in `x`, here all multiplied by one power
of `x`, `shiftZ`).
A solution makes the six wedges `Wᵢⱼ = n̄ᵢ L̄ⱼ − n̄ⱼ L̄ᵢ` vanish at `x`. For each of the 400
directions `η ∈ ℙ³(𝔽₇)` the extended Euclidean algorithm (run here, its output checked) gives
`Σ cᵢⱼ Wᵢⱼ = x^α (x + 1)^β S_η` with `S_η` the transverse support: `1` (387 directions), linear
with a root other than `0, −1` (12 directions), or an irreducible quadratic (one direction:
`x² + 2x + 2` for `z = 0`, `x² + 1` for `z = −1`). The normal derivatives satisfy
`Σ dᵢ n̄ᵢ = x^α (x + 1)^β`. `tools/bp24/censusx.py` has the python version.

Polynomials over `𝔽₇` are lists of coefficients in `0, …, 6`, lowest degree first.
-/

namespace NahmDR

namespace BP

/-! ## Polynomials over `𝔽₇` -/

/-- Drop the zero coefficients at the top. -/
def fnorm (p : List ℕ) : List ℕ := (p.reverse.dropWhile (· == 0)).reverse

def faddAux : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => ((a + b) % 7) :: faddAux p q

def fadd (p q : List ℕ) : List ℕ := fnorm (faddAux p q)

def fscale (c : ℕ) (p : List ℕ) : List ℕ := fnorm (p.map fun a => (c * a) % 7)

def fneg (p : List ℕ) : List ℕ := p.map fun a => (7 - a % 7) % 7

def fsub (p q : List ℕ) : List ℕ := fadd p (fneg q)

def fmul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: p, q => fadd (fscale a q) (fnorm (0 :: fmul p q))

/-- The inverse modulo `7`. -/
def finv (a : ℕ) : ℕ := a ^ 5 % 7

/-- Division with remainder, with fuel. -/
def fdivAux : ℕ → List ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | 0, qu, p, _ => (qu, p)
  | n + 1, qu, p, q =>
    let p := fnorm p
    let q := fnorm q
    if q = [] ∨ p.length < q.length then (qu, p) else
      let c := (p.getLastD 0 * finv (q.getLastD 0)) % 7
      let m := List.replicate (p.length - q.length) 0 ++ [c]
      fdivAux n (fadd qu m) (fsub p (fmul m q)) q

def fdiv (p q : List ℕ) : List ℕ × List ℕ := fdivAux (p.length + 1) [] p q

/-- The extended Euclidean algorithm on pairs (polynomial, cofactors), with fuel. -/
def egcd : ℕ → List ℕ × List (List ℕ) → List ℕ × List (List ℕ) → List ℕ × List (List ℕ)
  | 0, a, _ => a
  | n + 1, a, b =>
    if fnorm b.1 = [] then a else
      let qr := fdiv a.1 b.1
      egcd n b (qr.2, List.zipWith fsub a.2 (b.2.map (fmul qr.1)))

/-- The unit vector `k` of length `n`. -/
def unitV (n k : ℕ) : List (List ℕ) := (List.range n).map fun i => if i = k then [1] else []

/-- A gcd of the list `W`, with cofactors. -/
def gcdAll (W : List (List ℕ)) : List ℕ × List (List ℕ) :=
  let n := W.length
  (List.range n).foldl (fun acc k =>
    egcd (2 * (acc.1.length + (W.getD k []).length) + 2) acc ((W.getD k []), unitV n k))
    ([], (unitV n 0).map fun _ => [])

/-- `Σ cₖ Wₖ`. -/
def combo (c W : List (List ℕ)) : List ℕ := (List.zipWith fmul c W).foldr fadd []

/-- `p(x)` modulo `7`. -/
def feval (p : List ℕ) (x : ℕ) : ℕ := p.foldr (fun a acc => (a + x * acc) % 7) 0

/-- Divide out `x` as often as possible: `(exponent, rest)`. -/
def stripX (p : List ℕ) : ℕ × List ℕ :=
  let p := fnorm p
  let k := (p.takeWhile (· == 0)).length
  (k, p.drop k)

/-- Divide out `x + 1` as often as possible, with fuel. -/
def stripX1 : ℕ → List ℕ → ℕ × List ℕ
  | 0, p => (0, p)
  | n + 1, p =>
    if p ≠ [] ∧ feval p 6 = 0 then
      let r := stripX1 n (fdiv p [1, 1]).1
      (r.1 + 1, r.2)
    else (0, p)

/-- `(x + 1)^b`. -/
def fpowX1 : ℕ → List ℕ
  | 0 => [1]
  | b + 1 => fmul [1, 1] (fpowX1 b)

/-- The support is allowed: a nonzero constant, linear, or quadratic without a root in `𝔽₇`. -/
def suppOK (S : List ℕ) : Bool :=
  S.length == 1 || S.length == 2 ||
    (S.length == 3 && (List.range 7).all fun x => feval S x != 0)

/-! ## The census -/

/-- The smallest index `e + 50` that occurs for `z`: all coefficients are divided by the same
power of `x`. -/
def shiftZ (z : ℕ) : ℕ :=
  (((List.range 4).map fun i => litN z i ++ litLa z i ++ litLb z i ++ litLR z i ++ litK z i).flatten.map
    (·.1)).foldr min 100

def toF (s : ℕ) (L : List (ℕ × ℕ)) : List ℕ :=
  fnorm ((List.range (100 - s)).map fun k => (L.find? (·.1 == k + s)).elim 0 (·.2))

def colN (z i : ℕ) : List ℕ := toF (shiftZ z) (litN z i)

/-- `L̄ᵢ(η)`. -/
def rowL (z i : ℕ) (η : List ℕ) : List ℕ :=
  let s := shiftZ z
  fadd (fadd (fscale (η.getD 0 0) (toF s (litLa z i))) (fscale (η.getD 1 0) (toF s (litLb z i))))
    (fadd (fscale (η.getD 2 0) (toF s (litLR z i))) (fscale (η.getD 3 0) (toF s (litK z i))))

def pairsB : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The six wedges `Wᵢⱼ`. -/
def wedges (z : ℕ) (η : List ℕ) : List (List ℕ) :=
  pairsB.map fun ij => fsub (fmul (colN z ij.1) (rowL z ij.2 η)) (fmul (colN z ij.2) (rowL z ij.1 η))

/-- The 400 directions of `ℙ³(𝔽₇)`, normalized: the first nonzero coordinate is `1`. -/
def dirsB : List (List ℕ) :=
  ((List.range 2401).map fun n => [n / 343, n / 49 % 7, n / 7 % 7, n % 7]).filter fun v =>
    match v.find? (· != 0) with
    | some c => c == 1
    | none => false

/-- The support of a direction: `(α, β, S)` with `gcd = x^α (x + 1)^β S`, and the check that the
cofactors are right, that the factorization is right, and that `S` is allowed. -/
def suppOf (z : ℕ) (η : List ℕ) : (ℕ × ℕ × List ℕ) × Bool :=
  let W := wedges z η
  let g := gcdAll W
  let a := stripX g.1
  let b := stripX1 (a.2.length + 1) a.2
  let S := b.2
  let ok := fnorm (combo g.2 W) == fnorm g.1 && g.1 != [] &&
    fnorm (fmul (List.replicate a.1 0 ++ [1]) (fmul (fpowX1 b.1) S)) == fnorm g.1 && suppOK S
  ((a.1, b.1, S), ok)

/-- The normal derivatives: `gcd(n̄₀, …, n̄₃) = x^α (x + 1)^β`, with cofactors. -/
def normalOK (z : ℕ) : Bool :=
  let W := (List.range 4).map (colN z)
  let g := gcdAll W
  let a := stripX g.1
  let b := stripX1 (a.2.length + 1) a.2
  fnorm (combo g.2 W) == fnorm g.1 && g.1 != [] && b.2.length == 1 &&
    fnorm (fmul (List.replicate a.1 0 ++ [1]) (fmul (fpowX1 b.1) b.2)) == fnorm g.1

/-- The numbers of directions with support of degree `0, 1, 2`. -/
def censusCounts (z : ℕ) : List ℕ :=
  let S := dirsB.map fun η => (suppOf z η).1.2.2.length
  [S.countP (· == 1), S.countP (· == 2), S.countP (· == 3)]

/-- **The census.** -/
def censusChk : Bool :=
  dirsB.length == 400 && [0, 1].all fun z =>
    normalOK z && (dirsB.all fun η => (suppOf z η).2) && censusCounts z == [387, 12, 1]

theorem censusChk_ok : censusChk = true := by
  native_decide

end BP

end NahmDR
