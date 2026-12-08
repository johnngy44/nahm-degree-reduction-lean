import NahmDR.FP24Chk

/-!
# The five flat pairs: the transverse census modulo `7`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 24.13,
24.14 and 24.20. For `z̄ = c = 1, …, 5` the reduced first-order equations are

  `n̄ᵢ(x) w + L̄ᵢ(x)(η) = 0`,   `L̄ᵢ(η) = ηa L̄ᵢa + ηb L̄ᵢb + ηR L̄ᵢR + ητ K̄ᵢ`   (`i = 0, …, 3`),

with the coefficients of `FP24Lit` (here `w` is the reduction of `Q/7^ν`, `Q = (XY − 1)/t`).

* **The census** (`censusChkF_ok`). A solution makes the six wedges
  `Wᵢⱼ = n̄ᵢ L̄ⱼ − n̄ⱼ L̄ᵢ` vanish at `x`. For each of the 400 directions `η ∈ ℙ³(𝔽₇)` the extended
  Euclidean algorithm of `BP24Census.lean` (run here, its output checked) gives
  `Σ cᵢⱼ Wᵢⱼ = x^α (x + 1)^β (x − c)^γ S_η`, where the transverse support `S_η` is `1`, linear,
  or a quadratic with nonzero discriminant. The counts are `397, 2, 1` for `c = 1, 3, 5` and
  `396, 4, 0` for `c = 2, 4` (the table of Section 24.13). The normal derivatives satisfy
  `Σ dᵢ n̄ᵢ = x^α (x + 1)^β (x − c)^γ`: they vanish together only at `0`, `−1` and the deep
  endpoint `x = c`.
* **The kernels** (`kerChkF_ok`, Section 24.20). With `w = 0` the equations are the linear
  system `L̄ᵢ(h)(η) = 0`. For `h ≠ 0, −1, c` it has a nonzero solution only for
  `(c, h) = (2, 4)`, `η = (1 : 4 : 5 : 3)`, and `(c, h) = (4, 2)`, `η = (1 : 0 : 2 : 4)`.

`tools/fp24/fpc.py` has the python version.
-/

namespace NahmDR

namespace FP

open BP

/-- `x − c` modulo `7`. -/
def linXc (c : ℕ) : List ℕ := [(7 - c % 7) % 7, 1]

/-- Divide out `x − c` as often as possible, with fuel. -/
def stripXc (c : ℕ) : ℕ → List ℕ → ℕ × List ℕ
  | 0, p => (0, p)
  | n + 1, p =>
    if p ≠ [] ∧ feval p c = 0 then
      let r := stripXc c n (fdiv p (linXc c)).1
      (r.1 + 1, r.2)
    else (0, p)

/-- `(x − c)^b`. -/
def fpowXc (c : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | b + 1 => fmul (linXc c) (fpowXc c b)

/-- The support is allowed: a nonzero constant, linear, or quadratic with nonzero
discriminant. -/
def suppOKF (S : List ℕ) : Bool :=
  S.length == 1 || S.length == 2 ||
    (S.length == 3 && (S.getD 1 0 * S.getD 1 0 + 3 * (S.getD 0 0 * S.getD 2 0)) % 7 != 0)

def colNF (c i : ℕ) : List ℕ := toF (shiftF c) (fN c i)

/-- `L̄ᵢ(η)`. -/
def rowLF (c i : ℕ) (η : List ℕ) : List ℕ :=
  let s := shiftF c
  fadd (fadd (fscale (η.getD 0 0) (toF s (fLa c i))) (fscale (η.getD 1 0) (toF s (fLb c i))))
    (fadd (fscale (η.getD 2 0) (toF s (fLR c i))) (fscale (η.getD 3 0) (toF s (fK c i))))

/-- The six wedges `Wᵢⱼ`. -/
def wedgesF (c : ℕ) (η : List ℕ) : List (List ℕ) :=
  pairsB.map fun ij =>
    fsub (fmul (colNF c ij.1) (rowLF c ij.2 η)) (fmul (colNF c ij.2) (rowLF c ij.1 η))

/-- The support of a direction: `(α, β, γ, S)` with `gcd = x^α (x + 1)^β (x − c)^γ S`, and the
check that the cofactors are right, that the factorization is right, and that `S` is allowed. -/
def suppOfF (c : ℕ) (η : List ℕ) : (ℕ × ℕ × ℕ × List ℕ) × Bool :=
  let W := wedgesF c η
  let g := gcdAll W
  let a := stripX g.1
  let b := stripX1 (a.2.length + 1) a.2
  let e := stripXc c (b.2.length + 1) b.2
  let S := e.2
  let ok := fnorm (combo g.2 W) == fnorm g.1 && g.1 != [] &&
    fnorm (fmul (List.replicate a.1 0 ++ [1]) (fmul (fpowX1 b.1) (fmul (fpowXc c e.1) S))) ==
      fnorm g.1 && suppOKF S
  ((a.1, b.1, e.1, S), ok)

/-- The normal derivatives: `gcd(n̄₀, …, n̄₃) = x^α (x + 1)^β (x − c)^γ`, with cofactors. -/
def normalOKF (c : ℕ) : Bool :=
  let W := (List.range 4).map (colNF c)
  let g := gcdAll W
  let a := stripX g.1
  let b := stripX1 (a.2.length + 1) a.2
  let e := stripXc c (b.2.length + 1) b.2
  fnorm (combo g.2 W) == fnorm g.1 && g.1 != [] && e.2.length == 1 &&
    fnorm (fmul (List.replicate a.1 0 ++ [1]) (fmul (fpowX1 b.1) (fmul (fpowXc c e.1) e.2))) ==
      fnorm g.1

/-- The numbers of directions with support of degree `0, 1, 2`. -/
def censusCountsF (c : ℕ) : List ℕ :=
  let S := dirsB.map fun η => (suppOfF c η).1.2.2.2.length
  [S.countP (· == 1), S.countP (· == 2), S.countP (· == 3)]

/-- **The census.** -/
def censusChkF : Bool :=
  [1, 2, 3, 4, 5].all fun c =>
    normalOKF c && (dirsB.all fun η => (suppOfF c η).2) &&
      censusCountsF c == (if c % 2 == 1 then [397, 2, 1] else [396, 4, 0])

theorem censusChkF_ok : censusChkF = true := by
  native_decide

/-- The four rows `L̄ᵢ(η)` vanish at `h`. -/
def kerAt (c h : ℕ) (η : List ℕ) : Bool :=
  (List.range 4).all fun i => feval (rowLF c i η) h == 0

/-- **The kernels of Section 24.20.** -/
def kerChkF : Bool :=
  [1, 2, 3, 4, 5].all fun c => (List.range 7).all fun h =>
    h == 0 || h == 6 || h == c ||
      dirsB.all fun η =>
        !(kerAt c h η) || (c == 2 && h == 4 && η == [1, 4, 5, 3]) ||
          (c == 4 && h == 2 && η == [1, 0, 2, 4])

theorem kerChkF_ok : kerChkF = true := by
  native_decide

/-- The two kernels occur. -/
theorem ker_two : kerAt 2 4 [1, 4, 5, 3] = true ∧ kerAt 4 2 [1, 0, 2, 4] = true := by
  native_decide

end FP

end NahmDR
