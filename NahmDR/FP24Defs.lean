import NahmDR.BP24Defs

/-!
# The five flat pairs of Section 24: the computations

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections
24.13–24.14. For the five flat pairs `z̄ = c = 1, …, 5` (matrix direction `(c² : c : 1)`, shift
direction `(c : 1)`) the normalized equations are those of the boundary pairs,

  `Eⱼ = τ^{j+1} X^{3j} Ψⱼ / t^{2j}`   (`j = 2, 3, 4`),
  `E₀ = τ² X³ Ψ₁ / t² − R X³ (D/t)³`,

now at `a = t(ℓ² + εa)`, `b = 1 + t(ℓ + εb)`, `d = t`, `Y = (1 + tQ)/X`, `τB = ℓ`, `τC = 1`,
with `ℓ = u + c` (`ℓ = B/C` is the actual rational shift coordinate and `u = ℓ − c` is small)
and `R = 1/2 + εR`. This is the family of the boundary pair `z = −1` of `BP24Defs.lean` with
`−1` replaced by `c`. The difference is in the base: at `εa = εb = Q = 0` the equations vanish
at `τ = 0` for every `ℓ` and `t` (the retraction at infinite shift of Section 24.13), but not at
`u = 0`. So every term of the base contains `t^{2j} τ` (`baseOKF`), the base coefficient is
that of `t^{2j} τ` at `u = 0` (`kbarF`), and the transverse parameters are
`(εa, εb, εR, τ)`.

The weight-`2j` forms `KA j` and all the truncated arithmetic are those of `BP24Defs.lean`.
`tools/fp24/` has the python-flint prototypes (`fpl.py`, `fpk.py`, `fpc.py`).
-/

namespace NahmDR

namespace FP

open Calc QPoly Univ Univ5 Deriv7 Soft24 BP

/-! ## The base, exactly -/

/-- `ℓ = u + c`, in the variables `t, u, τ, X, X𝔇` of the base. -/
def ellF (c : ℕ) : QPoly := add (xZ 1) (cZ (c : ℚ))

/-- The base family, each factor times `X^w` with `w` its weight (`wZ`): `X𝔇`, `X s₁₁ = tX + 1`,
`s₁₂ = −(1 + tℓ)`, `s₂₂ = tℓ² + X`, `Pₖ(X)`, `Pₖ*(X)`. -/
def baseF (c i : ℕ) : QPoly :=
  let l := ellF c
  if i = 2 then xZ 4 else if i = 3 then add (mul (xZ 0) (xZ 3)) (cZ 1) else
    if i = 4 then neg (add (cZ 1) (mul (xZ 0) l)) else
    if i = 5 then add (mul (xZ 0) (mul l l)) (xZ 3) else
    if 8 ≤ i ∧ i ≤ 18 then evalPQ nvZ (i - 8) (xZ 3) else
      if 19 ≤ i ∧ i ≤ 29 then revPQ nvZ (i - 19) (xZ 3) else []

/-- `X𝔇 = t(X − ℓ)²` on the base family. -/
def sDF (c : ℕ) : QPoly := mul (xZ 0) (mul (sub (xZ 3) (ellF c)) (sub (xZ 3) (ellF c)))

/-- `X^N τ^{j+1} X^{3j} Ψⱼ` on the base family (`N = wMax`), exactly, before division by
`t^{2j}`; here `τB = ℓ`. -/
def basePF (c j : ℕ) : QPoly :=
  let p := psiLit j
  let N := wMax p
  let T := (List.range 30).map fun i => (List.range (maxExp i p + 1)).map (tpowZ (baseF c i))
  let TB := (List.range (j + 2)).map (tpowZ (ellF c))
  let S := TData.bsum 30 (p.map (termZ j N T TB))
  substZ 4 (sDF c) S

/-- The base of `E₀` before division by `t²`, times `X^N`: `X^N (τ² X³ Ψ₁ − t² (1/2) (X − ℓ)⁶)`
(on the base family `X³ δ³ = (X − ℓ)⁶`, and `R = 1/2`). -/
def baseE0F (c : ℕ) : QPoly :=
  sub (basePF c 1) (mul (pow nvZ (xZ 3) (wMax (psiLit 1)))
    (mul (mul (xZ 0) (xZ 0)) (mul (cZ (1 / 2)) (pow nvZ (sub (xZ 3) (ellF c)) 6))))

/-- The base of the `i`-th equation (`E₀, E₁, E₂, E₃`), before division by `t^{2j}`, times
`X^N`. -/
def baseEF (c i : ℕ) : QPoly := if i = 0 then baseE0F c else basePF c (i + 1)

/-- Every term contains `t^{2j}` and `τ`. -/
def baseOKF (j : ℕ) (p : QPoly) : Bool :=
  p.all fun t => decide (2 * j ≤ t.1.getD 0 0) && decide (1 ≤ t.1.getD 2 0)

/-- The coefficient of `t^{2j} τ` at `u = 0`, a polynomial in `X` (times `X^{-N}`). -/
def kbarF (j : ℕ) (p : QPoly) : QPoly :=
  (p.filter fun t => t.1.getD 0 0 == 2 * j && t.1.getD 1 0 == 0 && t.1.getD 2 0 == 1).map
    fun t => ((t.1.set 0 0).set 2 0, t.2)

/-! ## The first-order part -/

/-- `ℓ = u + c`, in the variables `X, 1/X, u, τ, t, Q, εa, εb, εR, A₁, A₂, A₃, A₄, τB` of the
first-order part. -/
def ellLF (c : ℕ) : QPoly := add (xL 2) (cL (c : ℚ))

/-- `K = KA j` at `A = (ℓ² + εa, ℓ + εb, 1, Q)` and `τB = ℓ`, truncated. -/
def linKF (c : ℕ) (K : QPoly × Bool) : QPoly × Bool :=
  let l := ellLF c
  let A0 := transKA K.1
  let r1 := substL 9 (add (mul l l) (xL 6)) (A0, K.2 && intOK A0)
  let r2 := substL 10 (add l (xL 7)) r1
  let r3 := substL 11 (cL 1) r2
  let r4 := substL 12 (xL 5) r3
  substL 13 l r4

/-- `δ = D/t = (ℓ² + εa)/X + X + Q − 2(ℓ + εb) + t((ℓ² + εa)(1 + Q/X) − (ℓ + εb)²)`. -/
def sDelF (c : ℕ) : QPoly :=
  let l := ellLF c
  let a1 := add (mul l l) (xL 6)
  let a2 := add l (xL 7)
  add (sub (add (add (mul (xL 1) a1) (xL 0)) (xL 5)) (smul 2 a2))
    (mul (xL 4) (sub (mul a1 (add (cL 1) (mul (xL 1) (xL 5)))) (mul a2 a2)))

/-- `R = 1/2 + εR`. -/
def sRF : QPoly := add (cL (1 / 2)) (xL 8)

/-- `R X³ δ³`, truncated. -/
def e0xF (c : ℕ) : QPoly × Bool :=
  let d := (sDelF c, intOK (sDelF c))
  let m := fun (p q : QPoly × Bool) =>
    let r := cancelL (tmulL p.1 q.1)
    (r, p.2 && q.2 && intOK r)
  let d3 := m (m d d) d
  let x3 := pow nvL (xL 0) 3
  m (m (sRF, intOK sRF) (x3, true)) d3

/-- The polynomial whose kept part of degree one is the first-order part, with its flag. -/
def linPreF (c i : ℕ) (K : QPoly × Bool) : QPoly × Bool :=
  if i = 0 then
    let a := linKF c K
    let b := e0xF c
    let r := sub a.1 b.1
    (r, a.2 && b.2 && intOK r)
  else linKF c K

/-- The truncated first-order part of the `i`-th equation (`K = KA (i + 1)`), with its flag. -/
def linEF (c i : ℕ) (K : QPoly × Bool) : QPoly × Bool :=
  let P := linPreF c i K
  ((keepL P.1).filter fun t => edeg t.1 == 1, P.2)

/-- The coefficient `K̄` of the base, modulo `7` (the base carries the factor `X^{4j}`). -/
def colKF (j : ℕ) (p : QPoly) : List (ℕ × ℕ) :=
  laur7 (kbarF j p) fun m => Int.ofNat (m.getD 3 0) - Int.ofNat (4 * j)

end FP

end NahmDR
