import NahmDR.Wt22Defs

/-!
# The rank-one cusp of the zero-cubic rows: the computation

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 20 (row
`R1.int`): the deep places over the rank-one cusp, for integral shifts and `v(r) ≥ -k`.

The matrix is `a = t(z² + ε)`, `b = 1 + tz`, `d = t` with `v(t) ≥ 1`, and `h = a + X`. Write
`q = d(d-1)h³ - b²(b+2d-1)h² + b³(2a-1+b)h - b³a(a-1)` for the cubic of the cusp, `s = q/t`,
`δ = D/t` and `u = δ/s²`. The normal forms `Wt22.chartN j` of `h^{3j} Ψⱼ` (Section 22.2) are
polynomials in `h, Q, b, X, Y₀, D, U, V`. This file rewrites them:

* `kTil j m p`: the terms of total degree `m` in `D, U, V` of `p = chartN j` are
  `D^m q^{2j-2m} K̃_{j,m}` with a polynomial `K̃_{j,m}` in `h, a, β = b - 1, d, B, C`
  (`Q ↦ q`, `X ↦ h - a`, `Y₀ ↦ b²/h - d`, `U ↦ DB`, `V ↦ DC`).
* `kSc o K`: the terms of degree `o` and `o + 1` in `a, β, d` of `K`, at `a = tα`, `β = tz`,
  `d = t`, divided by `tᵒ`: a polynomial in `h, α, z, B, C` and `t = x₁₆`.
* `gamP`: `Γ₃ = 1105/1152 + u K₃₁ + u² K₃₂ + u³ K₃₃ + u⁴ s² K₃₄`, the leading part of
  `h⁹ Ψ₃ / (t⁶ s⁶)`.
* a class is `(H, B̄, C̄)` with `z ≡ H ∈ {1, …, 5}`. `stepJ` substitutes `h = H + η`,
  `α = H² + π_α`, `z = H + π_z`, `s = σ₁ η + ς₂` (`σ₁ = -3H(H + 1)`), `B = B̄ + π_B`,
  `C = C̄ + π_C`, and drops the terms of weight above `M`, where `η` has weight one and
  `π_α, π_z, π_B, π_C, υ₂, t, ς₂` have weight two.
* `clsChk`: in every class `K₁₁ ≡ κ₀ + κ₁ η`, the numbers `ū, υ₁` solve
  `5/24 + (ū + υ₁ η)(κ₀ + κ₁ η) ≡ 0`, and at `u = ū + υ₁ η + υ₂` the polynomial `Γ₃ - 385/864`
  has only terms that are divisible by `49`, or divisible by `7` and of positive weight.

Variables: `h = x₀`, `1/h = x₂₆`, `Q = x₂`, `b = x₃₀`, `X = x₃₁`, `Y₀ = x₃₂`, `D = x₃₃`, `U = x₃₄`,
`V = x₃₅` (as in `Wt22Defs.lean`); `a, β, d = x₃, x₄, x₅` (after the scaling: `α, z`),
`B, C = x₆, x₇`, `s = x₈`, `u = x₉`, `η = x₁₀`, `π_α, π_z, π_B, π_C = x₁₁, …, x₁₄`, `υ₂ = x₁₅`,
`t = x₁₆`, `ς₂ = x₁₇`. `tools/cusp24/` has the python-flint version.
-/

namespace NahmDR

namespace Cusp24

open Calc QPoly Univ Deriv7 Cen22 Trunc22 Wt22

/-! ## The variables -/

/-- `h`. -/
def zh : QPoly := xC 0

/-- `1/h`. -/
def zhi : QPoly := xC 26

/-- `a` (after the scaling: `α`). -/
def za : QPoly := xC 3

/-- `β = b - 1` (after the scaling: `z`). -/
def zbe : QPoly := xC 4

/-- `d`. -/
def zd : QPoly := xC 5

/-- `B`. -/
def zB : QPoly := xC 6

/-- `C`. -/
def zC : QPoly := xC 7

/-- `s = q/t`. -/
def zS : QPoly := xC 8

/-- `u = δ/s²`. -/
def zu : QPoly := xC 9

/-- `η = h - H`. -/
def zeta : QPoly := xC 10

/-- `t`. -/
def zt : QPoly := xC 16

/-- `b = 1 + β`. -/
def zb : QPoly := add (cC 1) zbe

/-- The cubic `q = d(d-1)h³ - b²(b+2d-1)h² + b³(2a-1+b)h - b³a(a-1)` in `h, a, β, d`. -/
def qP : QPoly :=
  sub (add (sub (mul (mul zd (sub zd (cC 1))) (pow nvC zh 3))
        (mul (mul (mul zb zb) (add zbe (smul 2 zd))) (pow nvC zh 2)))
      (mul (mul (pow nvC zb 3) (add (smul 2 za) zbe)) zh))
    (mul (pow nvC zb 3) (mul za (sub za (cC 1))))

/-- `X = h - a`. -/
def sX : QPoly := sub zh za

/-- `Y₀ = b²/h - d`. -/
def sY0 : QPoly := sub (mul (mul zb zb) zhi) zd

/-! ## The parts of fixed degree in `D, U, V` -/

/-- The total degree in `D, U, V`. -/
def dTot (m : Mon) : ℕ := m.getD 33 0 + m.getD 34 0 + m.getD 35 0

/-- The terms of total degree at least `m` (as nested filters). -/
def restD : ℕ → QPoly → QPoly
  | 0, p => p
  | m + 1, p => (restD m p).filter fun t => !(dTot t.1 == m)

/-- The terms of total degree `m`. -/
def grpD (m : ℕ) (p : QPoly) : QPoly := (restD m p).filter fun t => dTot t.1 == m

/-- `D ↦ 1`, `U ↦ B`, `V ↦ C`. -/
def unD (p : QPoly) : QPoly := substVarB 35 zC (substVarB 34 zB (substVarB 33 (cC 1) p))

/-- The exponent of `q` in the part of degree `m` of `h^{3j} Ψⱼ`. -/
def qExp (j m : ℕ) : ℕ := 2 * j - 2 * m

/-- The part of degree `m`, without `D^m`, divided by `Q^{2j-2m}`. -/
def preK (j m : ℕ) (p : QPoly) : QPoly := lowerD (qExp j m) (unD (grpD m p))

/-- Every term of the part of degree `m` contains `Q^{2j-2m}`. -/
def preOK (j m : ℕ) (p : QPoly) : Bool :=
  (unD (grpD m p)).all fun t => decide (qExp j m ≤ t.1.getD 2 0) && decide (2 < t.1.length)

/-- `Q ↦ q`, `X ↦ h - a`, `Y₀ ↦ b²/h - d`, `b ↦ 1 + β`, and `h · (1/h) = 1`. -/
def toK (p : QPoly) : QPoly :=
  cancelXW (substVarB 30 zb (substVarB 32 sY0 (substVarB 31 sX (substVarB 2 qP p))))

/-- `K̃_{j,m}` in `h, a, β, d, B, C`. -/
def kTil (j m : ℕ) (p : QPoly) : QPoly := toK (preK j m p)

/-- The variables of `K̃`. -/
def varsK : List ℕ := [0, 3, 4, 5, 6, 7]

/-! ## The terms of degree at least five in `D, U, V` -/

/-- Degree five and no `Q`. -/
def c5 (p : QPoly) : QPoly :=
  (restD 5 p).filter fun t => dTot t.1 == 5 && t.1.getD 2 0 == 0

/-- The other terms of degree at least five. -/
def c5Rest (p : QPoly) : QPoly :=
  (restD 5 p).filter fun t => !(dTot t.1 == 5 && t.1.getD 2 0 == 0)

/-- The coefficient of `D⁵` in `c5`, at the base point `X = h`, `b = 1`, `Y₀ = 1/h`. -/
def c5Base (p : QPoly) : QPoly :=
  cancelXW (substVarB 32 zhi (substVarB 30 (cC 1) (substVarB 31 zh (unD (c5 p)))))

/-- The other terms have `Q` or degree at least six. -/
def c5RestOK (p : QPoly) : Bool :=
  (c5Rest p).all fun t => decide (6 ≤ t.1.getD 2 0 + dTot t.1)

/-! ## The scaling `a = tα`, `β = tz`, `d = t` -/

/-- The degree in `a, β, d`. -/
def deg3 (m : Mon) : ℕ := sdegL [3, 4, 5] m

/-- The terms of degree `o`. -/
def kLo (o : ℕ) (K : QPoly) : QPoly := K.filter fun t => deg3 t.1 == o

/-- The other terms. -/
def kR1 (o : ℕ) (K : QPoly) : QPoly := K.filter fun t => !(deg3 t.1 == o)

/-- The terms of degree `o + 1`. -/
def kMid (o : ℕ) (K : QPoly) : QPoly := (kR1 o K).filter fun t => deg3 t.1 == o + 1

/-- The terms of degree at least `o + 2` (see `kRestOK`). -/
def kRest (o : ℕ) (K : QPoly) : QPoly := (kR1 o K).filter fun t => !(deg3 t.1 == o + 1)

/-- `kRest` has only terms of degree at least `o + 2`. -/
def kRestOK (o : ℕ) (K : QPoly) : Bool := (kRest o K).all fun t => decide (o + 2 ≤ deg3 t.1)

/-- `K̃ / tᵒ` modulo `t²`, in `h, α, z, B, C` and `t = x₁₆`. -/
def kSc (o : ℕ) (K : QPoly) : QPoly :=
  add (substVarB 5 (cC 1) (kLo o K)) (mul zt (substVarB 5 (cC 1) (kMid o K)))

/-! ## The leading parts of the first and the third equation -/

/-- `s = q/t` at `a = tα`, `β = tz`, `d = t`:
`(t - 1)h³ - b²(z + 2)h² + b³(2α + z)h - b³α(tα - 1)` with `b = 1 + tz`. -/
def sQP : QPoly :=
  let bt := add (cC 1) (mul zt zbe)
  sub (add (sub (mul (sub zt (cC 1)) (pow nvC zh 3))
        (mul (mul (mul bt bt) (add zbe (cC 2))) (pow nvC zh 2)))
      (mul (mul (pow nvC bt 3) (add (smul 2 za) zbe)) zh))
    (mul (pow nvC bt 3) (mul za (sub (mul zt za) (cC 1))))

/-- `Γ₃ = 1105/1152 + u K₁ + u² K₂ + u³ K₃ + u⁴ s² K₄`. -/
def gamP (K1 K2 K3 K4 : QPoly) : QPoly :=
  add (const nvC (1105 / 1152)) (add (mul zu K1) (add (mul (pow nvC zu 2) K2)
    (add (mul (pow nvC zu 3) K3) (mul (mul (pow nvC zu 4) (pow nvC zS 2)) K4))))

/-! ## The classes -/

/-- The weight: `η` has weight one, `π_α, π_z, π_B, π_C, υ₂, t, ς₂` have weight two. -/
def wtJ (m : Mon) : ℕ :=
  m.getD 10 0 + 2 * (m.getD 11 0 + m.getD 12 0 + m.getD 13 0 + m.getD 14 0 + m.getD 15 0 +
    m.getD 16 0 + m.getD 17 0)

/-- The terms of weight at most `M`. -/
def keepJ (M : ℕ) (p : QPoly) : QPoly := p.filter fun t => decide (wtJ t.1 ≤ M)

/-- Substitute `s` for the variable `i` and keep the terms of weight at most `M`; the flag says
that the polynomials so far were `7`-integral. -/
def stepJ (M i : ℕ) (s : QPoly) (A : QPoly × Bool) : QPoly × Bool :=
  let r := substVarB i s A.1
  (keepJ M r, A.2 && intOK r)

/-- `n + xᵢ`. -/
def shiftP (n i : ℕ) : QPoly := add (cC n) (xC i)

/-- `s` at `h = H + η`, `α = H² + π_α`, `z = H + π_z`, without truncation. -/
def sHP (H : ℕ) : QPoly :=
  substVarB 4 (shiftP H 12) (substVarB 3 (shiftP (H * H) 11) (substVarB 0 (shiftP H 10) sQP))

/-- `σ₁ = -3H(H + 1)`, the derivative of `s` at the cusp. -/
def sig (H : ℕ) : ℚ := -(3 * (H : ℚ) * ((H : ℚ) + 1))

/-- `s = σ₁ η + ς₂`. -/
def sLin (H : ℕ) : QPoly := add (smul (sig H) zeta) (xC 17)

/-- `s - σ₁ η` is `7`-integral and has only terms of weight at least two. -/
def sOK (H : ℕ) : Bool :=
  intOK (sHP H) && decide (normalize (keepJ 1 (sHP H)) = normalize (smul (sig H) zeta))

/-- The substitutions that depend on `H` only. -/
def stageH (M H : ℕ) (P : QPoly) : QPoly × Bool :=
  stepJ M 8 (sLin H) (stepJ M 4 (shiftP H 12) (stepJ M 3 (shiftP (H * H) 11)
    (stepJ M 0 (shiftP H 10) (P, intOK P))))

/-- `B = B̄ + π_B`, `C = C̄ + π_C`. -/
def stageC (M Bb Cb : ℕ) (A : QPoly × Bool) : QPoly × Bool :=
  stepJ M 7 (shiftP Cb 14) (stepJ M 6 (shiftP Bb 13) A)

/-- The coefficient of the monomial `μ`. -/
def coefAt (μ : Mon) (p : QPoly) : ℚ :=
  (p.filter fun t => t.1 == μ).foldr (fun t a => t.2 + a) 0

/-- The monomial `1`. -/
def mon0 : Mon := List.replicate nvC 0

/-- The monomial `η`. -/
def monE : Mon := List.replicate 10 0 ++ 1 :: List.replicate 25 0

/-- `κ₀ + κ₁ η`. -/
def linP (k0 k1 : ℚ) : QPoly := add (const nvC k0) (smul k1 zeta)

/-- `7` divides the numerator. -/
def d7 (c : ℚ) : Bool := decide ((7 : ℤ) ∣ c.num)

/-- `49` divides the numerator. -/
def d49 (c : ℚ) : Bool := decide ((49 : ℤ) ∣ c.num)

/-- The denominator is prime to `7`. -/
def i7 (c : ℚ) : Bool := decide (¬ 7 ∣ c.den)

/-- The conditions on `ū, υ₁`: `5/24 + ū κ₀ ≡ 0` and `ū κ₁ + υ₁ κ₀ ≡ 0`. -/
def uOK (k0 k1 : ℚ) (p : ℕ × ℕ) : Bool :=
  d7 ((p.1 : ℚ) * k0 + 5 / 24) && d7 ((p.1 : ℚ) * k1 + (p.2 : ℚ) * k0)

/-- The pair `(ū, υ₁)` with `0 ≤ ū, υ₁ ≤ 6`. -/
def findU (k0 k1 : ℚ) : ℕ × ℕ :=
  (((List.range 49).map fun n => (n / 7, n % 7)).find? (uOK k0 k1)).getD (0, 0)

/-- `u = ū + υ₁ η + υ₂`. -/
def uSub (p : ℕ × ℕ) : QPoly := add (add (cC p.1) (smul (p.2 : ℚ) zeta)) (xC 15)

/-- A term of `Γ₃ - 385/864` in a class: `7`-integral, and divisible by `49`, or divisible by
`7` and of positive weight. -/
def gamOK (p : QPoly) : Bool :=
  p.all fun t => i7 t.2 && (d49 t.2 || (d7 t.2 && decide (1 ≤ wtJ t.1)))

/-- The class `(H, B̄, C̄)`, given `K₁₁` (truncated at weight one, at `h, α, z`) and `Γ₃`
(truncated at weight two, at `h, α, z, s`). -/
def clsOne (A1 A3 : QPoly × Bool) (Bb Cb : ℕ) : Bool :=
  let kap := stageC 1 Bb Cb A1
  let k0 := coefAt mon0 kap.1
  let k1 := coefAt monE kap.1
  let U := findU k0 k1
  let g := stepJ 2 9 (uSub U) (stageC 2 Bb Cb A3)
  kap.2 && decide (normalize kap.1 = normalize (linP k0 k1)) && i7 k0 && !(d7 k0) && i7 k1 &&
    uOK k0 k1 U && g.2 && gamOK (normalize (sub g.1 (const nvC (385 / 864))))

/-- All classes over `H`. -/
def clsH (K11 G3 : QPoly) (H : ℕ) : Bool :=
  let A1 := stageH 1 H K11
  let A3 := stageH 2 H G3
  (List.range 7).all fun Bb => (List.range 7).all fun Cb => clsOne A1 A3 Bb Cb

/-! ## The checks -/

/-- The shape of `K̃_{j,m}`: the division by `Q^{2j-2m}` is exact, and `K̃` is a `7`-integral
polynomial in `h, a, β, d, B, C`. -/
def shapeK (j m : ℕ) (p K : QPoly) : Bool :=
  preOK j m p && intOK K && Norm22.varsOK varsK K

/-- `K` has no term of degree below `o` in `a, β, d`, and `kRest` is the part of degree at least
`o + 2`. -/
def ordOK (o : ℕ) (K : QPoly) : Bool :=
  kRestOK o K && ((List.range o).all fun k => decide (kLo k K = []))

/-- The checks for `Ψ₁`: no term of degree above three in `D, U, V`, the shapes,
`K̃_{1,0} = 5/24`, and the order of `K̃_{1,1}`. -/
def chk1 (p K0 K1 K2 K3 : QPoly) : Bool :=
  decide (restD 4 p = []) && intOK p && shapeK 1 0 p K0 && shapeK 1 1 p K1 && shapeK 1 2 p K2 &&
    shapeK 1 3 p K3 && decide (K0 = const nvC (5 / 24)) && ordOK 1 K1

/-- The checks for `Ψ₃`. -/
def chk3 (p K0 K1 K2 K3 K4 : QPoly) : Bool :=
  intOK p && shapeK 3 0 p K0 && decide (K0 = const nvC (1105 / 1152)) &&
    shapeK 3 1 p K1 && ordOK 1 K1 && shapeK 3 2 p K2 && ordOK 2 K2 &&
    shapeK 3 3 p K3 && ordOK 3 K3 && shapeK 3 4 p K4 && ordOK 2 K4 &&
    c5RestOK p && decide (c5Base p = []) && intOK (unD (c5 p))

/-- All checks for the normal forms `p1, p3` of `h³ Ψ₁`, `h⁹ Ψ₃`. -/
def allOf (p1 p3 : QPoly) : Bool :=
  let K10 := kTil 1 0 p1
  let K11 := kTil 1 1 p1
  let K12 := kTil 1 2 p1
  let K13 := kTil 1 3 p1
  let K30 := kTil 3 0 p3
  let K31 := kTil 3 1 p3
  let K32 := kTil 3 2 p3
  let K33 := kTil 3 3 p3
  let K34 := kTil 3 4 p3
  let K := kSc 1 K11
  let G := gamP (kSc 1 K31) (kSc 2 K32) (kSc 3 K33) (kSc 2 K34)
  chk1 p1 K10 K11 K12 K13 && chk3 p3 K30 K31 K32 K33 K34 &&
    ([1, 2, 3, 4, 5].all fun H => sOK H && clsH K G H)

/-- **The checks of the rank-one cusp**, with the universal `Ψ₁, …, Ψ₄` computed once. -/
def allChk : Bool :=
  let P := psi4s
  allOf (nfOf (clearH (3 * 1) (chart0 (get P 1)))) (nfOf (clearH (3 * 3) (chart0 (get P 3))))

end Cusp24

end NahmDR
