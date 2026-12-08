import NahmDR.Mix14Defs
import NahmDR.DU76Defs

/-!
# The quartic point of the canonical five-point fibres: the computation (Section 11.4)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.4 (the
six-fibre refinement) and Lemma 11.2(i). For the canonical matrix `a = 1` with integral shifts
and scalar, the four fibres `(a, b, d, B, C; r) ≡ (1, 6, d₀, 4, C₀; 1)`, `d₀ ∈ {4, 5}`,
`C₀ ∈ {3, 4}`, carry a rational determinant-unit point and a quartic one. This file computes,
for the quartic point, the census that excludes it.

* The residue field `𝔽₇⁴` is the tower `𝔽₄₉[θ]`, `𝔽₄₉ = 𝔽₇[ι]`, `ι² = -4`, `θ² = n + tθ`; `θ` is
  the `X`-coordinate of the point. The census ring is `QW E = L5[ι][θ]` (first-order jets in the
  second digits of `r, b, d, B, C`, over `ℤ/49`).
* The lift `X' = X'(ι, θ)`, `Y' = Y'(ι, θ)` solves the Nahm equations modulo `49` in
  principal-unit form: `z²⁴⁰⁰ − 1` is divisible by `7` for `z = x', y', 1 − x', 1 − y'` and the two
  linear relations of the principal parts hold modulo `49` (`q4Lift`).
* `F₀ = Ψ₁ − rD³` and `F₁ = Ψ₂` at the lift, with the second digits as jets: at every second
  digit vector one of their eight coordinates is nonzero modulo `49` (`q4Final`). Lemma 11.2's
  refinement: the affine system of the quartic point is inconsistent (ranks `5/6`).
* The norm forms of `ι` and of `θ` are anisotropic (`q4Norm`): a coordinate vector that vanishes
  modulo `49` at the point vanishes coordinatewise.

This file only computes; the semantic side is in `Q4Sem`.
-/

namespace NahmDR.Q4

open NahmDR.JetL NahmDR.Mix14

/-- `L5[ι]`, `ι² = -4`. -/
abbrev QI : Type := QuadraticAlgebra L5 (L5.const (-((4 : ℕ) : Z49))) 0

/-- An entry: the fibre `(1, 6, d₀, 4, C₀; 1)`, the quadratic `θ² = n + tθ` over `𝔽₄₉`
(`n = n₀ + n₁ι`, `t = t₀ + t₁ι`) and the lift `X' = x₀₀ + x₀₁ι + (x₁₀ + x₁₁ι)θ`, `Y'` (mod `49`). -/
structure QE where
  d0 : ℕ
  C0 : ℕ
  n0 : ℕ
  n1 : ℕ
  t0 : ℕ
  t1 : ℕ
  X : ℕ × ℕ × ℕ × ℕ
  Y : ℕ × ℕ × ℕ × ℕ
deriving DecidableEq, Repr

/-- The embedding `L5 → L5[ι]`. -/
def cI (x : L5) : QI := ⟨x, 0⟩

/-- `n`, `t`. -/
def nE (E : QE) : QI := ⟨L5.const (E.n0 : Z49), L5.const (E.n1 : Z49)⟩
def tE (E : QE) : QI := ⟨L5.const (E.t0 : Z49), L5.const (E.t1 : Z49)⟩

/-- The census ring `L5[ι][θ]`. -/
abbrev QW (E : QE) : Type := QuadraticAlgebra QI (nE E) (tE E)

section W

variable {E : QE}

/-- The embedding `L5 → L5[ι][θ]`. -/
def cW (x : L5) : QW E := ⟨cI x, 0⟩

/-- `θ`. -/
def thW : QW E := ⟨0, 1⟩

/-- `ι`. -/
def ioW : QW E := ⟨⟨0, 1⟩, 0⟩

/-- `c₀₀ + c₀₁ι + (c₁₀ + c₁₁ι)θ` (modulo `49`). -/
def mkW (p : ℕ × ℕ × ℕ × ℕ) : QW E :=
  ⟨⟨L5.const (p.1 : Z49), L5.const (p.2.1 : Z49)⟩,
    ⟨L5.const (p.2.2.1 : Z49), L5.const (p.2.2.2 : Z49)⟩⟩

/-- `xᵏ` by repeated multiplication. -/
def qpowW (x : QW E) : ℕ → QW E
  | 0 => 1
  | k + 1 => x * qpowW x k

/-- The product, not inlined (keeps the compiled code of `p2400W` small). -/
@[noinline] def mulW (x y : QW E) : QW E := x * y

/-- `x²⁴⁰⁰` by squaring: `2400 = 3 · 25 · 32`. -/
def p2400W (x : QW E) : QW E :=
  let x3 := mulW (mulW x x) x
  let x15 := mulW (mulW (mulW (mulW x3 x3) x3) x3) x3
  let x75 := mulW (mulW (mulW (mulW x15 x15) x15) x15) x15
  let y2 := mulW x75 x75
  let y4 := mulW y2 y2
  let y8 := mulW y4 y4
  let y16 := mulW y8 y8
  mulW y16 y16

/-- `∑ cᵢ xⁱ` by Horner's rule (integer coefficients modulo `49`). -/
def hornW (x : QW E) : List ℤ → QW E
  | [] => 0
  | c :: cs => cW (L5.const ((c : Z49))) + x * hornW x cs

/-- A monomial at values in `L5[ι][θ]`. -/
def evalMonW (v : ℕ → QW E) : ℕ → Mon → QW E
  | _, [] => 1
  | i, e :: es => if e = 0 then evalMonW v (i + 1) es else qpowW (v i) e * evalMonW v (i + 1) es

/-- A polynomial at values in `L5[ι][θ]` (accumulator; coefficients modulo `49`). -/
def evalW (v : ℕ → QW E) (acc : QW E) : QPoly → QW E
  | [] => acc
  | (m, c) :: p => evalW v (acc + cW (L5.const (Mod14.qmod 2 c)) * evalMonW v 0 m) p

/-- The norm `x² + 4y²` of `L5[ι]`. -/
def normI (z : QI) : L5 := z.re * z.re - L5.const (-((4 : ℕ) : Z49)) * (z.im * z.im)

/-- The inverse of a unit of `L5[ι]`. -/
def invI (z : QI) : QI := ⟨z.re * L5.inv (normI z), -(z.im * L5.inv (normI z))⟩

/-- The norm `x² + txy − ny²` of `L5[ι][θ]` over `L5[ι]`. -/
def normW (z : QW E) : QI := z.re * z.re + tE E * z.re * z.im - nE E * z.im * z.im

/-- The inverse of a unit of `L5[ι][θ]`. -/
def invW (z : QW E) : QW E :=
  ⟨(z.re + tE E * z.im) * invI (normW z), -(z.im * invI (normW z))⟩

/-- `z · z⁻¹ = 1`. -/
def invOKW (z : QW E) : Bool := z * invW z == 1

/-- `7` divides the four coordinates (at every digit vector). -/
def dv1W (z : QW E) : Bool :=
  z.re.re.c.val % 7 == 0 && z.re.im.c.val % 7 == 0 && z.im.re.c.val % 7 == 0 &&
    z.im.im.c.val % 7 == 0

/-- `49` divides the four coordinates (at every digit vector). -/
def dv2W (z : QW E) : Bool := zeroL z.re.re && zeroL z.re.im && zeroL z.im.re && zeroL z.im.im

/-- The four coordinates vanish at a digit vector. -/
def sysW (u0 u1 u2 u3 u4 : Z49) (z : QW E) : Bool :=
  L5.evF u0 u1 u2 u3 u4 z.re.re == 0 && L5.evF u0 u1 u2 u3 u4 z.re.im == 0 &&
    L5.evF u0 u1 u2 u3 u4 z.im.re == 0 && L5.evF u0 u1 u2 u3 u4 z.im.im == 0

end W

/-! ## The norm forms -/

/-- `x² + 4y²` has no nontrivial zero modulo `7`. -/
def nfI : Bool := (List.range 7).all fun x => (List.range 7).all fun y =>
  (x == 0 && y == 0) || ((x : ZMod 7) * x + 4 * (y : ZMod 7) * y != 0)

/-- The norm `u² + tuv − nv²` of `𝔽₄₉[θ]` over `𝔽₄₉`, `u = u₀ + u₁ι`, `v = v₀ + v₁ι`, as the pair of
its coordinates. -/
def nfPair (E : QE) (u0 u1 v0 v1 : ZMod 7) : ZMod 7 × ZMod 7 :=
  let n0 : ZMod 7 := E.n0
  let n1 : ZMod 7 := E.n1
  let t0 : ZMod 7 := E.t0
  let t1 : ZMod 7 := E.t1
  -- `uu = u²`, `uv = uv`, `vv = v²` in `𝔽₇[ι]`, then `uu + t·uv − n·vv`
  let uu0 := u0 * u0 - 4 * u1 * u1
  let uu1 := 2 * u0 * u1
  let uv0 := u0 * v0 - 4 * u1 * v1
  let uv1 := u0 * v1 + u1 * v0
  let vv0 := v0 * v0 - 4 * v1 * v1
  let vv1 := 2 * v0 * v1
  (uu0 + (t0 * uv0 - 4 * t1 * uv1) - (n0 * vv0 - 4 * n1 * vv1),
    uu1 + (t0 * uv1 + t1 * uv0) - (n0 * vv1 + n1 * vv0))

/-- The norm of `𝔽₇⁴ = 𝔽₄₉[θ]` over `𝔽₄₉` has no nontrivial zero. -/
def nfW (E : QE) : Bool :=
  (List.range 7).all fun u0 => (List.range 7).all fun u1 => (List.range 7).all fun v0 =>
    (List.range 7).all fun v1 =>
      (u0 == 0 && u1 == 0 && v0 == 0 && v1 == 0) ||
        nfPair E (u0 : ZMod 7) (u1 : ZMod 7) (v0 : ZMod 7) (v1 : ZMod 7) != (0, 0)

/-- **The norm checks.** -/
def q4Norm (E : QE) : Bool := nfI && nfW E

/-! ## The lift -/

def XpW (E : QE) : QW E := mkW E.X
def YpW (E : QE) : QW E := mkW E.Y

/-- `x' = X'/(1 + X')`, `y' = Y'/(1 + Y')`. -/
def xpW (E : QE) : QW E := XpW E * invW (1 + XpW E)
def ypW (E : QE) : QW E := YpW E * invW (1 + YpW E)

/-- The principal parts `z²⁴⁰⁰ − 1` of `x', y', 1 − x', 1 − y'`. -/
def uxW (E : QE) : QW E := p2400W (xpW E) - 1
def uyW (E : QE) : QW E := p2400W (ypW E) - 1
def u1xW (E : QE) : QW E := p2400W (1 - xpW E) - 1
def u1yW (E : QE) : QW E := p2400W (1 - ypW E) - 1

/-- **The lift**: it solves the Nahm equations modulo `49` (with `a = 1`, `b ≡ 6`, `d ≡ d₀`). -/
def q4Lift (E : QE) : Bool :=
  invOKW (1 + XpW E) && invOKW (1 + YpW E) &&
  dv1W (uxW E) && dv1W (uyW E) && dv1W (u1xW E) && dv1W (u1yW E) &&
  dv2W (u1xW E - uxW E - cW (L5.const ((6 : ℕ) : Z49)) * uyW E) &&
  dv2W (u1yW E - cW (L5.const ((6 : ℕ) : Z49)) * uxW E - cW (L5.const (E.d0 : Z49)) * uyW E)

/-! ## The coefficient equations at the lift -/

/-- The parameters as jets: `r = 1 + ε₀`, `b = 6 + ε₁`, `d = d₀ + ε₂`, `B = 4 + ε₃`, `C = C₀ + ε₄`
(and `a = 1`). -/
def prW (E : QE) : L5 := L5.const ((1 : ℕ) : Z49) + L5.eps 0
def pbW (E : QE) : L5 := L5.const ((6 : ℕ) : Z49) + L5.eps 1
def pdW (E : QE) : L5 := L5.const (E.d0 : Z49) + L5.eps 2
def pBW (E : QE) : L5 := L5.const ((4 : ℕ) : Z49) + L5.eps 3
def pCW (E : QE) : L5 := L5.const (E.C0 : Z49) + L5.eps 4

/-- The values of the universal variables at `(1, b, d, B, C, X', Y')` (`Top5.uval5`). -/
def uvW (E : QE) (i : ℕ) : QW E :=
  if i = 2 then (cW (L5.const ((1 : ℕ) : Z49)) + XpW E) * (cW (pdW E) + YpW E) - cW (pbW E * pbW E)
  else if i = 3 then cW (pdW E) + YpW E
  else if i = 4 then -cW (pbW E)
  else if i = 5 then cW (L5.const ((1 : ℕ) : Z49)) + XpW E
  else if i = 6 then cW (pBW E)
  else if i = 7 then cW (pCW E)
  else if 8 ≤ i ∧ i ≤ 18 then hornW (XpW E) (Calc.pnc (i - 8))
  else if 19 ≤ i ∧ i ≤ 29 then hornW (YpW E) (Calc.pnc (i - 19))
  else 0

/-- The table of the thirty values. -/
def vtabW (E : QE) : List (QW E) := (List.range 30).map (uvW E)

/-- `Ψⱼ` at the lift, the second digits as jets. -/
def VjW (E : QE) (j : ℕ) : QW E :=
  let tb := vtabW E
  evalW (fun i => tb.getD i 0) 0 (BP.psiLit j)

/-- `F₀ = Ψ₁ − rD³`. -/
def F0W (E : QE) : QW E := VjW E 1 - cW (prW E) * uvW E 2 * uvW E 2 * uvW E 2

/-- At every second digit vector, `A` or `B` is nonzero modulo `49`. -/
def q4FinalAux {E : QE} (A B : QW E) : Bool :=
  (List.range 7).all fun u0 => (List.range 7).all fun u1 => (List.range 7).all fun u2 =>
    (List.range 7).all fun u3 => (List.range 7).all fun u4 =>
      !(sysW (u0 : Z49) (u1 : Z49) (u2 : Z49) (u3 : Z49) (u4 : Z49) A &&
        sysW (u0 : Z49) (u1 : Z49) (u2 : Z49) (u3 : Z49) (u4 : Z49) B)

/-- **The verdict**: at every second digit vector, `F₀` or `Ψ₂` is nonzero modulo `49`. -/
def q4Final (E : QE) : Bool := q4FinalAux (F0W E) (VjW E 2)

/-- **All the checks of an entry.** -/
def q4OK (E : QE) : Bool := q4Norm E && q4Lift E && q4Final E

/-! ## The four entries (`tools/canu/quart.py`) -/

def qE1 : QE := ⟨4, 3, 5, 1, 3, 1, (7, 42, 15, 21), (30, 5, 33, 34)⟩
def qE2 : QE := ⟨4, 4, 1, 0, 2, 1, (21, 7, 8, 21), (19, 6, 8, 14)⟩
def qE3 : QE := ⟨5, 3, 1, 0, 5, 6, (0, 42, 36, 28), (48, 7, 13, 21)⟩
def qE4 : QE := ⟨5, 4, 5, 6, 2, 5, (28, 0, 15, 35), (20, 0, 34, 14)⟩

def qEnts : List QE := [qE1, qE2, qE3, qE4]

/-! ## The fibre `(1, 6, d₀, 4, C₀; 1)` -/

section Fib

open FPoly BPoly

/-- `𝔽₇[ι]`, `ι² = -4`. -/
abbrev RI : Type := QuadraticAlgebra (ZMod 7) (-((4 : ℕ) : ZMod 7)) 0

def nR (E : QE) : RI := ⟨(E.n0 : ZMod 7), (E.n1 : ZMod 7)⟩
def tR (E : QE) : RI := ⟨(E.t0 : ZMod 7), (E.t1 : ZMod 7)⟩

/-- `𝔽₇[ι][θ]`, `θ² = n + tθ`. -/
abbrev RW (E : QE) : Type := QuadraticAlgebra RI (nR E) (tR E)

section R

variable {E : QE}

def cR (a : ZMod 7) : RW E := ⟨⟨a, 0⟩, 0⟩
def thR : RW E := ⟨0, 1⟩
def mkR (p : ℕ × ℕ × ℕ × ℕ) : RW E :=
  ⟨⟨(p.1 : ZMod 7), (p.2.1 : ZMod 7)⟩, ⟨(p.2.2.1 : ZMod 7), (p.2.2.2 : ZMod 7)⟩⟩

/-- `p(z)` by Horner's rule. -/
def ev1R (z : RW E) : FP → RW E
  | [] => 0
  | a :: l => cR a + z * ev1R z l

/-- `G(z, w)`. -/
def ev2R (z w : RW E) : BP → RW E
  | [] => 0
  | c :: l => ev1R z c + w * ev2R z w l

end R

/-- `f̄ = (T² − t₀T − n₀)² + 4(t₁T + n₁)²`. -/
def fquart (E : QE) : FP :=
  fadd (fmul [-(E.n0 : ZMod 7), -(E.t0 : ZMod 7), 1] [-(E.n0 : ZMod 7), -(E.t0 : ZMod 7), 1])
    (fsmul 4 (fmul [(E.n1 : ZMod 7), (E.t1 : ZMod 7)] [(E.n1 : ZMod 7), (E.t1 : ZMod 7)]))

/-- The quartic leaf: `m = c · f̄` and `(θ, Y')` lies on `G`. -/
def quartLeaf (E : QE) (p : FP × BP) : Bool :=
  decide (flc p.1 ≠ 0) && decide (ftr p.1 = ftr (fsmul (flc p.1) (fquart E))) &&
    (ev2R (E := E) thR (mkR E.Y) p.2 == 0)

/-- The rational leaf `m = X - 1`. -/
def ratLeaf1 (p : FP × BP) : Bool := decide (ftr p.1 = [6, 1])

/-- **The leaves of the fibre** `(1, 6, d₀, 4, C₀; 1)`. -/
def fibE (E : QE) : List (FP × BP) :=
  U1S.fibL ((1 : ℕ) : ZMod 7) ((6 : ℕ) : ZMod 7) (E.d0 : ZMod 7) ((4 : ℕ) : ZMod 7) (E.C0 : ZMod 7)
    ((1 : ℕ) : ZMod 7)

/-- Good leaves, linear or constant in `Y`; each linear leaf rational or quartic; at most one
linear rational leaf. -/
def fibQ (E : QE) : Bool :=
  U1S.fiveShape (fibE E) &&
    ((fibE E).all fun p => !U1S.linLeaf p || ratLeaf1 p || quartLeaf E p) &&
    decide (((fibE E).filter fun p => U1S.linLeaf p && ratLeaf1 p).length ≤ 1)

/-- The lift has residue `θ`. -/
def liftRes (E : QE) : Bool :=
  decide (E.X.1 % 7 = 0) && decide (E.X.2.1 % 7 = 0) && decide (E.X.2.2.1 % 7 = 1) &&
    decide (E.X.2.2.2 % 7 = 0)

/-- **All the checks of an entry.** -/
def q4Fib (E : QE) : Bool := q4OK E && fibQ E && liftRes E

end Fib

end NahmDR.Q4
