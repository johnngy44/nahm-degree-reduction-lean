import NahmDR.Deriv7
import NahmDR.Top5Defs
import NahmDR.FPoly

/-!
# The leading census of Lemma 22.3: the fibres and their derivations

"Classification of symmetric rank-two modular Nahm sums" (arXiv:2611.12868), Section 22.4.
At a determinant-unit place with a shift pole, the leading equations are

  `E₀ = Q_{1,2}(X, Y; u, v) - ρ D`,   `Q_{2,3}`,   `Q_{3,4}`,

polynomials in `X, Y` whose coefficients depend on the matrix `(a, b; b, d)`, the direction
`(u, v)` and `ρ`. A *fibre* is a residue class of `(a, b, d, u, v, ρ)` modulo `7`.

This file defines
* the chart polynomials `cE0`, `cF2`, `cF3` (from the tables of `Top5Defs.lean`, in the variables
  `X = x₀`, `Y = x₁`, `u = x₆`, `v = x₇`, `a = x₃₀`, `b = x₃₁`, `d = x₃₂`, `ρ = x₃₃`), and their
  specializations to a fibre, which are then written with monomials of length `2` (`sh`);
* `build`: for a fibre, a derivation in the format of `Deriv7.lean` from the small polynomials
  `[E₀, Q_{2,3}, Q_{3,4}]` and the units `[X, 1 + X, Y, 1 + Y, D]`, ending either with the
  constant `1` (no residue point) or with `X - x₀`, `Y - y₀` (one rational residue point);
* `fibCheck`: the check of that derivation by `Deriv7.run`;
* `censusAll`: every fibre with regular matrix residue is one of the 32 curve fibres or is
  checked (the specializations are shared between the fibres);
* `chartChk`: the side conditions of the substitution into the chart;
* `fibStatus`, `statsOf`: the same with a status code, for inspection (`Cen22Probe.lean`).

`build` is not trusted: only `fibCheck` enters the proofs. It follows `tools/cen22/census.py`.
Write `E₀ = A(X) Y + B(X)`. If `gcd(A, B) = 1` then `A` is a unit, `Y` is eliminated, and the gcd
of the two resultants is computed in `𝔽₇[X]` (`FPoly.fxgcd`); if `A = 0` or `E₀` is a product of
two lines, the lines are treated one by one.
-/

namespace NahmDR

namespace Cen22

open Calc QPoly Univ Deriv7 FPoly Top5

/-! ## Polynomials in the chart (36 variables)

The universal variables keep their places `2, …, 29`; the chart adds `X = x₀`, `Y = x₁` and the
parameters `a = x₃₀`, `b = x₃₁`, `d = x₃₂`, `ρ = x₃₃`. The shifts `u = x₆`, `v = x₇` stay. -/

/-- The number of variables of the chart. -/
abbrev nvC : ℕ := 36

/-- The variable `xᵢ` of the chart. -/
def xC (i : ℕ) : QPoly := var nvC i

/-- The constant `n` of the chart. -/
def cC (n : ℕ) : QPoly := const nvC (n : ℚ)

/-- Write a polynomial of the universal variables with monomials of length `36`. -/
def padC (p : QPoly) : QPoly := p.map fun t => (mulMon t.1 (List.replicate nvC 0), t.2)

/-- `D = (a + X)(d + Y) - b²`. -/
def Dch : QPoly := sub (mul (add (xC 30) (xC 0)) (add (xC 32) (xC 1))) (mul (xC 31) (xC 31))

/-- `𝔇 ↦ D`, `s₁₁ ↦ d + Y`, `s₁₂ ↦ -b`, `s₂₂ ↦ a + X`, `p_k ↦ P_k(X)`, `q_k ↦ P_k(Y)`. -/
def subsC : List (ℕ × QPoly) :=
  [(2, Dch), (3, add (xC 32) (xC 1)), (4, neg (xC 31)), (5, add (xC 30) (xC 0))] ++
    ((List.range 11).map fun k => (8 + k, evalPQ nvC k (xC 0))) ++
    (List.range 11).map fun k => (19 + k, evalPQ nvC k (xC 1))

/-- A polynomial of the universal variables, in the chart. -/
def chartOf (p : QPoly) : QPoly := substAll subsC (padC p)

/-- Lower the exponent of `𝔇` by `n`. -/
def lowerD (n : ℕ) (p : QPoly) : QPoly := p.map fun t => (t.1.set 2 (t.1.getD 2 0 - n), t.2)

/-- `Q_{1,2}`. -/
def cQ1 : QPoly := chartOf (lowerD 2 (get tops 1))

/-- `E₀ = Q_{1,2} - ρ D`. -/
def cE0 : QPoly := sub cQ1 (mul (xC 33) Dch)

/-- `Q_{2,3}`. -/
def cF2 : QPoly := chartOf (lowerD 3 (get tops 2))

/-- `Q_{3,4}`. -/
def cF3 : QPoly := chartOf (lowerD 4 (get tops 3))

/-! ## Fibres -/

/-- A fibre: residues of `a, b, d, u, v, ρ` in `{0, …, 6}`. -/
structure Fib where
  a : ℕ
  b : ℕ
  d : ℕ
  u : ℕ
  v : ℕ
  rho : ℕ

/-- Specialization of the matrix residue. -/
def specABD (a b d : ℕ) (p : QPoly) : QPoly :=
  substAll [(30, cC a), (31, cC b), (32, cC d)] p

/-- Specialization of the direction. -/
def specUV (u v : ℕ) (p : QPoly) : QPoly := substAll [(6, cC u), (7, cC v)] p

/-- Specialization of `ρ`. -/
def specR (rho : ℕ) (p : QPoly) : QPoly := substAll [(33, cC rho)] p

/-- Specialization to a fibre: the three specializations, in this order. -/
def specF (f : Fib) (p : QPoly) : QPoly :=
  substAll [(30, cC f.a), (31, cC f.b), (32, cC f.d), (6, cC f.u), (7, cC f.v), (33, cC f.rho)] p

/-- The chart polynomials `E₀, Q_{2,3}, Q_{3,4}, D`. -/
structure CP where
  E0 : QPoly
  F2 : QPoly
  F3 : QPoly
  D : QPoly

/-- The chart polynomials of the census. -/
def cp0 : CP := ⟨cE0, cF2, cF3, Dch⟩

/-! ## Polynomials of a fibre (2 variables)

After the specialization only `X` and `Y` are left. The derivations work with monomials of
length `2`: `sh` drops the 34 other exponents, and `shOK` checks that they are zero. -/

/-- The number of variables of a fibre. -/
abbrev nvB : ℕ := 2

/-- `X`. -/
def vX : QPoly := var nvB 0

/-- `Y`. -/
def vY : QPoly := var nvB 1

/-- The constant `n`. -/
def cN (n : ℕ) : QPoly := const nvB (n : ℚ)

/-- The constant `1`. -/
def one : QPoly := const nvB 1

/-- The constant with the given residue. -/
def zv (z : ZMod 7) : QPoly := cN z.val

/-- Keep the exponents of `X` and `Y`. -/
def sh (p : QPoly) : QPoly := p.map fun t => ([t.1.getD 0 0, t.1.getD 1 0], t.2)

/-- The monomials have length `36`, and only `X` and `Y` occur. -/
def shOK (p : QPoly) : Bool :=
  p.all fun t => decide (t.1 = [t.1.getD 0 0, t.1.getD 1 0] ++ List.replicate 34 0)

/-- The small polynomials of a fibre. -/
def S0W (c : CP) (f : Fib) : List QPoly :=
  [sh (specF f c.E0), sh (specF f c.F2), sh (specF f c.F3)]

/-- The units of a fibre. -/
def U0W (c : CP) (f : Fib) : List QPoly := [vX, add vX one, vY, add vY one, sh (specF f c.D)]

/-- The binary cubic discriminant. -/
def disc3 (c3 c2 c1 c0 : ZMod 7) : ZMod 7 :=
  c2 * c2 * c1 * c1 - 4 * c3 * c1 ^ 3 - 4 * c2 ^ 3 * c0 - 27 * c3 * c3 * c0 * c0 +
    18 * c3 * c2 * c1 * c0

/-- `b E(A) ≠ 0`: the regular matrix residues of Section 22.1. -/
def regular (a b d : ZMod 7) : Bool :=
  decide (b * (a - 1) * (d - 1) * (a * d - b * b - a) * (a * d - b * b - d) *
    (a * d - b * b - a - d + 1) *
    disc3 (d * (d - 1)) (b * (b + 2 * d - 1)) (b * (2 * a - 1 + b)) (a * (a - 1)) ≠ 0)

/-! ## Arithmetic for the builder (not trusted) -/

/-- The residue of an integer, in `{0, …, 6}`. -/
def r7 (z : ℤ) : ℕ := (z % 7).toNat

/-- The residue of a `7`-integral rational, in `{0, …, 6}`. -/
def q7 (c : ℚ) : ℕ := (r7 c.num * ((c.den % 7) ^ 5 % 7)) % 7

/-- Reduce the coefficients modulo `7`. -/
def red7 (p : QPoly) : QPoly :=
  p.filterMap fun t => if q7 t.2 = 0 then none else some (t.1, (q7 t.2 : ℚ))

/-- The coefficient list in the variable `i` (the other variables are assumed absent). -/
def toFP (i : ℕ) (p : QPoly) : FP :=
  (List.range (maxExp i p + 1)).map fun k =>
    p.foldl (fun acc t => if t.1.getD i 0 = k then acc + ((q7 t.2 : ℕ) : ZMod 7) else acc)
      (0 : ZMod 7)

/-- The monomial `xᵢᵏ`. -/
def monAt (i k : ℕ) : Mon := (List.range nvB).map fun j => if j = i then k else 0

/-- The polynomial in the variable `i` with the given coefficient list. -/
def ofFP (i : ℕ) (l : FP) : QPoly :=
  normalize ((List.range l.length).filterMap fun k =>
    if (l.getD k 0).val = 0 then none else some (monAt i k, (((l.getD k 0).val : ℕ) : ℚ)))

/-- The value of a coefficient list. -/
def fev (l : FP) (x : ZMod 7) : ZMod 7 := l.foldr (fun c acc => c + x * acc) 0

/-- Divide by `u` as often as possible. -/
def stripAux (u : FP) : ℕ → FP → ℕ × FP
  | 0, g => (0, g)
  | n + 1, g =>
    if (ftrim u).length < 2 ∨ (ftrim g).length < 2 ∨ fzero (fdivmod g u).2 = false then (0, g)
    else ((stripAux u n (fdivmod g u).1).1 + 1, (stripAux u n (fdivmod g u).1).2)

def stripF (g u : FP) : ℕ × FP := stripAux u (g.length + 1) g

/-- `(n, R, G)` with `n = deg_Y F` and `Aⁿ F = G · (A Y + B) + R`, `R` free of `Y`. -/
def elimRG (F A B : QPoly) : ℕ × QPoly × QPoly :=
  let n := maxExp 1 F
  let AY := mul A vY
  let mB := neg B
  let R := F.foldl (fun acc t =>
    add acc (mul [(t.1.set 1 0, t.2)]
      (mul (pow nvB mB (t.1.getD 1 0)) (pow nvB A (n - t.1.getD 1 0))))) []
  let G := F.foldl (fun acc t =>
    add acc (mul [(t.1.set 1 0, t.2)] (mul (pow nvB A (n - t.1.getD 1 0))
      ((List.range (t.1.getD 1 0)).foldl (fun inner j =>
        add inner (mul (pow nvB AY j) (pow nvB mB (t.1.getD 1 0 - 1 - j)))) [])))) []
  (n, red7 (normalize R), red7 (normalize G))

/-- `H` with `N - N|_{x = x₁} = (x - x₁) H`, for the variable `x = x_ax`. -/
def divLin (ax x1 : ℕ) (N : QPoly) : QPoly :=
  red7 (normalize (N.flatMap fun t =>
    (List.range (t.1.getD ax 0)).map fun j =>
      (t.1.set ax j, t.2 * (x1 : ℚ) ^ (t.1.getD ax 0 - 1 - j))))

/-- The analysis of a line `x_ax = x₁`: `P F₂| + Q F₃| = c · x^{e₀} (1 + x)^{e₁} D|^{e₂}` in the
other variable `x`, if `ok`. -/
structure LineData where
  P : FP
  Q : FP
  es : List ℕ
  c : ℕ
  ok : Bool

def lineData (F2 F3 Dp : QPoly) (ax x1 : ℕ) : LineData :=
  let o := 1 - ax
  let f2 := toFP o (substVar ax (cN x1) F2)
  let f3 := toFP o (substVar ax (cN x1) F3)
  let dl := toFP o (substVar ax (cN x1) Dp)
  let r := fxgcd f2 f3
  let s0 := stripF r.1 [0, 1]
  let s1 := stripF s0.2 [1, 1]
  let s2 := stripF s1.2 dl
  let g := ftrim s2.2
  ⟨r.2.1, r.2.2, [s0.1, s1.1, s2.1], (g.getD 0 0).val, decide (g.length = 1)⟩

/-! ## The derivations -/

/-- A small step. -/
def sStep (gs : List QPoly) (c : ℕ) (es : List ℕ) (r : QPoly) (m : ℕ) : Step :=
  ⟨false, gs, c, es, [], r, m⟩

/-- A unit step. -/
def uStep (gs : List QPoly) (c : ℕ) (es : List ℕ) (q r : QPoly) : Step :=
  ⟨true, gs, c, es, q, r, 1⟩

/-- The result of the builder: the steps, the residue point if there is one, and the two flags
"curve fibre" and "no derivation found". -/
structure Built where
  steps : List Step
  pt : Option (ℕ × ℕ)
  curve : Bool
  ok : Bool

/-- With `X - x₁` the fourth small polynomial: the line `X = x₁` has no point. -/
def vertFinal (F2 F3 Dp : QPoly) (x1 : ℕ) : Option Step :=
  if x1 = 0 then some (sStep [[], [], [], one] 1 [1, 0, 0, 0, 0] one 1)
  else if x1 = 6 then some (sStep [[], [], [], one] 1 [0, 1, 0, 0, 0] one 1)
  else
    let ld := lineData F2 F3 Dp 0 x1
    if ld.ok then
      let Pb := ofFP 1 ld.P
      let Qb := ofFP 1 ld.Q
      let Uu := mul (mul (pow nvB vY (ld.es.getD 0 0)) (pow nvB (add vY one) (ld.es.getD 1 0)))
        (pow nvB Dp (ld.es.getD 2 0))
      let M := divLin 0 x1 (sub (add (mul Pb F2) (mul Qb F3)) (smul (ld.c : ℚ) Uu))
      some (sStep [[], Pb, Qb, neg M] ld.c
        [0, 0, ld.es.getD 0 0, ld.es.getD 1 0, ld.es.getD 2 0] one 1)
    else none

/-- Finish with the line `X = x₁`, after the steps `pre` that made `X - x₁` small. -/
def withVert (pre : List Step) (F2 F3 Dp : QPoly) (x1 : ℕ) : Built :=
  match vertFinal F2 F3 Dp x1 with
  | some st => ⟨pre ++ [st], none, false, true⟩
  | none => ⟨[], none, false, false⟩

/-- The end of the generic case: from `g = P R₂ + Q R₃`, with the factors of the units removed. -/
def genEnd (pre : List Step) (P Q : FP) (es : List ℕ) (g : FP) (al0 al1 be0 be1 : ZMod 7) :
    Built :=
  let g' := ftrim g
  let Pq := ofFP 0 P
  let Qq := ofFP 0 Q
  if g'.length = 1 then
    ⟨pre ++ [sStep [[], [], [], Pq, Qq] (g'.getD 0 0).val es one 1], none, false, true⟩
  else
    let m := g'.length - 1
    let c := flead g'
    let x0 : ℕ := ((List.range 7).filter fun (x : ℕ) => decide (fev g' (x : ZMod 7) = 0)).headD 0
    if feq g' (fsmul c (fpow [-(x0 : ZMod 7), 1] m)) then
      let y0 := (-(be0 + be1 * (x0 : ZMod 7)) * finv (al0 + al1 * (x0 : ZMod 7))).val
      let K := be1 + (y0 : ZMod 7) * al1
      ⟨pre ++ [sStep [[], [], [], Pq, Qq] c.val es (linVar nvB 0 x0) m,
          sStep [one, [], [], [], [], zv (-K)] 1 [0, 0, 0, 0, 0, 1] (linVar nvB 1 y0) 1],
        some (x0, y0), false, true⟩
    else ⟨[], none, false, false⟩

/-- The generic case `gcd(A, B) = 1`, with `s A + t B = 1`. -/
def genBuild (f : Fib) (F2 F3 : QPoly) (al0 al1 be0 be1 s t : ZMod 7) : Built :=
  let A : FP := [al0, al1]
  let B : FP := [be0, be1]
  let Aq := ofFP 0 A
  let Bq := ofFP 0 B
  let W := sub (zv s) (mul (zv t) vY)
  let u1 := uStep [zv (-t)] 1 [] W Aq
  if fzero B then ⟨[u1, sStep [one] 1 [0, 0, 1, 0, 0, 1] one 1], none, false, true⟩
  else
    let u2 := uStep [one] 6 [0, 0, 1, 0, 0, 1] one Bq
    let AmB := fsub A B
    if fzero AmB then ⟨[u1, u2, sStep [one] 1 [0, 0, 0, 1, 0, 1] one 1], none, false, true⟩
    else
      let u3 := uStep [zv (-1)] 1 [0, 0, 0, 1, 0, 1] one (ofFP 0 AmB)
      let aX := add (cN f.a) vX
      let Dt := fsub (fmul [(f.a : ZMod 7), 1] (fsub (fsmul (f.d : ZMod 7) A) B))
        (fsmul ((f.b : ZMod 7) * (f.b : ZMod 7)) A)
      if fzero Dt then
        ⟨[u1, u2, u3, sStep [aX] 1 [0, 0, 0, 0, 1, 1] one 1], none, false, true⟩
      else
        let u4 := uStep [neg aX] 1 [0, 0, 0, 0, 1, 1] one (ofFP 0 Dt)
        let e2 := elimRG F2 Aq Bq
        let e3 := elimRG F3 Aq Bq
        let s1 := sStep [neg e2.2.2, pow nvB Aq e2.1] 1 [] e2.2.1 1
        let s2 := sStep [neg e3.2.2, [], pow nvB Aq e3.1] 1 [] e3.2.1 1
        let r2 := toFP 0 e2.2.1
        let r3 := toFP 0 e3.2.1
        if fzero r2 && fzero r3 then ⟨[], none, true, true⟩
        else
          let xg := fxgcd r2 r3
          let t0 := stripF xg.1 [0, 1]
          let t1 := stripF t0.2 [1, 1]
          let t2 := stripF t1.2 A
          let t3 := stripF t2.2 B
          let t4 := stripF t3.2 AmB
          let t5 := stripF t4.2 Dt
          let es := [t0.1, t1.1, 0, 0, 0, t2.1, t3.1, t4.1, t5.1]
          let pre := [u1, u2, u3, u4, s1, s2]
          -- the factors of `Dt` that still divide `g`
          let h1 := ftrim (fxgcd t5.2 Dt).1
          if h1.length < 2 then genEnd pre xg.2.1 xg.2.2 es t5.2 al0 al1 be0 be1
          else
            let h1m := fsmul (finv (flead h1)) h1
            let w1 := uStep [] 1 [0, 0, 0, 0, 0, 0, 0, 0, 1] (ofFP 0 (fdivmod Dt h1m).1) (ofFP 0 h1m)
            let t6 := stripF t5.2 h1m
            let h2 := ftrim (fxgcd t6.2 Dt).1
            if h2.length < 2 then
              genEnd (pre ++ [w1]) xg.2.1 xg.2.2 (es ++ [t6.1]) t6.2 al0 al1 be0 be1
            else
              let h2m := fsmul (finv (flead h2)) h2
              let w2 := uStep [] 1 [0, 0, 0, 0, 0, 0, 0, 0, 1] (ofFP 0 (fdivmod Dt h2m).1)
                (ofFP 0 h2m)
              let t7 := stripF t6.2 h2m
              genEnd (pre ++ [w1, w2]) xg.2.1 xg.2.2 (es ++ [t6.1, t7.1]) t7.2 al0 al1 be0 be1

/-- The derivation of a fibre, from the reduced polynomials `F₂, F₃, D` of the fibre. -/
def build (f : Fib) (F2 F3 Dp : QPoly) : Built :=
  let a : ZMod 7 := f.a
  let b : ZMod 7 := f.b
  let d : ZMod 7 := f.d
  let u : ZMod 7 := f.u
  let v : ZMod 7 := f.v
  let rho : ZMod 7 := f.rho
  let al0 := 4 * u * u - rho * a
  let al1 := -rho
  let be0 := 4 * d * u * u - b * u * v + 4 * a * v * v - rho * (a * d - b * b)
  let be1 := 4 * v * v - rho * d
  let res := al0 * be1 - al1 * be0
  if al0 = 0 ∧ al1 = 0 then
    -- `E₀ = B`
    if be1 = 0 then
      (if be0 = 0 then ⟨[], none, false, false⟩
      else ⟨[sStep [one] be0.val [] one 1], none, false, true⟩)
    else
      let x1 := (-be0 * finv be1).val
      withVert [sStep [one] be1.val [] (linVar nvB 0 x1) 1] F2 F3 Dp x1
  else if al1 = 0 then genBuild f F2 F3 al0 al1 be0 be1 (finv al0) 0
  else if res ≠ 0 then
    genBuild f F2 F3 al0 al1 be0 be1 (be1 * finv res) (-al1 * finv res)
  else
    -- two lines: `A = al1 (X - x₁)`, `B = be1 (X - x₁)`, `E₀ = al1 (X - x₁)(Y - y₁)`
    let x1 := (-al0 * finv al1).val
    let y1 := (-be1 * finv al1).val
    let L1 := linVar nvB 0 x1
    if y1 = 0 then withVert [sStep [one] al1.val [0, 0, 1, 0, 0] L1 1] F2 F3 Dp x1
    else if y1 = 6 then withVert [sStep [one] al1.val [0, 0, 0, 1, 0] L1 1] F2 F3 Dp x1
    else
      let ld := lineData F2 F3 Dp 1 y1
      if ld.ok then
        let Pb := ofFP 0 ld.P
        let Qb := ofFP 0 ld.Q
        let Uu := mul (mul (pow nvB vX (ld.es.getD 0 0)) (pow nvB (add vX one) (ld.es.getD 1 0)))
          (pow nvB Dp (ld.es.getD 2 0))
        let Mp := divLin 1 y1 (sub (add (mul Pb F2) (mul Qb F3)) (smul (ld.c : ℚ) Uu))
        let aL := mul (zv al1) L1
        withVert [sStep [neg Mp, mul aL Pb, mul aL Qb] ((al1 * (ld.c : ZMod 7)).val)
          [ld.es.getD 0 0, ld.es.getD 1 0, 0, 0, ld.es.getD 2 0] L1 1] F2 F3 Dp x1
      else ⟨[], none, false, false⟩

/-- The derivation of a fibre. -/
def buildW (c : CP) (f : Fib) : Built :=
  build f (red7 (sh (specF f c.F2))) (red7 (sh (specF f c.F3))) (red7 (sh (specF f c.D)))

/-! ## The check -/

/-- The end of a checked derivation: the constant `1`, or `X - x₀` and `Y - y₀`. -/
def endOK (pt : Option (ℕ × ℕ)) (S : List QPoly) : Bool :=
  match pt with
  | none => decide (const nvB 1 ∈ S)
  | some xy => decide (linVar nvB 0 xy.1 ∈ S) && decide (linVar nvB 1 xy.2 ∈ S)

/-- The check of a derivation `bt` against the lists `S`, `U`: it is accepted by `Deriv7.run`
and ends with the constant `1`, or with `X - x₀` and `Y - y₀` for the point `(x₀, y₀)`. -/
def fibCheckB (bt : Built) (S U : List QPoly) : Bool :=
  bt.ok && !bt.curve &&
    (match run nvB bt.steps S U with
    | none => false
    | some SU => endOK bt.pt SU.1)

/-- The derivation of a fibre from its polynomials `Q_{2,3}, Q_{3,4}, D`. -/
def buildP (F2 F3 D : QPoly) (f : Fib) : Built := build f (red7 F2) (red7 F3) (red7 D)

/-- **The check of a fibre**, from its polynomials `E₀, Q_{2,3}, Q_{3,4}, D` (in the chart
layout, with only `X` and `Y` left). -/
def fibCheckP (E0 F2 F3 D : QPoly) (f : Fib) : Bool :=
  shOK E0 && shOK F2 && shOK F3 && shOK D &&
    fibCheckB (buildP (sh F2) (sh F3) (sh D) f) [sh E0, sh F2, sh F3]
      [vX, add vX one, vY, add vY one, sh D]

/-- The check of a fibre, from the chart polynomials. -/
def fibCheckW (c : CP) (f : Fib) : Bool :=
  fibCheckP (specF f c.E0) (specF f c.F2) (specF f c.F3) (specF f c.D) f

/-- The check of a fibre, for the chart polynomials of the census. -/
def fibCheck (f : Fib) : Bool := fibCheckW cp0 f

/-! ## The census -/

/-- The eight directions `(1 : v)`, `(0 : 1)`. -/
def dirs : List (ℕ × ℕ) := [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (0, 1)]

/-- The 32 curve fibres `[a, b, d, u, v, ρ]` of Section 22.4: there `Q_{2,3}` and `Q_{3,4}`
vanish on a component of `E₀ = 0`. They are left to the normal census. -/
def curveFibs : List (List ℕ) :=
  [[0, 2, 5, 1, 1, 0], [0, 2, 6, 1, 4, 3], [0, 3, 0, 1, 1, 0], [0, 4, 2, 1, 1, 0],
   [0, 4, 4, 1, 2, 3], [0, 5, 0, 1, 1, 3], [2, 3, 5, 1, 1, 0], [2, 4, 0, 1, 1, 0],
   [2, 4, 5, 1, 5, 4], [2, 6, 4, 1, 1, 0], [3, 1, 3, 1, 1, 2], [3, 2, 5, 1, 5, 6],
   [3, 3, 6, 1, 3, 6], [3, 4, 6, 1, 1, 0], [3, 5, 5, 1, 3, 2], [3, 6, 3, 1, 1, 0],
   [4, 2, 4, 1, 1, 6], [4, 4, 0, 1, 4, 6], [4, 5, 4, 1, 1, 1], [4, 6, 2, 1, 1, 0],
   [5, 1, 5, 1, 1, 0], [5, 2, 0, 1, 1, 0], [5, 2, 3, 1, 3, 5], [5, 3, 2, 1, 1, 0],
   [5, 4, 2, 1, 3, 1], [5, 4, 6, 1, 2, 5], [5, 5, 3, 1, 5, 1], [5, 6, 5, 1, 1, 5],
   [6, 2, 0, 1, 2, 5], [6, 3, 3, 1, 5, 3], [6, 4, 3, 1, 1, 0], [6, 4, 5, 1, 4, 3]]

/-- A curve fibre. -/
def isCurve (f : Fib) : Bool := decide ([f.a, f.b, f.d, f.u, f.v, f.rho] ∈ curveFibs)

/-- The census for one matrix residue and one direction, from the polynomials specialized so
far: every `ρ` gives a curve fibre or a checked fibre. -/
def censusUV (E F2 F3 D : QPoly) (a b d u v : ℕ) : Bool :=
  (List.range 7).all fun (rho : ℕ) =>
    isCurve ⟨a, b, d, u, v, rho⟩ ||
      fibCheckP (specR rho E) (specR rho F2) (specR rho F3) (specR rho D) ⟨a, b, d, u, v, rho⟩

/-- The census for one matrix residue. -/
def censusABD (E F2 F3 D : QPoly) (a b d : ℕ) : Bool :=
  dirs.all fun (uv : ℕ × ℕ) =>
    censusUV (specUV uv.1 uv.2 E) (specUV uv.1 uv.2 F2) (specUV uv.1 uv.2 F3)
      (specUV uv.1 uv.2 D) a b d uv.1 uv.2

/-- The census for the regular matrix residues with first entry `a`. -/
def censusA (c : CP) (a : ℕ) : Bool :=
  (List.range 7).all fun (b : ℕ) => (List.range 7).all fun (d : ℕ) =>
    !regular (a : ZMod 7) (b : ZMod 7) (d : ZMod 7) ||
      censusABD (specABD a b d c.E0) (specABD a b d c.F2) (specABD a b d c.F3)
        (specABD a b d c.D) a b d

/-- **The leading census**: all 5600 fibres. -/
def censusAll : Bool := (List.range 7).all fun (a : ℕ) => censusA cp0 a

/-! ## Checks on the chart polynomials

They are used in `Cen22.lean` to pass from the universal variables to the chart. -/

/-- The list `L` substitutes distinct variables of `[lo, n)` by polynomials without variables of
`[lo, n)`. -/
def subsChk (lo n : ℕ) (L : List (ℕ × QPoly)) : Bool :=
  (L.all fun is => decide (lo ≤ is.1 ∧ is.1 < n) &&
    is.2.all fun t => (List.range (n - lo)).all fun k => decide (t.1.getD (k + lo) 0 = 0)) &&
  decide ((L.map Prod.fst).Nodup)

/-- The monomials have length `30` and do not involve the variables `0, 1`. -/
def midChk (p : QPoly) : Bool :=
  p.all fun t => decide (t.1.length = 30) && decide (t.1.getD 0 0 = 0) && decide (t.1.getD 1 0 = 0)

/-- `topⱼ = 𝔇^{j+1} · lowerD (j + 1) topⱼ` for `j = 1, 2, 3`. -/
def lowChk : Bool :=
  [1, 2, 3].all fun j =>
    decide (normalize (sub (get tops j)
      (mul (pow 30 (var 30 2) (j + 1)) (lowerD (j + 1) (get tops j)))) = [])

/-- All checks on the chart polynomials. -/
def chartChk : Bool :=
  subsChk 2 30 subsC && lowChk &&
    ([1, 2, 3].all fun j => midChk (lowerD (j + 1) (get tops j))) &&
    intOK cE0 && intOK cF2 && intOK cF3 && intOK Dch && intOK cQ1

/-! ## Inspection -/

/-- The index of the first step that is rejected (`99` if none is). -/
def failIdx : List Step → List QPoly → List QPoly → ℕ → ℕ
  | [], _, _, _ => 99
  | st :: sts, S, U, n =>
    if stepOK nvB S U st then
      (if st.isUnit then failIdx sts S (U ++ [st.r]) (n + 1) else failIdx sts (S ++ [st.r]) U (n + 1))
    else n

/-- The status of a fibre: `0` no point, `1` one point, `2` curve fibre, `3` no derivation
found, `4` derivation rejected, `5` wrong end, `6` a parameter is left after specialization. -/
def fibStatus (c : CP) (f : Fib) : ℕ :=
  let bt := buildW c f
  if (shOK (specF f c.E0) && shOK (specF f c.F2) && shOK (specF f c.F3) &&
      shOK (specF f c.D)) = false then 6
  else if bt.ok = false then 3
  else if bt.curve then 2
  else
    (match run nvB bt.steps (S0W c f) (U0W c f) with
    | none => 4
    | some SU => if endOK bt.pt SU.1 then (if bt.pt.isSome then 1 else 0) else 5)

/-- The fibres with regular matrix residue and first entry `a`. -/
def fibsOf (a : ℕ) : List Fib :=
  (List.range 7).flatMap fun (b : ℕ) => (List.range 7).flatMap fun (d : ℕ) =>
    if regular (a : ZMod 7) (b : ZMod 7) (d : ZMod 7) then
      (((List.range 7).map fun (v : ℕ) => ((1 : ℕ), v)) ++ [((0 : ℕ), (1 : ℕ))]).flatMap
        fun (uv : ℕ × ℕ) => (List.range 7).map fun (rho : ℕ) => (⟨a, b, d, uv.1, uv.2, rho⟩ : Fib)
    else []

/-- The numbers of fibres of each status `0, …, 6`, and the first fibres of status `≥ 3`, each
as `[status, first rejected step, number of steps, a, b, d, u, v, ρ]`. -/
def statsOf (c : CP) (fs : List Fib) : List ℕ × List (List ℕ) :=
  let sts := fs.map fun f => (fibStatus c f, f)
  let counts := (List.range 7).map fun k => (sts.filter fun x => decide (x.1 = k)).length
  let bad := ((sts.filter fun x => decide (3 ≤ x.1)).take 12).map fun x =>
    [x.1, failIdx (buildW c x.2).steps (S0W c x.2) (U0W c x.2) 0, (buildW c x.2).steps.length,
      x.2.a, x.2.b, x.2.d, x.2.u, x.2.v, x.2.rho]
  (counts, bad)

end Cen22

end NahmDR
