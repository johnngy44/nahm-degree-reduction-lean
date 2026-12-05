import NahmDR.Trunc22
import NahmDR.Cen22Defs
import NahmDR.UnivProdDefs

/-!
# The normal census of Lemma 22.3: the families, the equations and the derivations

"Classification of symmetric rank-two modular Nahm sums" (arXiv:2611.12868), Sections 22.4 and
22.5. On the 32 curve fibres of the leading census the leading equations do not determine the
residue point. Each of these fibres lies on one of three exact families (sum, product, dual
sum), on which the top shift parts of `Ψ₁ - ρD³/θ², Ψ₂, …, Ψ₅` vanish identically along a curve
`Y = Y_c(X)`. The paper expands the five equations to first order around the family.

## Coordinates

The shifts are normalized by `θ = 1/B`, so the direction is `(1 : v)`. A family has two free
parameters `a, f`, and the actual parameters are

| family | curve | parameters |
|---|---|---|
| sum (`f = b`) | `X = T`, `Y_c = -1 - T` | `d = 1 + 2f - a + n₁`, `v = 1 + n₂`, `ρ = n₃` |
| product (`f = v`) | `X = T`, `Y_c = W` | `b = 1 + af + n₁`, `d = af² + n₂`, `2aρ = 1 + n₃` |
| dual sum (`f = v`) | `X = T - 1`, `Y_c = W - 1` | `b = f(a - 1) - 1 + n₁`, `d = 1 + f²(a - 1) + n₂`, `2(a - 1)ρ = 1 + n₃` |

with `W = 1/T`, `n₄ = θ`, and `Y = Y_c + Ω`. The *normal coordinates* `n₁, …, n₄` and the
transverse coordinate `Ω` are small. The equations are

  `E₁ = c₁ (top₁ + θ sub₁) - (c₁ρ) 𝔇³`,   `Eⱼ = topⱼ + θ subⱼ` (`j = 2, …, 5`),

with `c₁ = 1, 2a, 2(a - 1)`; by `Lead5.psi_expand5` they are `O(θ²)` at a place.

## What is computed

* `eqT F j`: `topⱼ + θ subⱼ` in the chart of the family `F`, to first order. The chart has
  `T = x₀`, `W = x₁`, `a = x₃₀`, `f = x₃₁`, `Ω = x₃₂`, `n₁, n₂, n₃ = x₃₃, x₃₄, x₃₅`; the
  universal variables keep the places `2, …, 29` until they are substituted, and `n₄ = θ` is
  then put at `x₂₉`. The polynomial `topⱼ` is carried through the substitutions as a pair
  (order `0`, order `1`) in `Ω, n₁, n₂, n₃` (`Trunc22.substAllJ`); for `subⱼ`, which is
  multiplied by `θ`, the parts of order `0` of the substitutions are enough (`Trunc22.subs0`).
  The substitutions are made in the order `q₁₀, …, q₀, p₁₀, …, p₀, C, B, s₂₂, s₁₂, s₁₁, 𝔇`,
  which keeps the intermediate polynomials small.
* `toRW`: truncate to first order in `Ω, n₁, …, n₄`, move `W` to `x₂₆` and cancel `T W = 1`
  (`Univ.cancelXW`). On the family the constant term is then `0`.
* `toG`: substitute `Ω = λ ω`, `nᵢ = λ νᵢ` (`λ = x₂`, `ω = x₁`, `νᵢ = x₃, …, x₆`) and divide by
  `λ`. The result `Gⱼ` is linear in `ω, ν₁, …, ν₄`, and `‖Gⱼ‖ ≤ ‖λ‖` at a place.
* For a fibre (residues of `a, f`) and a direction (residues of `ν`) the `Gⱼ` become
  polynomials in `T, ω` over `𝔽₇` after clearing `W`; `buildN` writes a derivation in the
  format of `Deriv7.lean` from the small polynomials `[G₁, …, G₅]` and the units
  `[T, 1 ± T, D]`: eliminate `ω` with `G₁`, take the gcd, remove the unit factors. It ends with
  the constant `1` or with `T - t₀`. `buildN` is not trusted: only `chkB` enters the proofs. It
  follows `tools/norm22/normal3.py`.
* `phaseChk`: the coefficient of `ω` in `G₁` is a product of units. This gives `‖Ω‖ ≤ max ‖nᵢ‖`.
* `famAll`: the generic checks of a family and the census of all its fibres, 400 directions
  each, in one pass (the expansion of the equations is computed once).
-/

namespace NahmDR

namespace Norm22

open Calc QPoly Univ Deriv7 FPoly Top5 Cen22 Trunc22

/-! ## The chart of a family -/

/-- `T`. -/
def yT : QPoly := xC 0

/-- `W = 1/T` (before it is moved to `x₂₆`). -/
def yW : QPoly := xC 1

/-- `a`. -/
def yA : QPoly := xC 30

/-- The second free parameter `f`. -/
def yF : QPoly := xC 31

/-- The transverse coordinate `Ω = Y - Y_c`. -/
def yO : QPoly := xC 32

/-- The normal coordinate `n₁`. -/
def y1 : QPoly := xC 33

/-- The normal coordinate `n₂`. -/
def y2 : QPoly := xC 34

/-- The normal coordinate `n₃`. -/
def y3 : QPoly := xC 35

/-- The normal coordinate `n₄ = θ`. -/
def y4 : QPoly := xC 29

/-- A family: `X`, the curve `Y_c`, the parameters `b, d, v`, the multiplier `c₁` and `c₁ρ`, as
polynomials of the chart. -/
structure FamData where
  X : QPoly
  Yc : QPoly
  b : QPoly
  d : QPoly
  v : QPoly
  c1 : QPoly
  rho : QPoly

/-- The sum family. -/
def famSum : FamData :=
  ⟨yT, sub (neg (cC 1)) yT, yF, add (sub (add (cC 1) (smul 2 yF)) yA) y1, add (cC 1) y2, cC 1,
    y3⟩

/-- The product family. -/
def famProd : FamData :=
  ⟨yT, yW, add (add (cC 1) (mul yA yF)) y1, add (mul yA (mul yF yF)) y2, yF, smul 2 yA,
    add (cC 1) y3⟩

/-- The dual-sum family. -/
def famDual : FamData :=
  ⟨sub yT (cC 1), sub yW (cC 1), add (sub (mul yF (sub yA (cC 1))) (cC 1)) y1,
    add (add (cC 1) (mul (mul yF yF) (sub yA (cC 1)))) y2, yF, smul 2 (sub yA (cC 1)),
    add (cC 1) y3⟩

/-- `Y = Y_c + Ω`. -/
def famY (F : FamData) : QPoly := add F.Yc yO

/-- `s₁₁ = d + Y`. -/
def famS11 (F : FamData) : QPoly := add F.d (famY F)

/-- `s₂₂ = a + X`. -/
def famS22 (F : FamData) : QPoly := add yA F.X

/-- `D = (a + X)(d + Y) - b²`. -/
def famD (F : FamData) : QPoly := sub (mul (famS22 F) (famS11 F)) (mul F.b F.b)

/-- The universal variables in the chart of the family; the shifts are `(1, v)`. The order
matters for the cost only: `𝔇` comes last. -/
def subsN (F : FamData) : List (ℕ × QPoly) :=
  ((List.range 11).reverse.map fun k => (19 + k, evalPQ nvC k (famY F))) ++
    ((List.range 11).reverse.map fun k => (8 + k, evalPQ nvC k F.X)) ++
    [(7, F.v), (6, cC 1), (5, famS22 F), (4, neg F.b), (3, famS11 F), (2, famD F)]

/-- The small variables of the chart: `Ω, n₁, n₂, n₃`. -/
def L1 : List ℕ := [32, 33, 34, 35]

/-- The small variables, with `n₄ = θ`. -/
def L2 : List ℕ := [29, 32, 33, 34, 35]

/-- `topⱼ` in the chart, as a pair (order `0`, order `1`), with the flag of the chain. -/
def topJ (F : FamData) (j : ℕ) : (QPoly × QPoly) × Bool :=
  substAllJ L1 (subsN F) (padC (get tops j), [])

/-- `subⱼ` in the chart, to order `0`. -/
def sub0 (F : FamData) (j : ℕ) : QPoly := substAll (subs0 L1 (subsN F)) (padC (get subs j))

/-- `topⱼ + θ subⱼ` in the chart, to first order, with a flag: the coefficients of `topⱼ` and
`subⱼ` are `7`-integral and the chain is accepted. -/
def eqT (F : FamData) (j : ℕ) : QPoly × Bool :=
  let t := topJ F j
  (add (add t.1.1 t.1.2) (mul y4 (sub0 F j)),
    intOK (padC (get tops j)) && intOK (padC (get subs j)) && t.2)

/-- `E₁ = c₁ (top₁ + θ sub₁) - (c₁ρ) 𝔇³` from `top₁ + θ sub₁`, before the last truncation. -/
def eq1Of (F : FamData) (e : QPoly) : QPoly :=
  sub (mul F.c1 e) (mul F.rho (pow nvC (famD F) 3))

/-- `E₁`, before the last truncation. -/
def eq1 (F : FamData) : QPoly := eq1Of F (eqT F 1).1

/-- `Eⱼ = topⱼ + θ subⱼ`, before the last truncation. -/
def eqJ (F : FamData) (j : ℕ) : QPoly := (eqT F j).1

/-! ## Dividing by the scale -/

/-- Truncate to first order, move `W` to `x₂₆`, cancel `T W = 1`. -/
def toRW (e : QPoly) : QPoly := cancelXW (substVar 1 (xC 26) (truncL L2 e))

/-- `Ω = λ ω`, `nᵢ = λ νᵢ`. -/
def subsPi : List (ℕ × QPoly) :=
  [(32, mul (xC 2) (xC 1)), (33, mul (xC 2) (xC 3)), (34, mul (xC 2) (xC 4)),
    (35, mul (xC 2) (xC 5)), (29, mul (xC 2) (xC 6))]

/-- The equation in the scaled coordinates. -/
def toRpi (e : QPoly) : QPoly := substAll subsPi (toRW e)

/-- The equation divided by the scale `λ`. -/
def toG (e : QPoly) : QPoly := lowerD 1 (toRpi e)

/-- Only the variables of the list occur. -/
def varsOK (vs : List ℕ) (p : QPoly) : Bool :=
  p.all fun t => (List.range t.1.length).all fun k => decide (t.1.getD k 0 = 0) || vs.contains k

/-- The variables of `toRW`. -/
def vsRW : List ℕ := [0, 26, 29, 30, 31, 32, 33, 34, 35]

/-- The equation divided by the scale, and the checks on it: `7`-integral, the right variables,
divisible by the scale. The first component is `toG e`. -/
def postG (e : QPoly) : QPoly × Bool :=
  let RW := cancelXW (substVar 1 (xC 26) (truncL L2 e))
  let Rp := substAll subsPi RW
  let G := lowerD 1 Rp
  (G, intOK e && varsOK vsRW RW && decide (normalize (sub Rp (mul (xC 2) G)) = []) && intOK G)

/-- The substitution polynomials are `7`-integral. -/
def subsInt (L : List (ℕ × QPoly)) : Bool := L.all fun is => intOK is.2

/-- The checks on the substitutions and the multipliers of a family. -/
def baseF (F : FamData) : Bool :=
  subsChk 2 30 (subsN F) && subsInt (subsN F) && intOK F.c1 && intOK F.rho && intOK (famD F)

/-- The checks that do not depend on the family. -/
def baseChk : Bool :=
  ([1, 2, 3, 4, 5].all fun j => midChk (get tops j) && midChk (get subs j)) &&
    subsChk 29 36 subsPi

/-- Five polynomials. -/
structure G5 where
  g1 : QPoly
  g2 : QPoly
  g3 : QPoly
  g4 : QPoly
  g5 : QPoly

/-- Apply `f` to the five polynomials. -/
def G5.map (f : QPoly → QPoly) (G : G5) : G5 := ⟨f G.g1, f G.g2, f G.g3, f G.g4, f G.g5⟩

/-- The five equations of a family, divided by the scale. -/
def famG (F : FamData) : G5 :=
  ⟨(postG (eq1 F)).1, (postG (eqJ F 2)).1, (postG (eqJ F 3)).1, (postG (eqJ F 4)).1,
    (postG (eqJ F 5)).1⟩

/-- **All generic checks of a family.** -/
def famChk (F : FamData) : Bool :=
  baseF F &&
    ((eqT F 1).2 && (eqT F 2).2 && (eqT F 3).2 && (eqT F 4).2 && (eqT F 5).2) &&
    ((postG (eq1 F)).2 && (postG (eqJ F 2)).2 && (postG (eqJ F 3)).2 && (postG (eqJ F 4)).2 &&
      (postG (eqJ F 5)).2)

/-- `D` on the family: the small variables are `0`, and `W` is at `x₂₆`. -/
def famDc (F : FamData) : QPoly :=
  substVar 1 (xC 26) (substAll [(32, cC 0), (33, cC 0), (34, cC 0), (35, cC 0)] (famD F))

/-! ## Fibres and directions -/

/-- The residues of `a, f`. -/
def specAF (a f : ℕ) (p : QPoly) : QPoly := substAll [(30, cC a), (31, cC f)] p

/-- Multiply by `Tᵏ`, where `k` is the largest exponent of `W` (the variable `26`), and cancel
`T W = 1`: no `W` is left. -/
def clearW (p : QPoly) : QPoly := cancelXW (mul (pow nvC (xC 0) (maxExp 26 p)) p)

/-- Substitute the constant `x` for the variable `i`. -/
def sv (i x : ℕ) (p : QPoly) : QPoly := substVar i (cC x) p

/-- `ω = 1`, `ν = 0`: the coefficient of `ω`. -/
def specOne (p : QPoly) : QPoly := sv 6 0 (sv 5 0 (sv 4 0 (sv 3 0 (sv 1 1 p))))

/-- The terms with exponent `e` of `ω`. -/
def partW (e : ℕ) (p : QPoly) : QPoly := p.filter fun t => t.1.getD 1 0 == e

/-- The second unit: `1 + X`, which is `1 + T`, or `T` shifted for the dual sum (`X = T - 1`). -/
def unit1 (dual : Bool) : QPoly := if dual then sub Cen22.vX one else add Cen22.vX one

/-- The same as a coefficient list. -/
def unit1F (dual : Bool) : FP := if dual then [6, 1] else [1, 1]

/-! ## The derivations (not trusted) -/

/-- The result of the builder: the steps, the residue `t₀` of `T` if there is one, and a flag
"derivation found". -/
structure BuiltN where
  steps : List Step
  pt : Option ℕ
  ok : Bool

/-- The cofactor list with `x` at the place `k`. -/
def atIdx (k : ℕ) (x : QPoly) : List QPoly := List.replicate k [] ++ [x]

/-- Remove from the small polynomial `g` (at the place `gi`) its common factors with
`bad = u₀u₁u₂`: each `h = gcd(g, bad)` is a new unit (`(bad/h) · h = u₀u₁u₂`), and
`g = h^e g'`. The state is `(g, gi, nS, nU, steps)`. -/
def stripLoop (bad : FP) : ℕ → FP → ℕ → ℕ → ℕ → List Step → FP × ℕ × ℕ × ℕ × List Step
  | 0, g, gi, nS, nU, st => (g, gi, nS, nU, st)
  | n + 1, g, gi, nS, nU, st =>
    let h := ftrim (fxgcd g bad).1
    if h.length < 2 then (g, gi, nS, nU, st)
    else
      let hm := fsmul (finv (flead h)) h
      let sg := stripF g hm
      stripLoop bad n sg.2 nS (nS + 1) (nU + 1)
        (st ++ [uStep [] 1 [1, 1, 1] (ofFP 0 (fdivmod bad hm).1) (ofFP 0 hm),
          sStep (atIdx gi one) 1 (List.replicate nU 0 ++ [sg.1]) (ofFP 0 sg.2) 1])

/-- The cofactor list with `x` at the place `i` and `y` at the place `k`. -/
def atIdx2 (i : ℕ) (x : QPoly) (k : ℕ) (y : QPoly) : List QPoly :=
  (List.range (max i k + 1)).map fun (n : ℕ) => if n = i then x else if n = k then y else []

/-- One step of the gcd chain: the current gcd with its place, the next polynomial `P` at the
place `pi`, the number `nS` of small polynomials so far. The place of the current gcd can be
before or after `pi`. -/
def gcdStep (cur : Option (FP × ℕ)) (P : FP) (pi nS : ℕ) : Option (FP × ℕ) × List Step × ℕ :=
  if fzero P then (cur, [], nS)
  else
    match cur with
    | none => (some (P, pi), [], nS)
    | some gc =>
      let x := fxgcd gc.1 P
      (some (x.1, nS),
        [sStep (atIdx2 gc.2 (ofFP 0 x.2.1) pi (ofFP 0 x.2.2)) 1 [] (ofFP 0 x.1) 1], nS + 1)

/-- The derivation from `Gⱼ = gⱼ ω + hⱼ` (`j = 1, …, 5`, coefficient lists in `T`) and the
product `bad` of the three units. -/
def buildN (bad g1 h1 g2 h2 g3 h3 g4 h4 g5 h5 : FP) : BuiltN :=
  let P2 := fsub (fmul g1 h2) (fmul g2 h1)
  let P3 := fsub (fmul g1 h3) (fmul g3 h1)
  let P4 := fsub (fmul g1 h4) (fmul g4 h1)
  let P5 := fsub (fmul g1 h5) (fmul g5 h1)
  let G1q := ofFP 0 g1
  let pre := [sStep [neg (ofFP 0 g2), G1q] 1 [] (ofFP 0 P2) 1,
    sStep [neg (ofFP 0 g3), [], G1q] 1 [] (ofFP 0 P3) 1,
    sStep [neg (ofFP 0 g4), [], [], G1q] 1 [] (ofFP 0 P4) 1,
    sStep [neg (ofFP 0 g5), [], [], [], G1q] 1 [] (ofFP 0 P5) 1]
  let c2 := gcdStep none P2 5 9
  let c3 := gcdStep c2.1 P3 6 c2.2.2
  let c4 := gcdStep c3.1 P4 7 c3.2.2
  let c5 := gcdStep c4.1 P5 8 c4.2.2
  match c5.1 with
  | none => ⟨[], none, false⟩
  | some gc =>
    let sl := stripLoop bad 40 gc.1 gc.2 c5.2.2 3 (pre ++ c2.2.1 ++ c3.2.1 ++ c4.2.1 ++ c5.2.1)
    let g' := ftrim sl.1
    if g'.length = 1 then
      ⟨sl.2.2.2.2 ++ [sStep (atIdx sl.2.1 one) (g'.getD 0 0).val [] one 1], none, true⟩
    else
      let m := g'.length - 1
      let c := flead g'
      let x0 : ℕ :=
        ((List.range 7).filter fun (x : ℕ) => decide (fev g' (x : ZMod 7) = 0)).headD 0
      if feq g' (fsmul c (fpow [-(x0 : ZMod 7), 1] m)) then
        ⟨sl.2.2.2.2 ++ [sStep (atIdx sl.2.1 one) c.val [] (linVar nvB 0 x0) m], some x0, true⟩
      else ⟨[], none, false⟩

/-- The derivation of "`A` is a product of units": remove the unit factors, a constant is left. -/
def buildA (bad A : FP) : List Step × Bool :=
  let sl := stripLoop bad 40 A 0 1 3 []
  let g' := ftrim sl.1
  if g'.length = 1 then
    (sl.2.2.2.2 ++ [sStep (atIdx sl.2.1 one) (g'.getD 0 0).val [] one 1], true)
  else ([], false)

/-- The product `T · u₁ · D` of the three units, as a coefficient list. -/
def badOf (dual : Bool) (Du : QPoly) : FP := fmul (fmul [0, 1] (unit1F dual)) (toFP 0 Du)

/-- The derivation of a direction, from the five polynomials and `D` (in `T, ω`). -/
def buildD (dual : Bool) (G : G5) (Du : QPoly) : BuiltN :=
  buildN (badOf dual Du) (toFP 0 (partW 1 G.g1)) (toFP 0 (partW 0 G.g1))
    (toFP 0 (partW 1 G.g2)) (toFP 0 (partW 0 G.g2)) (toFP 0 (partW 1 G.g3))
    (toFP 0 (partW 0 G.g3)) (toFP 0 (partW 1 G.g4)) (toFP 0 (partW 0 G.g4))
    (toFP 0 (partW 1 G.g5)) (toFP 0 (partW 0 G.g5))

/-! ## The checks -/

/-- The end of a checked derivation: the constant `1`, or `T - t₀`. -/
def endN (pt : Option ℕ) (S : List QPoly) : Bool :=
  match pt with
  | none => decide (const nvB 1 ∈ S)
  | some t0 => decide (linVar nvB 0 t0 ∈ S)

/-- The check of a derivation `bt` against the lists `S`, `U`. -/
def chkB (bt : BuiltN) (S U : List QPoly) : Bool :=
  bt.ok &&
    (match run nvB bt.steps S U with
    | none => false
    | some SU => endN bt.pt SU.1)

/-- **The check of a direction**, from the five polynomials and `D` in the chart layout, with
only `T` and `ω` left. -/
def dirChkP (dual : Bool) (G : G5) (Du : QPoly) : Bool :=
  shOK G.g1 && shOK G.g2 && shOK G.g3 && shOK G.g4 && shOK G.g5 && shOK Du &&
    chkB (buildD dual (G.map sh) (sh Du)) [sh G.g1, sh G.g2, sh G.g3, sh G.g4, sh G.g5]
      [Cen22.vX, unit1 dual, sh Du]

/-- **The coefficient of `ω` in the first equation is a product of units.** -/
def phaseChk (dual : Bool) (A Du : QPoly) : Bool :=
  shOK A && shOK Du &&
    (match run nvB (buildA (badOf dual (sh Du)) (toFP 0 (sh A))).1 [sh A]
        [Cen22.vX, unit1 dual, sh Du] with
    | none => false
    | some SU => decide (const nvB 1 ∈ SU.1))

/-- The directions `(1, a, b, c)`. -/
def dirs1 (dual : Bool) (G : G5) (Du : QPoly) : Bool :=
  let A := G.map (sv 3 1)
  (List.range 7).all fun (a : ℕ) =>
    let B := A.map (sv 4 a)
    (List.range 7).all fun (b : ℕ) =>
      let C := B.map (sv 5 b)
      (List.range 7).all fun (c : ℕ) => dirChkP dual (C.map (sv 6 c)) Du

/-- The directions `(0, 1, b, c)`. -/
def dirs2 (dual : Bool) (G : G5) (Du : QPoly) : Bool :=
  let B := (G.map (sv 3 0)).map (sv 4 1)
  (List.range 7).all fun (b : ℕ) =>
    let C := B.map (sv 5 b)
    (List.range 7).all fun (c : ℕ) => dirChkP dual (C.map (sv 6 c)) Du

/-- The directions `(0, 0, 1, c)`. -/
def dirs3 (dual : Bool) (G : G5) (Du : QPoly) : Bool :=
  let C := ((G.map (sv 3 0)).map (sv 4 0)).map (sv 5 1)
  (List.range 7).all fun (c : ℕ) => dirChkP dual (C.map (sv 6 c)) Du

/-- The direction `(0, 0, 0, 1)`. -/
def dirs4 (dual : Bool) (G : G5) (Du : QPoly) : Bool :=
  dirChkP dual ((((G.map (sv 3 0)).map (sv 4 0)).map (sv 5 0)).map (sv 6 1)) Du

/-- The polynomials of a fibre: the residues of `a, f`, and no `W`. -/
def fibG (G : G5) (a f : ℕ) : G5 := G.map fun p => clearW (specAF a f p)

/-- **The check of a fibre**: the unit coefficient, and the 400 directions. -/
def fibChkN (dual : Bool) (G : G5) (Dc : QPoly) (a f : ℕ) : Bool :=
  let Gf := fibG G a f
  let Du := clearW (specAF a f Dc)
  phaseChk dual (specOne Gf.g1) Du && dirs1 dual Gf Du && dirs2 dual Gf Du &&
    dirs3 dual Gf Du && dirs4 dual Gf Du

/-- The census of a list of fibres, from the five equations and `D`. -/
def censusG (dual : Bool) (G : G5) (Dc : QPoly) (fibs : List (ℕ × ℕ)) : Bool :=
  fibs.all fun (af : ℕ × ℕ) => fibChkN dual G Dc af.1 af.2

/-- **The normal census of a family**: all its fibres. -/
def censusFam (dual : Bool) (F : FamData) (fibs : List (ℕ × ℕ)) : Bool :=
  censusG dual (famG F) (famDc F) fibs

/-- **The generic checks and the census of a family, in one pass.** It is
`famChk F && censusFam dual F fibs`, with the expansion of the equations computed once. -/
def famAll (dual : Bool) (F : FamData) (fibs : List (ℕ × ℕ)) : Bool :=
  let e1 := eqT F 1
  let e2 := eqT F 2
  let e3 := eqT F 3
  let e4 := eqT F 4
  let e5 := eqT F 5
  let P1 := postG (eq1Of F e1.1)
  let P2 := postG e2.1
  let P3 := postG e3.1
  let P4 := postG e4.1
  let P5 := postG e5.1
  baseF F && (e1.2 && e2.2 && e3.2 && e4.2 && e5.2) &&
    (P1.2 && P2.2 && P3.2 && P4.2 && P5.2) &&
    censusG dual ⟨P1.1, P2.1, P3.1, P4.1, P5.1⟩ (famDc F) fibs

/-- The 13 curve fibres of the sum family, as residues of `(a, b)`. -/
def sumFibs : List (ℕ × ℕ) :=
  [(0, 2), (0, 3), (0, 4), (2, 3), (2, 4), (2, 6), (3, 4), (3, 6), (4, 6), (5, 1), (5, 2),
    (5, 3), (6, 4)]

/-- The 8 curve fibres of the product family, as residues of `(a, v)`. -/
def prodFibs : List (ℕ × ℕ) :=
  [(3, 5), (3, 3), (4, 1), (5, 3), (5, 2), (5, 1), (6, 5), (6, 4)]

/-- The 11 curve fibres of the dual-sum family, as residues of `(a, v)`. -/
def dualFibs : List (ℕ × ℕ) :=
  [(0, 4), (0, 2), (0, 1), (2, 5), (3, 1), (3, 3), (4, 1), (4, 4), (5, 3), (5, 5), (6, 2)]

/-- Every curve fibre `[a, b, d, 1, v, ρ]` of the leading census lies on one of the three
families, with `(a, f)` in the list of that family. The congruences are written without
subtraction. -/
def famOfChk : Bool :=
  curveFibs.all fun c =>
    let a := c.getD 0 0
    let b := c.getD 1 0
    let d := c.getD 2 0
    let v := c.getD 4 0
    let r := c.getD 5 0
    c.getD 3 0 == 1 &&
      ((decide ((d + a) % 7 = (1 + 2 * b) % 7) && v == 1 && r == 0 && sumFibs.contains (a, b)) ||
        (decide (b % 7 = (1 + a * v) % 7) && decide (d % 7 = (a * v * v) % 7) &&
          decide ((2 * a * r) % 7 = 1) && prodFibs.contains (a, v)) ||
        (decide ((b + 1 + v) % 7 = (v * a) % 7) &&
          decide ((d + v * v) % 7 = (1 + v * v * a) % 7) &&
          decide ((2 * a * r) % 7 = (1 + 2 * r) % 7) && dualFibs.contains (a, v)))

/-! ## For inspection -/

/-- The numbers of terms of five polynomials. -/
def termsOf (G : G5) : List ℕ :=
  [G.g1.length, G.g2.length, G.g3.length, G.g4.length, G.g5.length]

/-- The status of a direction: `0` no point, `1` a point, `2` no derivation found, `3` the
derivation is rejected, `4` the end is not the announced one, `5` a variable is left. -/
def dirStatus (dual : Bool) (G : G5) (Du : QPoly) : ℕ :=
  if !(shOK G.g1 && shOK G.g2 && shOK G.g3 && shOK G.g4 && shOK G.g5 && shOK Du) then 5
  else
    let bt := buildD dual (G.map sh) (sh Du)
    if !bt.ok then 2
    else
      match run nvB bt.steps [sh G.g1, sh G.g2, sh G.g3, sh G.g4, sh G.g5]
          [Cen22.vX, unit1 dual, sh Du] with
      | none => 3
      | some SU => if endN bt.pt SU.1 then (if bt.pt.isSome then 1 else 0) else 4

/-- For a fibre with polynomials `Gf` and determinant `Du` (`T, ω, ν` only): the numbers of
directions `(1, x, y, z)`, `x` in the list `xs`, with each status. -/
def dirStats (dual : Bool) (Gf : G5) (Du : QPoly) (xs : List ℕ) : List ℕ :=
  let A := Gf.map (sv 3 1)
  let sts := xs.flatMap fun (x : ℕ) => (List.range 7).flatMap fun (y : ℕ) =>
    (List.range 7).map fun (z : ℕ) =>
      dirStatus dual (((A.map (sv 4 x)).map (sv 5 y)).map (sv 6 z)) Du
  (List.range 6).map fun k => (sts.filter fun s => s == k).length

end Norm22

end NahmDR
