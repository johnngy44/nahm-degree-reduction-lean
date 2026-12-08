import NahmDR.Norm22Defs
import NahmDR.BPPsi
import NahmDR.Trunc16Defs

/-!
# Theorem 16.3: the exact coefficient loci and the census of Section 16.5

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 16. At the
curve fibres of the determinant-unit census the residue point of a place lies on a curve
`G = 0`, and the equations are expanded to first order around an *exact coefficient locus*
(Section 16.1): a family of parameters on which `F₀ = Ψ₁ - r D³` (multiplied by a parameter
denominator) and `F₁, F₂, F₃ = Ψ₂, Ψ₃, Ψ₄` vanish identically along the curve.

This file sets up the computations, in the chart of `Norm22Defs.lean`:

* `X = X(T)` and `Y = Y_c(T, W) + Ω` with `W = 1/T` (`T = x₀`, `W = x₁`, later `x₂₆`), the two
  kept parameters at `x₃₀, x₃₁`, the transverse coordinate `Ω = x₃₂`, three normal coordinates
  `n₁, n₂, n₃ = x₃₃, x₃₄, x₃₅` in the matrix and the shifts, and the normal coordinate of the
  scalar at `x₂₉` (it enters only through `c₁ r`, after the universal substitutions).
* `Fam16`: the family, `X`, `Y_c`, `a, b, d, B, C` as polynomials of the chart, the multiplier
  `c₁` of `F₀` and the polynomial `c₁ r`.
* `eqP F j`: `Ψⱼ` in the chart to first order in `Ω, n₁, n₂, n₃`, from the universal polynomial
  `BP.psiLit j` by the substitutions `subs16 F` (`Trunc16.substAllC`: the chain of `Trunc22` with
  `T W = 1` cancelled after every step), with a flag. The order of `subs16 F` (the polynomials in
  `X`, then in `Y`, then `C, B, -b, s₂₂, s₁₁, D`) keeps the intermediate polynomials below about
  `10⁵` terms.
* The four equations `c₁ Ψ₁ - (c₁ r) D³`, `Ψ₂`, `Ψ₃`, `Ψ₄` are divided by the scale with
  `Norm22.postG`: its flag includes the divisibility by the scale, which says that the part of
  order `0` vanishes, that is, that the family is an exact locus.
* `famL3`: the third locus of Section 16.1, `a = d = t`, `b = -t`, `B = 1 - s`, `C = s`,
  `8(t - 1) r = t + 4 s (s - 1)`, on `XY + X + Y = 0` (`X = T - 1`, `Y_c = W - 1`).
* The census of Section 16.5 (`censusZ`): with the normal coordinate `ω` equal to `0` (by
  Lemma 16.2, `Lem162.lean`), for each normalized direction `(νₑ, ν_f, ν_s, ν_z)` the four
  polynomials in `T` have no common root outside `T (T - 1) D = 0`, or exactly one, `T ≡ t₀`.
  The derivations (`buildZ`) are not trusted: `Norm22.chkB` checks them.

`famAllZ true famL3 [(0, 4)]` (the fibre `(a, C) ≡ (0, 4)`, the representative
`p₀ = (0, 0, 0, 4, 4, 1)`) is checked in `Sec16L3.lean`.
-/

namespace NahmDR

namespace Sec16

open Calc QPoly Univ Deriv7 FPoly Top5 Cen22 Trunc22 Trunc16

/-! ## The families -/

/-- An exact coefficient locus in the chart: `X`, the curve `Y_c`, the matrix and the shifts,
the multiplier `c₁` of the first equation and the product `c₁ r`. -/
structure Fam16 where
  X : QPoly
  Yc : QPoly
  a : QPoly
  b : QPoly
  d : QPoly
  B : QPoly
  C : QPoly
  c1 : QPoly
  c1r : QPoly

/-- `Y = Y_c + Ω`. -/
def famY (F : Fam16) : QPoly := add F.Yc Norm22.yO

/-- `s₁₁ = d + Y`. -/
def famS11 (F : Fam16) : QPoly := add F.d (famY F)

/-- `s₂₂ = a + X`. -/
def famS22 (F : Fam16) : QPoly := add F.a F.X

/-- `D = (a + X)(d + Y) - b²`. -/
def famD (F : Fam16) : QPoly := sub (mul (famS22 F) (famS11 F)) (mul F.b F.b)

/-- The universal variables in the chart of the family, in the order of the substitutions. -/
def subs16 (F : Fam16) : List (ℕ × QPoly) :=
  ((List.range 11).reverse.map fun k => (8 + k, evalPQ nvC k F.X)) ++
    ((List.range 11).reverse.map fun k => (19 + k, evalPQ nvC k (famY F))) ++
    [(7, F.C), (6, F.B), (4, neg F.b), (5, famS22 F), (3, famS11 F), (2, famD F)]

/-- The monomials of a universal polynomial have length at most `30` and do not involve the
variables `0, 1`. -/
def mid16 (p : QPoly) : Bool :=
  p.all fun t => decide (t.1.length ≤ 30) && decide (t.1.getD 0 0 = 0) &&
    decide (t.1.getD 1 0 = 0)

/-- `Ψⱼ` in the chart, as a pair (order `0`, order `1` in `Ω, n₁, n₂, n₃`), with the flag of
the chain. -/
def psiJ (F : Fam16) (j : ℕ) : (QPoly × QPoly) × Bool :=
  substAllC Norm22.L1 (subs16 F) (padC (BP.psiLit j), []) true

/-- `Ψⱼ` to first order, with a flag: the universal polynomial is `7`-integral and the chain is
accepted. -/
def eqP (F : Fam16) (j : ℕ) : QPoly × Bool :=
  let t := psiJ F j
  (add t.1.1 t.1.2, intOK (padC (BP.psiLit j)) && t.2)

/-- `E₀ = c₁ Ψ₁ - (c₁ r) D³`, from `Ψ₁`. -/
def e0Of (F : Fam16) (e : QPoly) : QPoly := sub (mul F.c1 e) (mul F.c1r (pow nvC (famD F) 3))

/-- The checks on the substitutions and the multipliers of a family. -/
def baseF (F : Fam16) : Bool :=
  subsChk 2 30 (subs16 F) && Norm22.subsInt (subs16 F) && intOK F.c1 && intOK F.c1r &&
    intOK (famD F)

/-- The universal polynomials have the right variables. -/
def midAll : Bool := [1, 2, 3, 4].all fun j => mid16 (BP.psiLit j)

/-- `D` on the family: the small variables are `0`, and `W` is at `x₂₆`. -/
def famDc (F : Fam16) : QPoly :=
  substVar 1 (xC 26) (substAll [(32, cC 0), (33, cC 0), (34, cC 0), (35, cC 0)] (famD F))

/-! ## The census with `ω = 0` (Section 16.5) -/

/-- Four polynomials. -/
structure G4 where
  g0 : QPoly
  g1 : QPoly
  g2 : QPoly
  g3 : QPoly

/-- Apply `f` to the four polynomials. -/
def G4.map (f : QPoly → QPoly) (G : G4) : G4 := ⟨f G.g0, f G.g1, f G.g2, f G.g3⟩

/-- The polynomials of a fibre with `ω = 0`: the residues of the two kept parameters, no `W`,
and `0` for the scaled normal coordinate `ω = x₁`. -/
def fibGZ (G : G4) (a f : ℕ) : G4 := G.map fun p => Norm22.sv 1 0 (Norm22.clearW (Norm22.specAF a f p))

/-- The derivation from four polynomials in `T` and the product `bad` of the three units: the
gcd of the nonzero ones, its unit factors removed. It ends with the constant `1` or with
`T - t₀`. -/
def buildZ (bad h0 h1 h2 h3 : FP) : Norm22.BuiltN :=
  let c0 := Norm22.gcdStep none h0 0 4
  let c1 := Norm22.gcdStep c0.1 h1 1 c0.2.2
  let c2 := Norm22.gcdStep c1.1 h2 2 c1.2.2
  let c3 := Norm22.gcdStep c2.1 h3 3 c2.2.2
  match c3.1 with
  | none => ⟨[], none, false⟩
  | some gc =>
    let sl := Norm22.stripLoop bad 40 gc.1 gc.2 c3.2.2 3 (c0.2.1 ++ c1.2.1 ++ c2.2.1 ++ c3.2.1)
    let g' := ftrim sl.1
    if g'.length = 1 then
      ⟨sl.2.2.2.2 ++ [sStep (Norm22.atIdx sl.2.1 one) (g'.getD 0 0).val [] one 1], none, true⟩
    else
      let m := g'.length - 1
      let c := flead g'
      let x0 : ℕ :=
        ((List.range 7).filter fun (x : ℕ) => decide (fev g' (x : ZMod 7) = 0)).headD 0
      if feq g' (fsmul c (fpow [-(x0 : ZMod 7), 1] m)) then
        ⟨sl.2.2.2.2 ++ [sStep (Norm22.atIdx sl.2.1 one) c.val [] (linVar nvB 0 x0) m], some x0,
          true⟩
      else ⟨[], none, false⟩

/-- **The check of a direction with `ω = 0`**, from the four polynomials and `D` in the chart
layout, with only `T` left. -/
def dirChkZ (dual : Bool) (H : G4) (Du : QPoly) : Bool :=
  shOK H.g0 && shOK H.g1 && shOK H.g2 && shOK H.g3 && shOK Du &&
    Norm22.chkB (buildZ (Norm22.badOf dual (sh Du)) (toFP 0 (sh H.g0)) (toFP 0 (sh H.g1))
      (toFP 0 (sh H.g2)) (toFP 0 (sh H.g3))) [sh H.g0, sh H.g1, sh H.g2, sh H.g3]
      [Cen22.vX, Norm22.unit1 dual, sh Du]

/-- The directions `(1, x, y, z)`. -/
def dirsZ1 (dual : Bool) (H : G4) (Du : QPoly) : Bool :=
  let A := H.map (Norm22.sv 3 1)
  (List.range 7).all fun (x : ℕ) =>
    let B := A.map (Norm22.sv 4 x)
    (List.range 7).all fun (y : ℕ) =>
      let C := B.map (Norm22.sv 5 y)
      (List.range 7).all fun (z : ℕ) => dirChkZ dual (C.map (Norm22.sv 6 z)) Du

/-- The directions `(0, 1, y, z)`. -/
def dirsZ2 (dual : Bool) (H : G4) (Du : QPoly) : Bool :=
  let B := (H.map (Norm22.sv 3 0)).map (Norm22.sv 4 1)
  (List.range 7).all fun (y : ℕ) =>
    let C := B.map (Norm22.sv 5 y)
    (List.range 7).all fun (z : ℕ) => dirChkZ dual (C.map (Norm22.sv 6 z)) Du

/-- The directions `(0, 0, 1, z)`. -/
def dirsZ3 (dual : Bool) (H : G4) (Du : QPoly) : Bool :=
  let C := ((H.map (Norm22.sv 3 0)).map (Norm22.sv 4 0)).map (Norm22.sv 5 1)
  (List.range 7).all fun (z : ℕ) => dirChkZ dual (C.map (Norm22.sv 6 z)) Du

/-- The direction `(0, 0, 0, 1)`. -/
def dirsZ4 (dual : Bool) (H : G4) (Du : QPoly) : Bool :=
  dirChkZ dual ((((H.map (Norm22.sv 3 0)).map (Norm22.sv 4 0)).map (Norm22.sv 5 0)).map
    (Norm22.sv 6 1)) Du

/-- **The check of a fibre with `ω = 0`**: the 400 normalized directions. -/
def fibChkZ (dual : Bool) (G : G4) (Dc : QPoly) (a f : ℕ) : Bool :=
  let H := fibGZ G a f
  let Du := Norm22.clearW (Norm22.specAF a f Dc)
  dirsZ1 dual H Du && dirsZ2 dual H Du && dirsZ3 dual H Du && dirsZ4 dual H Du

/-- The census of a list of fibres with `ω = 0`. -/
def censusZ (dual : Bool) (G : G4) (Dc : QPoly) (fibs : List (ℕ × ℕ)) : Bool :=
  fibs.all fun (af : ℕ × ℕ) => fibChkZ dual G Dc af.1 af.2

/-- The four equations of a family, divided by the scale. -/
def famG (F : Fam16) : G4 :=
  ⟨(Norm22.postG (e0Of F (eqP F 1).1)).1, (Norm22.postG (eqP F 2).1).1,
    (Norm22.postG (eqP F 3).1).1, (Norm22.postG (eqP F 4).1).1⟩

/-- **All generic checks of a family**: the substitutions, the universal polynomials, the
chains, and the division by the scale (the family is an exact locus). -/
def famChk (F : Fam16) : Bool :=
  baseF F && midAll &&
    ((eqP F 1).2 && (eqP F 2).2 && (eqP F 3).2 && (eqP F 4).2) &&
    ((Norm22.postG (e0Of F (eqP F 1).1)).2 && (Norm22.postG (eqP F 2).1).2 &&
      (Norm22.postG (eqP F 3).1).2 && (Norm22.postG (eqP F 4).1).2)

/-- **The generic checks and the census with `ω = 0`, in one pass.** It is
`famChk F && censusZ dual (famG F) (famDc F) fibs`, with the expansion computed once. -/
def famAllZ (dual : Bool) (F : Fam16) (fibs : List (ℕ × ℕ)) : Bool :=
  let e1 := eqP F 1
  let e2 := eqP F 2
  let e3 := eqP F 3
  let e4 := eqP F 4
  let P0 := Norm22.postG (e0Of F e1.1)
  let P1 := Norm22.postG e2.1
  let P2 := Norm22.postG e3.1
  let P3 := Norm22.postG e4.1
  baseF F && midAll && (e1.2 && e2.2 && e3.2 && e4.2) && (P0.2 && P1.2 && P2.2 && P3.2) &&
    censusZ dual ⟨P0.1, P1.1, P2.1, P3.1⟩ (famDc F) fibs

/-! ## The third exact locus -/

/-- **The third locus of Section 16.1**: `a = d = t`, `b = -t`, `B = 1 - s`, `C = s`,
`8(t - 1) r = t + 4s(s - 1) = (t - 1) + (2s - 1)²`, along `XY + X + Y = 0`. In the chart
`X = T - 1`, `Y_c = W - 1`, `t = x₃₀`, `s = x₃₁`, and the normal coordinates are
`b = -t + n₁`, `d = t + n₂`, `B = 1 - s + n₃`, `8(t - 1) r = (t - 1) + (2s - 1)² + n₄` with
`n₄ = x₂₉`. -/
def famL3 : Fam16 where
  X := sub Norm22.yT (cC 1)
  Yc := sub Norm22.yW (cC 1)
  a := Norm22.yA
  b := add (neg Norm22.yA) Norm22.y1
  d := add Norm22.yA Norm22.y2
  B := add (sub (cC 1) Norm22.yF) Norm22.y3
  C := Norm22.yF
  c1 := sub (smul 8 Norm22.yA) (cC 8)
  c1r := add (add (sub Norm22.yA (cC 1)) (pow nvC (sub (smul 2 Norm22.yF) (cC 1)) 2)) Norm22.y4

/-- The fibre of Section 16.5: `(t, s) ≡ (0, 4)`, the representative `p₀ = (0, 0, 0, 4, 4, 1)`. -/
def fibs165 : List (ℕ × ℕ) := [(0, 4)]

end Sec16

end NahmDR
