import NahmDR.Sec16Defs
import NahmDR.Elim14

/-!
# Lemma 16.1: the census with the transverse coordinate

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 16.2,
Lemma 16.1 (rescaling transverse to an exact locus). The chart and the four first-order
equations are those of `Sec16Defs.lean`; here the scaled transverse coordinate `ω = x₁` is kept.

* For a fibre (the residues of the two kept parameters) the four polynomials are
  `Gⱼ = nⱼ(T) ω + hⱼ(T, ν)` (`fibGW`).
* `phaseChkW`: the `nⱼ` (the polynomials at `ω = 1`, `ν = 0`) have no common zero outside
  `T u₁ D = 0`: the derivation from the four ends with the constant `1`. So the transverse
  coordinate is at most the scale (phase A).
* `dirChkW`: for a normalized direction `ν` the six minors `nᵢ hⱼ - nⱼ hᵢ` (no `ω`), their gcd,
  the unit factors removed, and the radical `rad` of what is left: the derivation ends with the
  constant `1` or with `rad`, of degree at most `k`. Then the residue of `T` at a place of the
  fibre with direction `ν` is a root of `rad`.
* `famL1`: the first locus of Section 16.1 (`a = 0`, `b = 1`, `d = t`, `B = 1`, `C = s`,
  `24 t r = t + 12 s²`, on `XY = 1`).

The derivations are not trusted: `Deriv7.run` checks them.
-/

namespace NahmDR

namespace Sec16

open Calc QPoly Univ Deriv7 FPoly Top5 Cen22 Trunc22

/-! ## The polynomials of a fibre with `ω` -/

/-- The polynomials of a fibre: the residues of the two kept parameters, no `W`; the scaled
transverse coordinate `ω = x₁` stays. -/
def fibGW (G : G4) (a f : ℕ) : G4 := G.map fun p => Norm22.clearW (Norm22.specAF a f p)

/-! ## The end of a derivation: a radical -/

/-- The polynomial `∑ cᵢ Tᵏ⁺ⁱ` (in two variables), the coefficients of `l` from `Tᵏ` on. -/
def polyTAux : ℕ → FP → QPoly
  | _, [] => []
  | k, c :: l => (monAt 0 k, ((c.val : ℕ) : ℚ)) :: polyTAux (k + 1) l

/-- The polynomial in `T` with the coefficient list `l`. -/
def polyT (l : FP) : QPoly := polyTAux 0 l

/-- The least exponent `M ≥ M₀` (at most `fuel` tries) with `g ∣ radᴹ`. -/
def findM (g rad : FP) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | n + 1, M => if fzero (fdivmod (fpow rad M) g).2 then some M else findM g rad n (M + 1)

/-- The result of the builder: the steps, the end (`none`: the constant `1`; `some rad`: the
polynomial `rad` in `T`), and the flag "derivation found". -/
structure BuiltW where
  steps : List Step
  fin : Option FP
  ok : Bool

/-- The end of a derivation from the small polynomial `g` at the place `gi`, its unit factors
removed: the constant `1`, or the radical `rad` of `g` (`c radᴹ = cof · g`). -/
def endW (g : FP) (gi : ℕ) (pre : List Step) : BuiltW :=
  let g' := ftrim g
  if g'.length = 1 then
    ⟨pre ++ [sStep (Norm22.atIdx gi one) (g'.getD 0 0).val [] one 1], none, true⟩
  else
    let rad := Elim14.fsqfU g'
    match findM g' rad (g'.length + 1) 1 with
    | none => ⟨[], none, false⟩
    | some M =>
      let cof := (fdivmod (fpow rad M) g').1
      ⟨pre ++ [sStep (Norm22.atIdx gi (ofFP 0 cof)) 1 [] (polyT rad) M], some rad, true⟩

/-! ## The derivations of a direction -/

/-- The six pairs of equations. -/
def pairs6 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The minor `nᵢ hⱼ - nⱼ hᵢ`. -/
def minorW (ns hs : List FP) (ij : ℕ × ℕ) : FP :=
  fsub (fmul (ns.getD ij.1 []) (hs.getD ij.2 [])) (fmul (ns.getD ij.2 []) (hs.getD ij.1 []))

/-- The step of the minor of the pair `(i, j)`: `-nⱼ Gᵢ + nᵢ Gⱼ` (the places `i`, `j`). -/
def minorStep (ns hs : List FP) (ij : ℕ × ℕ) : Step :=
  sStep (Norm22.atIdx2 ij.1 (neg (ofFP 0 (ns.getD ij.2 []))) ij.2 (ofFP 0 (ns.getD ij.1 []))) 1
    [] (ofFP 0 (minorW ns hs ij)) 1

/-- **The derivation of a direction** from `Gⱼ = nⱼ ω + hⱼ` (`j = 0, …, 3`, coefficient lists in
`T`; the four are the places `0, …, 3`) and the product `bad` of the three units: the six minors
(places `4, …, 9`), their gcd, the unit factors removed, the end. -/
def buildW (bad : FP) (ns hs : List FP) : BuiltW :=
  let Ps := pairs6.map (minorW ns hs)
  let pre := pairs6.map (minorStep ns hs)
  let c0 := Norm22.gcdStep none (Ps.getD 0 []) 4 10
  let c1 := Norm22.gcdStep c0.1 (Ps.getD 1 []) 5 c0.2.2
  let c2 := Norm22.gcdStep c1.1 (Ps.getD 2 []) 6 c1.2.2
  let c3 := Norm22.gcdStep c2.1 (Ps.getD 3 []) 7 c2.2.2
  let c4 := Norm22.gcdStep c3.1 (Ps.getD 4 []) 8 c3.2.2
  let c5 := Norm22.gcdStep c4.1 (Ps.getD 5 []) 9 c4.2.2
  match c5.1 with
  | none => ⟨[], none, false⟩
  | some gc =>
    let sl := Norm22.stripLoop bad 40 gc.1 gc.2 c5.2.2 3
      (pre ++ c0.2.1 ++ c1.2.1 ++ c2.2.1 ++ c3.2.1 ++ c4.2.1 ++ c5.2.1)
    endW sl.1 sl.2.1 sl.2.2.2.2

/-- The derivation of a direction from the four polynomials in the layout `(T, ω)`. -/
def buildWG (dual : Bool) (H : G4) (Du : QPoly) : BuiltW :=
  buildW (Norm22.badOf dual (sh Du))
    [toFP 0 (Norm22.partW 1 (sh H.g0)), toFP 0 (Norm22.partW 1 (sh H.g1)),
      toFP 0 (Norm22.partW 1 (sh H.g2)), toFP 0 (Norm22.partW 1 (sh H.g3))]
    [toFP 0 (Norm22.partW 0 (sh H.g0)), toFP 0 (Norm22.partW 0 (sh H.g1)),
      toFP 0 (Norm22.partW 0 (sh H.g2)), toFP 0 (Norm22.partW 0 (sh H.g3))]

/-- The check of a derivation with a radical end of degree at most `k`. -/
def chkW (bt : BuiltW) (k : ℕ) (S U : List QPoly) : Bool :=
  bt.ok &&
    (match run nvB bt.steps S U with
    | none => false
    | some SU =>
      match bt.fin with
      | none => decide (const nvB 1 ∈ SU.1)
      | some rad => decide (rad.length ≤ k + 1) && !fzero rad && decide (polyT rad ∈ SU.1))

/-- **The check of a direction**, from the four polynomials and `D` in the chart layout, with
only `T` and `ω` left: a derivation that ends with `1` or with a radical of degree at most `k`. -/
def dirChkW (dual : Bool) (H : G4) (Du : QPoly) (k : ℕ) : Bool :=
  shOK H.g0 && shOK H.g1 && shOK H.g2 && shOK H.g3 && shOK Du &&
    chkW (buildWG dual H Du) k [sh H.g0, sh H.g1, sh H.g2, sh H.g3]
      [Cen22.vX, Norm22.unit1 dual, sh Du]

/-- The derivation of phase A from the four polynomials at `ω = 1`, `ν = 0`. -/
def phaseBuilt (dual : Bool) (A : G4) (Du : QPoly) : Norm22.BuiltN :=
  buildZ (Norm22.badOf dual (sh Du)) (toFP 0 (sh A.g0)) (toFP 0 (sh A.g1)) (toFP 0 (sh A.g2))
    (toFP 0 (sh A.g3))

/-- **Phase A**: the coefficients `nⱼ` of `ω` (the polynomials at `ω = 1`, `ν = 0`) have no
common zero: the derivation from the four ends with the constant `1`. -/
def phaseChkW (dual : Bool) (H : G4) (Du : QPoly) : Bool :=
  let A := H.map Norm22.specOne
  shOK A.g0 && shOK A.g1 && shOK A.g2 && shOK A.g3 && shOK Du &&
    decide ((phaseBuilt dual A Du).pt = none) &&
    Norm22.chkB (phaseBuilt dual A Du) [sh A.g0, sh A.g1, sh A.g2, sh A.g3]
      [Cen22.vX, Norm22.unit1 dual, sh Du]

/-- The directions `(1, x, y, z)`. -/
def dirsW1 (dual : Bool) (H : G4) (Du : QPoly) (k : ℕ) : Bool :=
  let A := H.map (Norm22.sv 3 1)
  (List.range 7).all fun (x : ℕ) =>
    let B := A.map (Norm22.sv 4 x)
    (List.range 7).all fun (y : ℕ) =>
      let C := B.map (Norm22.sv 5 y)
      (List.range 7).all fun (z : ℕ) => dirChkW dual (C.map (Norm22.sv 6 z)) Du k

/-- The directions `(0, 1, y, z)`. -/
def dirsW2 (dual : Bool) (H : G4) (Du : QPoly) (k : ℕ) : Bool :=
  let B := (H.map (Norm22.sv 3 0)).map (Norm22.sv 4 1)
  (List.range 7).all fun (y : ℕ) =>
    let C := B.map (Norm22.sv 5 y)
    (List.range 7).all fun (z : ℕ) => dirChkW dual (C.map (Norm22.sv 6 z)) Du k

/-- The directions `(0, 0, 1, z)`. -/
def dirsW3 (dual : Bool) (H : G4) (Du : QPoly) (k : ℕ) : Bool :=
  let C := ((H.map (Norm22.sv 3 0)).map (Norm22.sv 4 0)).map (Norm22.sv 5 1)
  (List.range 7).all fun (z : ℕ) => dirChkW dual (C.map (Norm22.sv 6 z)) Du k

/-- The direction `(0, 0, 0, 1)`. -/
def dirsW4 (dual : Bool) (H : G4) (Du : QPoly) (k : ℕ) : Bool :=
  dirChkW dual ((((H.map (Norm22.sv 3 0)).map (Norm22.sv 4 0)).map (Norm22.sv 5 0)).map
    (Norm22.sv 6 1)) Du k

/-- **The check of a fibre**: phase A and the 400 normalized directions, radical ends of degree
at most `k`. -/
def fibChkW (dual : Bool) (G : G4) (Dc : QPoly) (a f k : ℕ) : Bool :=
  let H := fibGW G a f
  let Du := Norm22.clearW (Norm22.specAF a f Dc)
  phaseChkW dual H Du && dirsW1 dual H Du k && dirsW2 dual H Du k && dirsW3 dual H Du k &&
    dirsW4 dual H Du k

/-- The census of a list of fibres `(a, f, k)`. -/
def censusW (dual : Bool) (G : G4) (Dc : QPoly) (fibs : List (ℕ × ℕ × ℕ)) : Bool :=
  fibs.all fun (e : ℕ × ℕ × ℕ) => fibChkW dual G Dc e.1 e.2.1 e.2.2

/-- **The generic checks and the census of Lemma 16.1, in one pass.** It is
`famChk F && censusW dual (famG F) (famDc F) fibs`, with the expansion computed once. -/
def famAllW (dual : Bool) (F : Fam16) (fibs : List (ℕ × ℕ × ℕ)) : Bool :=
  let e1 := eqP F 1
  let e2 := eqP F 2
  let e3 := eqP F 3
  let e4 := eqP F 4
  let P0 := Norm22.postG (e0Of F e1.1)
  let P1 := Norm22.postG e2.1
  let P2 := Norm22.postG e3.1
  let P3 := Norm22.postG e4.1
  baseF F && midAll && (e1.2 && e2.2 && e3.2 && e4.2) && (P0.2 && P1.2 && P2.2 && P3.2) &&
    censusW dual ⟨P0.1, P1.1, P2.1, P3.1⟩ (famDc F) fibs

/-! ## The first exact locus -/

/-- **The first locus of Section 16.1**: `a = 0`, `b = 1`, `d = t`, `B = 1`, `C = s`,
`24 t r = t + 12 s²`, along `XY = 1`. In the chart `X = T`, `Y_c = W`, `t = x₃₀`, `s = x₃₁`, and
the normal coordinates are `a = n₁`, `b = 1 + n₂`, `B = 1 + n₃`, `24 t r = t + 12 s² + n₄`
(`n₄ = x₂₉`). -/
def famL1 : Fam16 where
  X := Norm22.yT
  Yc := Norm22.yW
  a := Norm22.y1
  b := add (cC 1) Norm22.y2
  d := Norm22.yA
  B := add (cC 1) Norm22.y3
  C := Norm22.yF
  c1 := smul 24 Norm22.yA
  c1r := add (add Norm22.yA (smul 12 (pow nvC Norm22.yF 2))) Norm22.y4

/-- The twelve fibres `(t, s) ≡ (d, C)` of the first locus with the bound of the radical: the
representatives `(0, 1, d, 1, C, r)` of Theorem 16.3; at `(1, 4)` two isolated points off the curve
leave the bound `2`. -/
def fibsL1 : List (ℕ × ℕ × ℕ) :=
  [(1, 0, 4), (1, 2, 4), (1, 3, 4), (1, 4, 2), (2, 0, 4), (2, 1, 4), (2, 3, 4), (2, 4, 4),
    (3, 0, 4), (3, 1, 4), (3, 4, 4), (3, 5, 4)]

/-- The three fibres `(t, s)` of the third locus under Lemma 16.1 (the fourth, `(0, 4)`, is
Section 16.5). -/
def fibsL3W : List (ℕ × ℕ × ℕ) := [(0, 1, 4), (0, 6, 4), (0, 5, 4)]

end Sec16

end NahmDR
