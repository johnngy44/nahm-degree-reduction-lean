import NahmDR.Sec16X

/-!
# Lemma 16.1 at the half-shift representatives: the checks

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 16.1 and
16.3. At the representatives `(0, 0, 0, 4, 4, r̄)` the matrix is zero modulo `7` and
`B ≡ C ≡ 1/2`. At the base point `(0, 0, 0, 1/2, 1/2, r₀)` the equations `F₁ = Ψ₂` and `F₃ = Ψ₄`
vanish identically, `F₀ = Ψ₁ - r D³` vanishes on the curve `(24 r₀ - 2) XY + X + Y = 0`, and
`F₂ = Ψ₃` is divisible by `7` there. All six parameters are normal coordinates (layout `ex7`);
the constant term of the equations is moved to a seventh normal coordinate `u` (`x₃₆`, scaled at
`x₉`) with the value `7`, or `49` at the second normal order: the scale of a place is `u`.

* `uFix`, `postGU`, `famGU`, `famChkU`: the equations divided by the scale, the constant term
  moved to `u`. The variable `u = x₃₆` lies beyond the `36` variables of the chart, so its
  monomials have length `37`; after the scaling `x₃₆ ↦ x₂ x₉` they are cut back to length `36`
  (`cut36`, with the check `cut36OK` that nothing is lost), since the census compares monomials
  of length `36` (`Cen22.shOK`).
* `buildH`, `dirChkH`, `dirsAH`, `fibChkH`, `famAllH`: the census from the rows `1, 2, 3`, which
  involve neither `ω` (modulo `7`) nor `r`: their gcd, the units removed, the radical; over the
  directions of `b, d, B, C, a` with `u = 1`, except a list of flat directions.
* `unit3Chk`, `famAll3`: the third row at `u = 1` is a product of units: there is no place.
* `famHS`, `famHS3`: the families.
-/

namespace NahmDR

namespace Sec16

open Calc QPoly Univ Deriv7 FPoly Top5 Cen22 Trunc22

/-! ## The constant term as a multiple of `u` -/

/-- The terms of `p` free of the variables `L`. -/
def deg0L (L : List ℕ) (p : QPoly) : QPoly :=
  p.filter fun t => L.all fun i => t.1.getD i 0 == 0

/-- `p - R₀ + x₃₆ R₀ / uv`, with `R₀` the terms of `p` free of `L`: at a point with `x₃₆ = uv` it
has the value of `p`. -/
def uFix (uv : ℕ) (L : List ℕ) (p : QPoly) : QPoly :=
  add (sub p (deg0L L p)) (mul (xC 36) (smul (1 / (uv : ℚ)) (deg0L L p)))

/-- The variables of the equation with the constant term moved to `u`. -/
def vsRWU : List ℕ := Norm22.vsRW ++ [36]

/-- The monomials cut to the first `36` variables, and sorted. -/
def cut36 (p : QPoly) : QPoly := normalize (p.map fun t => (t.1.take 36, t.2))

/-- No variable beyond the first `36` occurs. -/
def cut36OK (p : QPoly) : Bool := p.all fun t => (t.1.drop 36).all fun e => e == 0

/-- The layout: `C` at `x₃₁` (scaled at `x₇`), `a` at `x₃₀` (scaled at `x₈`), `u` at `x₃₆`
(scaled at `x₉`); `b, d, B, r` at `x₃₃, x₃₄, x₃₅, x₂₉` (scaled at `x₃, x₄, x₅, x₆`). -/
def ex7 : List (ℕ × ℕ) := [(31, 7), (30, 8), (36, 9)]

/-- The equation divided by the scale, the constant term moved to `u`, and the checks. -/
def postGU (uv : ℕ) (e : QPoly) : QPoly × Bool :=
  let RW := uFix uv (L2X ex7) (cancelXW (substVar 1 (xC 26) (truncL (L2X ex7) e)))
  let Rq := substAll (subsPiX ex7) RW
  let Rp := cut36 Rq
  let G := lowerD 1 Rp
  (G, intOK e && Norm22.varsOK vsRWU RW && cut36OK Rq &&
    decide (normalize (sub Rp (mul (xC 2) G)) = []) && intOK G)

/-- The four equations of a family, divided by the scale. -/
def famGU (uv : ℕ) (F : Fam16) : G4 :=
  ⟨(postGU uv (e0Of F (eqPX ex7 F 1).1)).1, (postGU uv (eqPX ex7 F 2).1).1,
    (postGU uv (eqPX ex7 F 3).1).1, (postGU uv (eqPX ex7 F 4).1).1⟩

/-- **The generic checks of a half-shift family.** -/
def famChkU (uv : ℕ) (F : Fam16) : Bool :=
  layoutChk ex7 && baseF F && midAll &&
    ((eqPX ex7 F 1).2 && (eqPX ex7 F 2).2 && (eqPX ex7 F 3).2 && (eqPX ex7 F 4).2) &&
    ((postGU uv (e0Of F (eqPX ex7 F 1).1)).2 && (postGU uv (eqPX ex7 F 2).1).2 &&
      (postGU uv (eqPX ex7 F 3).1).2 && (postGU uv (eqPX ex7 F 4).1).2)

/-! ## The census from the rows 1–3 -/

/-- The scaled coordinates of the directions: `b, d, B, C, a`. -/
def ssH : List ℕ := [3, 4, 5, 7, 8]

/-- All scaled coordinates (phase A): `b, d, B, r, C, a, u`. -/
def ss7 : List ℕ := [3, 4, 5, 6, 7, 8, 9]

/-- The variables other than `x₆` (the scaled `r`). -/
def vsNo6 : List ℕ := (List.range 40).filter fun k => k ≠ 6

/-- The derivation from the rows `1, 2, 3` (coefficient lists in `T`, at `ω = 0`): the gcd
chain, the units removed, the radical. -/
def buildH (bad h1 h2 h3 : FP) : BuiltW :=
  let c1 := Norm22.gcdStep none h1 0 3
  let c2 := Norm22.gcdStep c1.1 h2 1 c1.2.2
  let c3 := Norm22.gcdStep c2.1 h3 2 c2.2.2
  match c3.1 with
  | none => ⟨[], none, false⟩
  | some gc =>
    let sl := Norm22.stripLoop bad 40 gc.1 gc.2 c3.2.2 3 (c1.2.1 ++ c2.2.1 ++ c3.2.1)
    endW sl.1 sl.2.1 sl.2.2.2.2

/-- The derivation of a direction from the rows `1, 2, 3` and `D`. -/
def buildHG (dual : Bool) (H : G4) (Du : QPoly) : BuiltW :=
  buildH (Norm22.badOf dual (sh Du)) (toFP 0 (Norm22.partW 0 (sh H.g1)))
    (toFP 0 (Norm22.partW 0 (sh H.g2))) (toFP 0 (Norm22.partW 0 (sh H.g3)))

/-- **The check of a direction** from the rows `1, 2, 3` (only `T` and `ω` left). -/
def dirChkH (dual : Bool) (H : G4) (Du : QPoly) (k : ℕ) : Bool :=
  shOK H.g1 && shOK H.g2 && shOK H.g3 && shOK Du &&
    chkW (buildHG dual H Du) k [sh H.g1, sh H.g2, sh H.g3] [Cen22.vX, Norm22.unit1 dual, sh Du]

/-- All values `0, …, 6` of the scaled coordinates `ss`, except the directions of `flat`; `acc`
holds the values so far, the last first. -/
def dirsAH (dual : Bool) (Du : QPoly) (k : ℕ) (flat : List (List ℕ)) :
    List ℕ → List ℕ → G4 → Bool
  | acc, [], H => decide (acc.reverse ∈ flat) || dirChkH dual H Du k
  | acc, s :: ss, H => (List.range 7).all fun (x : ℕ) =>
      dirsAH dual Du k flat (x :: acc) ss (H.map (Norm22.sv s x))

/-- **The check of the fibre**: phase A, the rows `1, 2, 3` and `D` free of `x₆`, and the
directions with `r` set to `0` and `u = 1`. -/
def fibChkH (dual : Bool) (flat : List (List ℕ)) (G : G4) (Dc : QPoly) (k : ℕ) : Bool :=
  let H := fibGW G 0 0
  let Du := Norm22.clearW (Norm22.specAF 0 0 Dc)
  phaseChkX dual ss7 H Du && Norm22.varsOK vsNo6 H.g1 && Norm22.varsOK vsNo6 H.g2 &&
    Norm22.varsOK vsNo6 H.g3 && Norm22.varsOK vsNo6 Du &&
    dirsAH dual Du k flat [] ssH ((H.map (Norm22.sv 6 0)).map (Norm22.sv 9 1))

/-- **The generic checks and the census of a half-shift family, in one pass.** -/
def famAllH (uv : ℕ) (dual : Bool) (F : Fam16) (flat : List (List ℕ)) (k : ℕ) : Bool :=
  let e1 := eqPX ex7 F 1
  let e2 := eqPX ex7 F 2
  let e3 := eqPX ex7 F 3
  let e4 := eqPX ex7 F 4
  let P0 := postGU uv (e0Of F e1.1)
  let P1 := postGU uv e2.1
  let P2 := postGU uv e3.1
  let P3 := postGU uv e4.1
  layoutChk ex7 && baseF F && midAll && (e1.2 && e2.2 && e3.2 && e4.2) &&
    (P0.2 && P1.2 && P2.2 && P3.2) && fibChkH dual flat ⟨P0.1, P1.1, P2.1, P3.1⟩ (famDc F) k

/-! ## No place: the third row is a unit -/

/-- `u = 1`, `ω = 0`, all other scaled coordinates `0`. -/
def specU (p : QPoly) : QPoly :=
  ssH.foldl (fun q s => Norm22.sv s 0 q) (Norm22.sv 6 0 (Norm22.sv 1 0 (Norm22.sv 9 1 p)))

/-- **The third row is a unit**: phase A, the third row at `u = 1` agrees modulo `7` with its
value at `ω = 0` and all other scaled coordinates `0`, which is a product of units. -/
def unit3Chk (dual : Bool) (G : G4) (Dc : QPoly) : Bool :=
  let H := fibGW G 0 0
  let Du := Norm22.clearW (Norm22.specAF 0 0 Dc)
  phaseChkX dual ss7 H Du && smallOK (normalize (sub (Norm22.sv 9 1 H.g3) (specU H.g3))) &&
    Norm22.phaseChk dual (specU H.g3) Du

/-- **The generic checks and the unit check, in one pass.** -/
def famAll3 (uv : ℕ) (dual : Bool) (F : Fam16) : Bool :=
  let e1 := eqPX ex7 F 1
  let e2 := eqPX ex7 F 2
  let e3 := eqPX ex7 F 3
  let e4 := eqPX ex7 F 4
  let P0 := postGU uv (e0Of F e1.1)
  let P1 := postGU uv e2.1
  let P2 := postGU uv e3.1
  let P3 := postGU uv e4.1
  layoutChk ex7 && baseF F && midAll && (e1.2 && e2.2 && e3.2 && e4.2) &&
    (P0.2 && P1.2 && P2.2 && P3.2) && unit3Chk dual ⟨P0.1, P1.1, P2.1, P3.1⟩ (famDc F)

/-! ## The families -/

/-- **The half-shift family** at `r₀` with `α = 24 r₀ - 2 ≠ 0`: the base point
`(0, 0, 0, 1/2, 1/2, r₀)`, the curve `α XY + X + Y = 0`, `T = 1 + αX`, `Y_c = (W - 1)/α`. The
normal coordinates `a` (`x₃₀`), `b, d, B - 1/2` (`x₃₃, x₃₄, x₃₅`), `C - 1/2` (`x₃₁`), `r - r₀`
(`x₂₉`). -/
def famHS (r0 : ℚ) : Fam16 where
  X := smul (1 / (24 * r0 - 2)) (sub Norm22.yT (cC 1))
  Yc := smul (1 / (24 * r0 - 2)) (sub Norm22.yW (cC 1))
  a := Norm22.yA
  b := Norm22.y1
  d := Norm22.y2
  B := add (const nvC (1 / 2)) Norm22.y3
  C := add (const nvC (1 / 2)) Norm22.yF
  c1 := cC 1
  c1r := add (const nvC r0) Norm22.y4

/-- **The half-shift family on `X + Y = 0`** (`r₀ = 1/12`), at the first normal order
(`famHS3 0 0 0 0 0 0 0`) or at the second: the base point
`(7 e_a, 7 e_b, 7 e_d, 1/2 + 7 e_B, 1/2 + 7 e_C, 1/12 + 7 e_r)` and the curve
`Y = -X + 7 z X²`; `T = X`. -/
def famHS3 (ea eb ed eB eC er z : ℕ) : Fam16 where
  X := Norm22.yT
  Yc := add (neg Norm22.yT) (smul (7 * (z : ℚ)) (pow nvC Norm22.yT 2))
  a := add (cC (7 * ea)) Norm22.yA
  b := add (cC (7 * eb)) Norm22.y1
  d := add (cC (7 * ed)) Norm22.y2
  B := add (const nvC (1 / 2 + 7 * (eB : ℚ))) Norm22.y3
  C := add (const nvC (1 / 2 + 7 * (eC : ℚ))) Norm22.yF
  c1 := cC 1
  c1r := add (const nvC (1 / 12 + 7 * (er : ℚ))) Norm22.y4

/-- The flat direction of `X + Y = 0` at the first normal order (`b, d, B, C, a`). -/
def flat3 : List (List ℕ) := [[6, 1, 2, 2, 1]]

end Sec16

end NahmDR
