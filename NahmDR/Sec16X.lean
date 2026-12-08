import NahmDR.Sec16W

/-!
# Lemma 16.1 with five or six normal coordinates

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 16.1 and
16.2. The second and fourth exact loci have five transverse coordinates, the zero centre six.
The chart of `Sec16Defs.lean` is extended by the pairs `ex` of an extra normal coordinate and its
scaled coordinate: `(31, 7)` (the slot of the second kept parameter becomes a normal coordinate,
scaled at `x₇`), and `(30, 8)` for the zero centre (no kept parameter).

* `postGX ex`: `Norm22.postG` with the extra pairs (first order in `L2 ++ ex`, then `nᵢ = sc νᵢ`).
* `eqPX ex`, `famGX ex`, `famChkX ex`: the four equations, to first order in `L1 ++ ex`.
* `dirsA`, `dirsN`: the directions over a list of scaled coordinates (all values; the
  normalized ones: the first nonzero value is `1`).
* `famL2`, `famL4`, `famZC`: the second and fourth loci and the zero centre.
-/

namespace NahmDR

namespace Sec16

open Calc QPoly Univ Deriv7 FPoly Top5 Cen22 Trunc22 Trunc16

/-! ## Extra normal coordinates -/

/-- The small variables of the chain. -/
def L1X (ex : List (ℕ × ℕ)) : List ℕ := Norm22.L1 ++ ex.map Prod.fst

/-- The small variables of the truncation. -/
def L2X (ex : List (ℕ × ℕ)) : List ℕ := Norm22.L2 ++ ex.map Prod.fst

/-- `Ω = sc ω`, `nᵢ = sc νᵢ`, with the extra pairs. -/
def subsPiX (ex : List (ℕ × ℕ)) : List (ℕ × QPoly) :=
  Norm22.subsPi ++ ex.map fun p => (p.1, mul (xC 2) (xC p.2))

/-- The equation divided by the scale, and the checks on it. -/
def postGX (ex : List (ℕ × ℕ)) (e : QPoly) : QPoly × Bool :=
  let RW := cancelXW (substVar 1 (xC 26) (truncL (L2X ex) e))
  let Rp := substAll (subsPiX ex) RW
  let G := lowerD 1 Rp
  (G, intOK e && Norm22.varsOK Norm22.vsRW RW && decide (normalize (sub Rp (mul (xC 2) G)) = []) &&
    intOK G)

/-- `Ψⱼ` in the chart to first order in `L1 ++ ex`. -/
def psiJX (ex : List (ℕ × ℕ)) (F : Fam16) (j : ℕ) : (QPoly × QPoly) × Bool :=
  substAllC (L1X ex) (subs16 F) (padC (BP.psiLit j), []) true

def eqPX (ex : List (ℕ × ℕ)) (F : Fam16) (j : ℕ) : QPoly × Bool :=
  let t := psiJX ex F j
  (add t.1.1 t.1.2, intOK (padC (BP.psiLit j)) && t.2)

/-- The four equations of a family, divided by the scale. -/
def famGX (ex : List (ℕ × ℕ)) (F : Fam16) : G4 :=
  ⟨(postGX ex (e0Of F (eqPX ex F 1).1)).1, (postGX ex (eqPX ex F 2).1).1,
    (postGX ex (eqPX ex F 3).1).1, (postGX ex (eqPX ex F 4).1).1⟩

/-- The checks of the layout: the substitutions of the scale are in order. -/
def layoutChk (ex : List (ℕ × ℕ)) : Bool :=
  Cen22.subsChk 29 37 (subsPiX ex) && (ex.all fun p => decide (2 < p.2 ∧ p.2 < 26)) &&
    decide ((L1X ex).Nodup) && decide ((L2X ex).Nodup) &&
    (L1X ex).all fun i => decide (i < 2 ∨ 30 ≤ i)

/-- **All generic checks of a family with extra normal coordinates.** -/
def famChkX (ex : List (ℕ × ℕ)) (F : Fam16) : Bool :=
  layoutChk ex && baseF F && midAll &&
    ((eqPX ex F 1).2 && (eqPX ex F 2).2 && (eqPX ex F 3).2 && (eqPX ex F 4).2) &&
    ((postGX ex (e0Of F (eqPX ex F 1).1)).2 && (postGX ex (eqPX ex F 2).1).2 &&
      (postGX ex (eqPX ex F 3).1).2 && (postGX ex (eqPX ex F 4).1).2)

/-! ## Directions over a list of scaled coordinates -/

/-- All values `0, …, 6` of the scaled coordinates `ss`, then the check of the direction. -/
def dirsA (dual : Bool) (Du : QPoly) (k : ℕ) : List ℕ → G4 → Bool
  | [], H => dirChkW dual H Du k
  | s :: ss, H => (List.range 7).all fun (x : ℕ) => dirsA dual Du k ss (H.map (Norm22.sv s x))

/-- The normalized directions: the first nonzero value is `1`. -/
def dirsN (dual : Bool) (Du : QPoly) (k : ℕ) : List ℕ → G4 → Bool
  | [], _ => true
  | s :: ss, H => dirsA dual Du k ss (H.map (Norm22.sv s 1)) &&
      dirsN dual Du k ss (H.map (Norm22.sv s 0))

/-- `ω = 1` and all scaled coordinates `0`. -/
def specOneX (ss : List ℕ) (p : QPoly) : QPoly :=
  ss.foldl (fun q s => Norm22.sv s 0 q) (Norm22.sv 1 1 p)

/-- Phase A with the scaled coordinates `ss`. -/
def phaseChkX (dual : Bool) (ss : List ℕ) (H : G4) (Du : QPoly) : Bool :=
  let A := H.map (specOneX ss)
  shOK A.g0 && shOK A.g1 && shOK A.g2 && shOK A.g3 && shOK Du &&
    decide ((phaseBuilt dual A Du).pt = none) &&
    Norm22.chkB (phaseBuilt dual A Du) [sh A.g0, sh A.g1, sh A.g2, sh A.g3]
      [Cen22.vX, Norm22.unit1 dual, sh Du]

/-- **The check of a fibre** with the scaled coordinates `ss`. -/
def fibChkX (dual : Bool) (ss : List ℕ) (G : G4) (Dc : QPoly) (a f k : ℕ) : Bool :=
  let H := fibGW G a f
  let Du := Norm22.clearW (Norm22.specAF a f Dc)
  phaseChkX dual ss H Du && dirsN dual Du k ss H

/-- **The generic checks and the census, in one pass.** -/
def famAllX (dual : Bool) (ex : List (ℕ × ℕ)) (F : Fam16) (fibs : List (ℕ × ℕ × ℕ)) : Bool :=
  let e1 := eqPX ex F 1
  let e2 := eqPX ex F 2
  let e3 := eqPX ex F 3
  let e4 := eqPX ex F 4
  let P0 := postGX ex (e0Of F e1.1)
  let P1 := postGX ex e2.1
  let P2 := postGX ex e3.1
  let P3 := postGX ex e4.1
  layoutChk ex && baseF F && midAll && (e1.2 && e2.2 && e3.2 && e4.2) &&
    (P0.2 && P1.2 && P2.2 && P3.2) &&
    fibs.all fun (e : ℕ × ℕ × ℕ) =>
      fibChkX dual ([3, 4, 5, 6] ++ ex.map Prod.snd) ⟨P0.1, P1.1, P2.1, P3.1⟩ (famDc F) e.1
        e.2.1 e.2.2

/-! ## The families -/

/-- The extra pair of the second and fourth loci. -/
def ex5 : List (ℕ × ℕ) := [(31, 7)]

/-- The extra pairs of the zero centre. -/
def ex6 : List (ℕ × ℕ) := [(31, 7), (30, 8)]

/-- **The second locus of Section 16.1**: `a = 0`, `b = 1`, `d = t`, `B = 2`, `C = t - 1/2`,
`24 t r = t + 12 (t - 1/2)²`, along `XY = 1`. In the chart `X = T`, `Y_c = W`, `t = x₃₀`, and
`a = n₁`, `b = 1 + n₂`, `B = 2 + n₃`, `C = t - 1/2 + n₅` (`n₅ = x₃₁`),
`24 t r = t + 12 (t - 1/2)² + n₄`. -/
def famL2 : Fam16 where
  X := Norm22.yT
  Yc := Norm22.yW
  a := Norm22.y1
  b := add (cC 1) Norm22.y2
  d := Norm22.yA
  B := add (cC 2) Norm22.y3
  C := add (sub Norm22.yA (const nvC (1 / 2))) Norm22.yF
  c1 := smul 24 Norm22.yA
  c1r := add (add Norm22.yA (smul 12 (pow nvC (sub Norm22.yA (const nvC (1 / 2))) 2))) Norm22.y4

/-- **The fourth locus of Section 16.1**: `a = d = t`, `b = -t`, `B = C = 1`,
`8 (t - 1) r = t`, along `XY + X + Y = 0`. In the chart `X = T - 1`, `Y_c = W - 1`, `t = x₃₀`, and
`b = -t + n₁`, `d = t + n₂`, `B = 1 + n₃`, `C = 1 + n₅` (`n₅ = x₃₁`), `8 (t - 1) r = t + n₄`. -/
def famL4 : Fam16 where
  X := sub Norm22.yT (cC 1)
  Yc := sub Norm22.yW (cC 1)
  a := Norm22.yA
  b := add (neg Norm22.yA) Norm22.y1
  d := add Norm22.yA Norm22.y2
  B := add (cC 1) Norm22.y3
  C := add (cC 1) Norm22.yF
  c1 := sub (smul 8 Norm22.yA) (cC 8)
  c1r := add Norm22.yA Norm22.y4

/-- **The zero centre**: all six parameters are normal coordinates, `a = n₆` (`x₃₀`),
`b = n₁`, `d = n₂`, `B = n₃`, `C = n₅` (`x₃₁`), `r = n₄`, along `XY + X + Y = 0`. -/
def famZC : Fam16 where
  X := sub Norm22.yT (cC 1)
  Yc := sub Norm22.yW (cC 1)
  a := Norm22.yA
  b := Norm22.y1
  d := Norm22.y2
  B := Norm22.y3
  C := Norm22.yF
  c1 := cC 1
  c1r := Norm22.y4

/-- The fibres of the second locus: `t ≡ 1, 2, 3` (`x₃₁` is a normal coordinate: `0`). -/
def fibsL2 : List (ℕ × ℕ × ℕ) := [(1, 0, 4), (2, 0, 4), (3, 0, 4)]

/-- The fibre of the fourth locus: `t ≡ 0`. -/
def fibsL4 : List (ℕ × ℕ × ℕ) := [(0, 0, 4)]

/-- The zero centre. -/
def fibsZC : List (ℕ × ℕ × ℕ) := [(0, 0, 4)]

end Sec16

end NahmDR
