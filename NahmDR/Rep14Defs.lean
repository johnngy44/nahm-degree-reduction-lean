import NahmDR.DU14Defs
import NahmDR.Five76
import NahmDR.Cap23Defs
import NahmDR.Mix14Defs
import NahmDR.Thm163Res

/-!
# Row U1.repeated.int: the census (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Propositions 14.11,
14.12 and 14.15 at the 22 uncovered residues of the repeated-root stratum (`rep22`).

* The moves `S, J, T₁` take every fibre of a residue of `rep22` to a fibre of one of the two
  representatives `(1, 3, 5)` (root of multiplicity two, local length four) and `(4, 6, 4)`
  (multiplicity three, local length five) (`words22`, `transOK22`; found by
  `tools/u1r/words22.py`, checked here).
* At a fibre of a representative, the places with a small determinant lie over the critical
  point `(critX, critY)` of `Cap23` and number at most `capZ`; the places with a unit
  determinant lie on the leaves of the elimination `Elim14.solve` (or of its refinement by `Ψ₄`,
  `DU14.refine4`). `leavesOK` checks that the leaves are good, that at most one leaf is linear
  in `Y` and the others are constant in `Y` (they carry no point), and the norm test:
  - no linear leaf (`cenChk`): `nc` centre places with `X₀ⁿᶜ, (1 + X₀)ⁿᶜ, Y₀ⁿᶜ, (1 + Y₀)ⁿᶜ`
    all `±1` force `nc ≤ 4`;
  - a linear leaf with `m` linear: one rational point `(c, e)` (`ratChk`, `nd ≤ 1` points);
  - a linear leaf with `m` quadratic, only at the three mixed fibres of `Mix14.mixEnts`: the
    roots are `xr ± xi θ` with `θ² = -h₀` and the leaf vanishes at `(xr + xi θ, yr + yi θ)`
    modulo `θ² + h₀` (`quadM`); with two such points the norm of `X` is
    `X₀ⁿᶜ (xr² + h₀ xi²)`, and four centre places with one such point are excluded by
    Proposition 14.15 (`Mix14.mix_false`).
* `poleOK22`: at every residue of `rep22` the cap is at most five, and five centre places are
  excluded by the norms (Proposition 14.11(b), for a non-integral scalar).

`tools/u1r/chk4.py` is the python version of `repOK`.
-/

namespace NahmDR.Rep14

open FPoly BPoly Elim14 DU14

/-! ## Values -/

/-- `p(c)` in `𝔽₇`. -/
def fev (p : FP) (c : ZMod 7) : ZMod 7 := p.foldr (fun a acc => a + c * acc) 0

/-- `p(U)` for a polynomial `U`. -/
def fcompL : FP → FP → FP
  | [], _ => []
  | c :: l, U => fadd [c] (fmul U (fcompL l U))

/-- `G(U, V)` for polynomials `U`, `V`. -/
def bcompL : BP → FP → FP → FP
  | [], _, _ => []
  | g :: l, U, V => fadd (fcompL g U) (fmul V (bcompL l U V))

/-! ## The norm tests -/

/-- `z = ±1`. -/
def pm1 (z : ZMod 7) : Bool := decide (z = 1) || decide (z = -1)

/-- Only centre places. -/
def cenChk (cap : ℕ) (X0 Y0 : ZMod 7) : Bool :=
  (List.range (cap + 1)).all fun nc => decide (nc ≤ 4) ||
    !(pm1 (X0 ^ nc) && pm1 ((1 + X0) ^ nc) && pm1 (Y0 ^ nc) && pm1 ((1 + Y0) ^ nc))

/-- Centre places and at most one rational point `(c, e)`. -/
def ratChk (cap : ℕ) (X0 Y0 c e : ZMod 7) : Bool :=
  (List.range (cap + 1)).all fun nc => (List.range 2).all fun nd => decide (nc + nd ≤ 4) ||
    !(pm1 (X0 ^ nc * c ^ nd) && pm1 ((1 + X0) ^ nc * (1 + c) ^ nd) &&
      pm1 (Y0 ^ nc * e ^ nd) && pm1 ((1 + Y0) ^ nc * (1 + e) ^ nd))

/-! ## The leaves -/

/-- The root of a leaf with `m` linear. -/
def ratC (p : FP × BP) : ZMod 7 := -(ftr p.1).getD 0 0 * ((ftr p.1).getD 1 0)⁻¹

/-- The `Y` of the point of a leaf with `m` and `G` linear. -/
def ratE (p : FP × BP) : ZMod 7 :=
  -fev ((btr p.2).getD 0 []) (ratC p) * (fev ((btr p.2).getD 1 []) (ratC p))⁻¹

/-- A leaf with `m` linear: the point is `(ratC p, ratE p)`. -/
def ratLeaf (cap : ℕ) (X0 Y0 : ZMod 7) (p : FP × BP) : Bool :=
  decide ((ftr p.1).getD 1 0 ≠ 0) && decide (fev ((btr p.2).getD 1 []) (ratC p) ≠ 0) &&
    ratChk cap X0 Y0 (ratC p) (ratE p)

/-- The quadratic point of a mixed fibre. -/
def quadM (cap : ℕ) (X0 Y0 : ZMod 7) (M : Mix14.MixE) (p : FP × BP) : Bool :=
  decide (M.h0 = 340) && decide (M.h1 = 0) && decide ((ftr p.1).length = 3) &&
    decide ((ftr p.1).getD 2 0 ≠ 0) &&
    decide ((ftr p.1).getD 0 0 = (ftr p.1).getD 2 0 *
      ((M.Xr : ZMod 7) ^ 2 + (M.h0 : ZMod 7) * (M.Xi : ZMod 7) ^ 2)) &&
    decide ((ftr p.1).getD 1 0 = -(2 * (ftr p.1).getD 2 0 * (M.Xr : ZMod 7))) &&
    fzero (fmd (bcompL (btr p.2) [(M.Xr : ZMod 7), (M.Xi : ZMod 7)]
      [(M.Yr : ZMod 7), (M.Yi : ZMod 7)]) [(M.h0 : ZMod 7), 0, 1]) &&
    cenChk cap X0 Y0 &&
    (List.range (cap + 1)).all fun nc =>
      !pm1 (X0 ^ nc * ((M.Xr : ZMod 7) ^ 2 + (M.h0 : ZMod 7) * (M.Xi : ZMod 7) ^ 2)) ||
        decide (nc + 2 ≤ 4) || decide (4 ≤ nc)

/-- The mixed entry of a fibre (its centre `H` is the critical root). -/
def mixAt (a0 b0 d0 B0 C0 : ZMod 7) (M : Mix14.MixE) : Bool :=
  decide ((M.a : ZMod 7) = a0) && decide ((M.b : ZMod 7) = b0) && decide ((M.d : ZMod 7) = d0) &&
    decide ((M.B : ZMod 7) = B0) && decide ((M.C : ZMod 7) = C0) &&
    decide ((M.H : ZMod 7) = Cap23.critZ a0 b0 d0)

/-- The verdict of the one leaf linear in `Y`. -/
def liveOK (a0 b0 d0 B0 C0 : ZMod 7) (p : FP × BP) : Bool :=
  if (ftr p.1).length = 2 then
    ratLeaf (Cap23.capZ a0 b0 d0) (Cap23.critX a0 b0 d0) (Cap23.critY a0 b0 d0) p
  else
    Mix14.mixEnts.any fun M => mixAt a0 b0 d0 B0 C0 M &&
      quadM (Cap23.capZ a0 b0 d0) (Cap23.critX a0 b0 d0) (Cap23.critY a0 b0 d0) M p

/-- **The verdict of a list of leaves.** -/
def leavesOK (a0 b0 d0 B0 C0 : ZMod 7) (L : List (FP × BP)) : Bool :=
  L.all (fun p => leafOK p && decide ((btr p.2).length ≤ 2)) &&
    match L.filter U1S.linLeaf with
    | [] => cenChk (Cap23.capZ a0 b0 d0) (Cap23.critX a0 b0 d0) (Cap23.critY a0 b0 d0)
    | [p] => liveOK a0 b0 d0 B0 C0 p
    | _ => false

/-- **The census at a matrix residue**: every fibre passes on the leaves of `solve` or on
their refinement by `Ψ₄`. -/
def repOK (a0 b0 d0 : ZMod 7) : Bool :=
  let SR := stage1 a0 b0 d0 cR
  let SA := stage1 a0 b0 d0 cAG
  let SJ2 := stage1 a0 b0 d0 cJ2
  let SV := stage1 a0 b0 d0 cVG
  let SJ3 := stage1 a0 b0 d0 cJ3
  let D := Dbp a0 b0 d0
  (List.range 7).all fun B0 => (List.range 7).all fun C0 =>
    let R := stage2 (B0 : ZMod 7) (C0 : ZMod 7) SR
    let AG := stage2 (B0 : ZMod 7) (C0 : ZMod 7) SA
    let J2 := stage2 (B0 : ZMod 7) (C0 : ZMod 7) SJ2
    let VG := stage2 (B0 : ZMod 7) (C0 : ZMod 7) SV
    let J3 := stage2 (B0 : ZMod 7) (C0 : ZMod 7) SJ3
    (List.range 7).all fun r0 =>
      leavesOK a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7)
          (solve (F1 R D (r0 : ZMod 7)) (F2 J2 AG D (r0 : ZMod 7)) (F3 J3 VG AG D (r0 : ZMod 7)) D) ||
        leavesOK a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7)
          (refine4 (vals4 a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7))
            (solve (F1 R D (r0 : ZMod 7)) (F2 J2 AG D (r0 : ZMod 7)) (F3 J3 VG AG D (r0 : ZMod 7))
              D))

/-! ## The residues and the moves -/

/-- The 22 uncovered residues of the repeated-root stratum. -/
def rep22 : List (ℕ × ℕ × ℕ) := [(0, 2, 2), (0, 4, 3), (1, 3, 5), (1, 5, 6), (2, 2, 0),
  (2, 2, 6), (2, 5, 5), (2, 5, 6), (3, 1, 4), (3, 2, 6), (3, 4, 0), (4, 1, 3), (4, 1, 4),
  (4, 6, 4), (4, 6, 5), (5, 3, 1), (5, 5, 2), (5, 6, 4), (6, 2, 2), (6, 2, 3), (6, 5, 1),
  (6, 5, 2)]

/-- The two representatives. -/
def reps2 : List (ZMod 7 × ZMod 7 × ZMod 7) := [(1, 3, 5), (4, 6, 4)]

/-- The words of moves to the representatives (`tools/u1r/words22.py`). -/
def words22 : List ((ℕ × ℕ × ℕ) × String) := [
    ((0, 2, 2), "STSTS"), ((0, 4, 3), "J"), ((1, 3, 5), ""), ((1, 5, 6), "SJTSTS"),
    ((2, 2, 0), "TSTS"), ((2, 2, 6), "T"), ((2, 5, 5), "STTS"), ((2, 5, 6), "TJ"),
    ((3, 1, 4), "JTS"), ((3, 2, 6), "TSJ"), ((3, 4, 0), "SJ"), ((4, 1, 3), "SJTS"),
    ((4, 1, 4), "J"), ((4, 6, 4), ""), ((4, 6, 5), "STS"), ((5, 3, 1), "S"), ((5, 5, 2), "TTS"),
    ((5, 6, 4), "TS"), ((6, 2, 2), "ST"), ((6, 2, 3), "STSJ"), ((6, 5, 1), "JTSTS"),
    ((6, 5, 2), "JT")]

def wordOf22 (a b d : ℕ) : String :=
  match words22.find? (fun e => decide (e.1 = (a, b, d))) with
  | some e => e.2
  | none => ""

/-- **The transport check**: every fibre of a residue of `rep22` goes to a fibre of a
representative. -/
def transOK22 : Bool :=
  rep22.all fun t => (List.range 7).all fun B0 => (List.range 7).all fun C0 =>
    (List.range 7).all fun r0 =>
      match Sec16.applyWordL (wordOf22 t.1 t.2.1 t.2.2).toList ((t.1 : ZMod 7), (t.2.1 : ZMod 7),
          (t.2.2 : ZMod 7), (B0 : ZMod 7), (C0 : ZMod 7), (r0 : ZMod 7)) with
        | some v' => decide ((v'.1, v'.2.1, v'.2.2.1) ∈ reps2)
        | none => false

/-- **The centre at the 22 residues**: the critical point of `Cap23` with cap at most five, and
five centre places excluded by the norms. -/
def poleOK22 : Bool :=
  rep22.all fun t => Cap23.capChk t.1 t.2.1 t.2.2 &&
    Cap23.hasCritZ (t.1 : ZMod 7) (t.2.1 : ZMod 7) (t.2.2 : ZMod 7) &&
    cenChk (Cap23.capZ (t.1 : ZMod 7) (t.2.1 : ZMod 7) (t.2.2 : ZMod 7))
      (Cap23.critX (t.1 : ZMod 7) (t.2.1 : ZMod 7) (t.2.2 : ZMod 7))
      (Cap23.critY (t.1 : ZMod 7) (t.2.1 : ZMod 7) (t.2.2 : ZMod 7))

end NahmDR.Rep14
