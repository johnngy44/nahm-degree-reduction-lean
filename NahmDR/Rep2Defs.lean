import NahmDR.Rep14Defs

/-!
# Row E1b.u.int at the repeated residues: the census (Section 11)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11 (the
canonical matrix `(1, -h; -h, τ)` with integral shifts and scalar) at the two repeated residues
`(a, b, d) ≡ (1, 3, 5), (1, 5, 6)` (root of multiplicity two, local length four, critical point
`(X, Y) ≡ (1, 3)`, cap four). Only `X` and `y = Y/(1 + Y)` are global units in the canonical
setting, so the norm test of `Rep14.leavesOK` (four norms) is replaced by the test with the two
norms of `X` and `y`:

* no leaf linear in `Y` (`cenChk2`): `nc ≤ cap = 4` centre places;
* one leaf linear in `Y`, with `m` linear (`ratLeaf2`): the rational point `(c, e)` and
  `X₀ⁿᶜ cⁿᵈ`, `y₀ⁿᶜ (e/(1 + e))ⁿᵈ` both `±1` force `nc + nd ≤ 4` (`ratChk2`).

`repOK2` runs the test on the leaves of `Elim14.solve` or of `DU14.refine4` at every fibre
(`tools/canu/rep2.py` is the python version).
-/

namespace NahmDR.Rep2

open FPoly BPoly Elim14 DU14 NahmDR.Rep14

/-- `y = Y/(1 + Y)` in `𝔽₇`. -/
def ycan (Y : ZMod 7) : ZMod 7 := Y * (1 + Y)⁻¹

/-- Only centre places (the two norms). -/
def cenChk2 (cap : ℕ) (X0 Y0 : ZMod 7) : Bool :=
  (List.range (cap + 1)).all fun nc => decide (nc ≤ 4) ||
    !(pm1 (X0 ^ nc) && pm1 (ycan Y0 ^ nc))

/-- Centre places and at most one rational point `(c, e)` (the two norms). -/
def ratChk2 (cap : ℕ) (X0 Y0 c e : ZMod 7) : Bool :=
  (List.range (cap + 1)).all fun nc => (List.range 2).all fun nd => decide (nc + nd ≤ 4) ||
    !(pm1 (X0 ^ nc * c ^ nd) && pm1 (ycan Y0 ^ nc * ycan e ^ nd))

/-- A leaf with `m` linear: the point is `(ratC p, ratE p)`. -/
def ratLeaf2 (cap : ℕ) (X0 Y0 : ZMod 7) (p : FP × BP) : Bool :=
  decide ((ftr p.1).getD 1 0 ≠ 0) && decide (fev ((btr p.2).getD 1 []) (ratC p) ≠ 0) &&
    ratChk2 cap X0 Y0 (ratC p) (ratE p)

/-- **The verdict of a list of leaves** (two norms). -/
def leavesOK2 (a0 b0 d0 : ZMod 7) (L : List (FP × BP)) : Bool :=
  L.all (fun p => leafOK p && decide ((btr p.2).length ≤ 2)) &&
    match L.filter U1S.linLeaf with
    | [] => cenChk2 (Cap23.capZ a0 b0 d0) (Cap23.critX a0 b0 d0) (Cap23.critY a0 b0 d0)
    | [p] => decide ((ftr p.1).length = 2) &&
        ratLeaf2 (Cap23.capZ a0 b0 d0) (Cap23.critX a0 b0 d0) (Cap23.critY a0 b0 d0) p
    | _ => false

/-- **The census at a matrix residue** (two norms): every fibre passes on the leaves of `solve`
or on their refinement by `Ψ₄`. -/
def repOK2 (a0 b0 d0 : ZMod 7) : Bool :=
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
      leavesOK2 a0 b0 d0
          (solve (F1 R D (r0 : ZMod 7)) (F2 J2 AG D (r0 : ZMod 7)) (F3 J3 VG AG D (r0 : ZMod 7)) D) ||
        leavesOK2 a0 b0 d0
          (refine4 (vals4 a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7))
            (solve (F1 R D (r0 : ZMod 7)) (F2 J2 AG D (r0 : ZMod 7)) (F3 J3 VG AG D (r0 : ZMod 7))
              D))

/-- The centre at the two residues: cap at most four (so the norms are not needed for a
non-integral scalar). -/
def capOK2 : Bool :=
  [((1 : ℕ), (3 : ℕ), (5 : ℕ)), (1, 5, 6)].all fun t => Cap23.capChk t.1 t.2.1 t.2.2 &&
    Cap23.hasCritZ (t.1 : ZMod 7) (t.2.1 : ZMod 7) (t.2.2 : ZMod 7) &&
    decide (Cap23.capZ (t.1 : ZMod 7) (t.2.1 : ZMod 7) (t.2.2 : ZMod 7) ≤ 4)

end NahmDR.Rep2
