import NahmDR.Rep14Defs
import NahmDR.DUZDefs

/-!
# Row U1.bzero.int: the census (Section 12)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 12 (finite
zero-coupling residue fibres), at the 49 residues `(a₀, 0, d₀)` of the matrix.

* A place with a small determinant lies over the rank-zero centre `(X, Y) ≡ (-a₀, -d₀)`
  (Lemma 12.1), and there are at most four of them (`B0Loc.rank_zero_count`, from the Nahm
  equations alone). A centre exists only if `a₀, d₀ ∉ {0, 1}`.
* The moves `S, J, T₁` take every fibre to a fibre of one of eleven representatives (`wordsB`,
  `transOKB`): `(1, 0, d)` (no centre: the census of `NInt`), and the four representatives with a
  centre `(2, 0, 2)`, `(2, 0, 3)`, `(3, 0, 3)`, `(3, 0, 5)`.
* At a representative with a centre the determinant-unit places lie on the leaves of the
  stripped elimination (`DUZ.stripD`, `Elim14.solve`) or of its refinement by `Ψ₄`
  (`DU14.refine4`). `leavesOKb` checks that the leaves are good and that the leaves which can
  carry points (`ptLeaf`: not constant in `Y`) are
  - none: then all places are centre places, at most four;
  - one leaf with `m` and `G` linear, i.e. one rational point `(c, e)`: four centre places and
    the point are excluded by the norms (`Rep14.ratLeaf 4`);
  - only at `(2, 0, 2)`, where the number of centre places is even (Lemma 12.2, `par`):
    one leaf with `m` and `G` quadratic and `m` irreducible with roots `x, x'`, `x + x' ≠ 0`
    (`quadChk`: the norm of `X` forces as many places over `x` as over `x'`, and then
    `X₀ⁿᶜ (x x')ⁱ = ±1` fails for `nc = 2, 4`), or two leaves with a rational point each
    (`rat2Chk`).

`tools/bzero/mirror_b.py` is the python version of `matOKb`; `tools/bzero/words_b.py` finds the
words.
-/

namespace NahmDR.BZ

open FPoly BPoly Elim14 DU14 DUZ

/-! ## The leaves -/

/-- A leaf that can carry points: `G` is not constant in `Y`. -/
def ptLeaf (p : FP × BP) : Bool := decide (2 ≤ (btr p.2).length)

/-- A leaf with `m` and `G` linear. -/
def isRat (p : FP × BP) : Bool :=
  decide ((ftr p.1).length = 2) && decide ((btr p.2).length = 2)

/-- The leading coefficients of a leaf with `m` and `G` linear do not vanish. -/
def ratNZ (p : FP × BP) : Bool :=
  decide ((ftr p.1).getD 1 0 ≠ 0) &&
    decide (Rep14.fev ((btr p.2).getD 1 []) (Rep14.ratC p) ≠ 0)

/-- Two rational points `(c₁, e₁)`, `(c₂, e₂)` and an even number `nc ≤ 4` of centre places. -/
def rat2Chk (X0 Y0 c1 e1 c2 e2 : ZMod 7) : Bool :=
  [0, 2, 4].all fun nc => (List.range 2).all fun n1 => (List.range 2).all fun n2 =>
    decide (nc + n1 + n2 ≤ 4) ||
      !(Rep14.pm1 (X0 ^ nc * (c1 ^ n1 * c2 ^ n2)) &&
        Rep14.pm1 ((1 + X0) ^ nc * ((1 + c1) ^ n1 * (1 + c2) ^ n2)) &&
        Rep14.pm1 (Y0 ^ nc * (e1 ^ n1 * e2 ^ n2)) &&
        Rep14.pm1 ((1 + Y0) ^ nc * ((1 + e1) ^ n1 * (1 + e2) ^ n2)))

/-- A leaf with `m = m₀ + m₁ X + m₂ X²` irreducible, `m₁ ≠ 0`, and `G` quadratic in `Y`; with
`n = m₀/m₂` (the product of the two roots), `X₀ⁿᶜ nⁱ ≠ ±1` for `nc = 2, 4` and `i = 1, 2`. -/
def quadChk (X0 : ZMod 7) (p : FP × BP) : Bool :=
  decide ((ftr p.1).length = 3) && decide ((btr p.2).length = 3) &&
    decide ((ftr p.1).getD 2 0 ≠ 0) && decide ((ftr p.1).getD 1 0 ≠ 0) &&
    decide ((ftr p.1).getD 0 0 ≠ 0) &&
    (List.range 7).all (fun c => decide (Rep14.fev (ftr p.1) (c : ZMod 7) ≠ 0)) &&
    [2, 4].all fun nc => [1, 2].all fun i =>
      !Rep14.pm1 (X0 ^ nc * ((ftr p.1).getD 0 0 * ((ftr p.1).getD 2 0)⁻¹) ^ i)

/-- **The verdict of a list of leaves** at a centre `(X₀, Y₀)`; `par`: the number of centre
places is even. -/
def leavesOKb (par : Bool) (X0 Y0 : ZMod 7) (L : List (FP × BP)) : Bool :=
  L.all leafOK &&
    match L.filter ptLeaf with
    | [] => true
    | [p] => (isRat p && Rep14.ratLeaf 4 X0 Y0 p) || (par && quadChk X0 p)
    | [p, q] => par && isRat p && isRat q && ratNZ p && ratNZ q &&
        rat2Chk X0 Y0 (Rep14.ratC p) (Rep14.ratE p) (Rep14.ratC q) (Rep14.ratE q)
    | _ => false

/-! ## The census -/

/-- **One fibre**: the leaves of the stripped elimination, or their refinement by `Ψ₄`. -/
def fibOKb (par : Bool) (a0 d0 : ZMod 7) (R AG J2 VG J3 D : BP) (v : ℕ → BP) (r0 : ZMod 7) :
    Bool :=
  let L := solve (stripD a0 d0 D 6 (F1 R D r0)) (stripD a0 d0 D 6 (F2 J2 AG D r0))
    (stripD a0 d0 D 6 (F3 J3 VG AG D r0)) D
  leavesOKb par (-a0) (-d0) L || leavesOKb par (-a0) (-d0) (refine4 v L)

/-- **The census at a matrix residue** with centre `(-a₀, -d₀)`. -/
def matOKb (par : Bool) (a0 b0 d0 : ZMod 7) : Bool :=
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
      fibOKb par a0 d0 R AG J2 VG J3 D (vals4 a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7))
        (r0 : ZMod 7)

/-! ## The representatives and the moves -/

/-- The eleven representatives: four with a centre, and `(1, 0, d)`. -/
def repsB : List (ZMod 7 × ZMod 7 × ZMod 7) :=
  [(2, 0, 2), (2, 0, 3), (3, 0, 3), (3, 0, 5), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3),
    (1, 0, 4), (1, 0, 5), (1, 0, 6)]

/-- The words of moves from `(a₀, 0, d₀)` to the representatives (`tools/bzero/words_b.py`). -/
def wordsB : List ((ℕ × ℕ) × String) := [
    ((0, 0), "J"), ((0, 1), "S"), ((0, 2), "J"), ((0, 3), "J"), ((0, 4), "J"), ((0, 5), "J"),
    ((0, 6), "J"), ((1, 0), ""), ((1, 1), ""), ((1, 2), ""), ((1, 3), ""), ((1, 4), ""),
    ((1, 5), ""), ((1, 6), ""), ((2, 0), "SJ"), ((2, 1), "S"), ((2, 2), ""), ((2, 3), ""),
    ((2, 4), "STT"), ((2, 5), "JT"), ((2, 6), "ST"), ((3, 0), "SJ"), ((3, 1), "S"),
    ((3, 2), "S"), ((3, 3), ""), ((3, 4), "STT"), ((3, 5), ""), ((3, 6), "ST"), ((4, 0), "SJ"),
    ((4, 1), "S"), ((4, 2), "TT"), ((4, 3), "TT"), ((4, 4), "TSTJ"), ((4, 5), "TJ"),
    ((4, 6), "TJ"), ((5, 0), "SJ"), ((5, 1), "S"), ((5, 2), "SJT"), ((5, 3), "S"),
    ((5, 4), "STJ"), ((5, 5), "J"), ((5, 6), "SJ"), ((6, 0), "SJ"), ((6, 1), "S"),
    ((6, 2), "T"), ((6, 3), "T"), ((6, 4), "STJ"), ((6, 5), "J"), ((6, 6), "J")]

def wordOfB (a d : ℕ) : String :=
  match wordsB.find? (fun e => decide (e.1 = (a, d))) with
  | some e => e.2
  | none => ""

/-- **The transport check**: every fibre of a residue `(a₀, 0, d₀)` goes to a fibre of a
representative. -/
def transOKB : Bool :=
  (List.range 7).all fun a0 => (List.range 7).all fun d0 => (List.range 7).all fun B0 =>
    (List.range 7).all fun C0 => (List.range 7).all fun r0 =>
      match Sec16.applyWordL (wordOfB a0 d0).toList ((a0 : ZMod 7), (0 : ZMod 7),
          (d0 : ZMod 7), (B0 : ZMod 7), (C0 : ZMod 7), (r0 : ZMod 7)) with
        | some v' => decide ((v'.1, v'.2.1, v'.2.2.1) ∈ repsB)
        | none => false

end NahmDR.BZ
