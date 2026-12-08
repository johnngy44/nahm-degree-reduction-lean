import NahmDR.DUZDefs

/-!
# The census of row `E1b.n.int`: definitions

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Theorem 11.3 (ii)
(`v₇(h) > 0`, integral shifts and `τ`). All places have unit letters and unit determinant, and
the residues of `(a, b, d)` are `(1, 0, τ̄)`. The stripped census (`DUZ`) of these residues
bounds every fibre by four, except the curve fibres of Theorem 16.3 and two fibres with
bound six, `cubFibs = {(1, 0, 3, 1, 3, 6), (1, 0, 5, 1, 1, 6)}`: there the elimination has the
single leaf `(X² − X + 1, G)` with `G` cubic in `Y` (`cubOK`, the cubics `GA`, `GB`), i.e. two
cubic points over `X = 3` and `X = 5`. Lemma 12.4 (`Mod9`) shows that they cannot both occur.

* `exFibN`, `matOKn`: `DUZ.matOKz` with the cubic fibres excluded as well;
* `leavesZ`, `cubOK`: the leaves of a fibre are the cubic leaf (up to reduction modulo `m`);
* `fevZ`, `bspec`: `G` at `X = a`; `certOK38 g s t`: `Y³⁸ ≡ s`, `(1 + Y)³⁸ ≡ t` modulo `g`.
-/

namespace NahmDR.NInt

open FPoly BPoly Elim14 DU14 DUZ

/-- The two cubic fibres. -/
def cubFibs : List Sec16.R6 := [(1, 0, 3, 1, 3, 6), (1, 0, 5, 1, 1, 6)]

/-- The excluded fibres: those of `U1S.exFib` and the cubic fibres. -/
def exFibN (v : Sec16.R6) : Bool := U1S.exFib v || decide (v ∈ cubFibs)

/-- **The census at a matrix residue**, on the stripped equations, except the fibres of
`exFibN`. -/
def matOKn (a0 b0 d0 : ZMod 7) : Bool :=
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
      exFibN (a0, b0, d0, (B0 : ZMod 7), (C0 : ZMod 7), (r0 : ZMod 7)) ||
        fibOKz a0 d0 R AG J2 VG J3 D (vals4 a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7)) (r0 : ZMod 7)

/-- The leaves of the stripped elimination at a fibre. -/
def leavesZ (a0 b0 d0 B0 C0 r0 : ZMod 7) : List (FP × BP) :=
  let R := stage2 B0 C0 (stage1 a0 b0 d0 cR)
  let AG := stage2 B0 C0 (stage1 a0 b0 d0 cAG)
  let J2 := stage2 B0 C0 (stage1 a0 b0 d0 cJ2)
  let VG := stage2 B0 C0 (stage1 a0 b0 d0 cVG)
  let J3 := stage2 B0 C0 (stage1 a0 b0 d0 cJ3)
  let D := Dbp a0 b0 d0
  solve (stripD a0 d0 D 6 (F1 R D r0)) (stripD a0 d0 D 6 (F2 J2 AG D r0))
    (stripD a0 d0 D 6 (F3 J3 VG AG D r0)) D

/-- Every leaf is `(X² − X + 1, G)` (the second entry modulo the first). -/
def cubOK (a0 b0 d0 B0 C0 r0 : ZMod 7) (G : BP) : Bool :=
  (leavesZ a0 b0 d0 B0 C0 r0).all fun p =>
    feq p.1 [1, 6, 1] && bzero (bred [1, 6, 1] (bsub p.2 G))

/-- The cubic of the fibre `(1, 0, 3, 1, 3, 6)`: `4X + Y + (1 + 2X)Y² + 3XY³`. -/
def GA : BP := [[0, 4], [1], [1, 2], [0, 3]]

/-- The cubic of the fibre `(1, 0, 5, 1, 1, 6)`: `4X + (1 + 4X)Y + (1 + 6X)Y² + 3XY³`. -/
def GB : BP := [[0, 4], [1, 4], [1, 6], [0, 3]]

/-- The value of a polynomial at `a ∈ 𝔽₇`. -/
def fevZ (c : FP) (a : ZMod 7) : ZMod 7 := c.foldr (fun t acc => t + a * acc) 0

/-- `G(a, Y)`. -/
def bspec (A : BP) (a : ZMod 7) : FP := A.map fun c => fevZ c a

/-- `Y³⁸ ≡ s` and `(1 + Y)³⁸ ≡ t` modulo `g`. -/
def certOK38 (g : FP) (s t : ZMod 7) : Bool :=
  feq (fmd (fpow [0, 1] 38) g) [s] && feq (fmd (fpow [1, 1] 38) g) [t]

end NahmDR.NInt
