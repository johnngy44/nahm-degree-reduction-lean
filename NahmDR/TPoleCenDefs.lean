import NahmDR.DUZDefs

/-!
# The unit census of the τ-pole rows with bound one (Section 11.24, (U))

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.24 (U),
Lemma 11.2 (iii). In the rows `E1b.n.tpole` a unit place may come with three nonunit places, so
the unit places have to be bounded by **one**. `fibOKu` is `DUZ.fibOKz` with the bound `1`:
the leaves of `Elim14.solve` on the equations stripped of their factors `D`, or their refinement
by the fourth coefficient equation, carry at most one point.

At the inverse residue `(1, 0, 0)` this holds on 320 of the 343 fibres `(J̄, K̄, R̄)`. The
exceptions are the 15 curve fibres of Theorem 16.3 (Theorem 11.16) and the eight fibres
`J̄ ∈ {3, 4}`, `K̄ ∈ {0, 1}`, `R̄ ∈ {2, 4}` (`normFib`), where one quadratic point remains; it is
excluded by the norm of `X`.
-/

namespace NahmDR.TPoleCen

open FPoly BPoly Elim14 DU14 NahmDR.DUZ

/-- The eight fibres at `(1, 0, 0)` with a quadratic unit point. -/
def normFib (B0 C0 r0 : ℕ) : Bool :=
  (B0 == 3 || B0 == 4) && (C0 == 0 || C0 == 1) && (r0 == 2 || r0 == 4)

/-- **One fibre with the bound one**, on the stripped equations. -/
def fibOKu (a0 d0 : ZMod 7) (R AG J2 VG J3 D : BP) (v : ℕ → BP) (r0 : ZMod 7) : Bool :=
  let L := solve (stripD a0 d0 D 6 (F1 R D r0)) (stripD a0 d0 D 6 (F2 J2 AG D r0))
    (stripD a0 d0 D 6 (F3 J3 VG AG D r0)) D
  boundOK 1 L || boundOK 1 (refine4 v L)

/-- **The census with the bound one at a matrix residue**, except the curve fibres and the
fibres of `normFib`. -/
def matOKu (a0 b0 d0 : ZMod 7) : Bool :=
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
      U1S.exFib (a0, b0, d0, (B0 : ZMod 7), (C0 : ZMod 7), (r0 : ZMod 7)) ||
        (normFib B0 C0 r0 ||
          fibOKu a0 d0 R AG J2 VG J3 D (vals4 a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7)) (r0 : ZMod 7))

end NahmDR.TPoleCen
