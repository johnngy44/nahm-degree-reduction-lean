import NahmDR.DUZDefs

/-!
# The eight fibres with a quadratic unit point (Section 11.24, the norm of `X`)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.24. At the
inverse residue `(1, 0, 0)` the eight fibres `J̄ ∈ {3, 4}`, `K̄ ∈ {0, 1}`, `R̄ ∈ {2, 4}`
(`TPoleCen.normFib`) are not curve fibres, and the elimination `Elim14.solve` on the stripped
equations leaves one leaf, with two points: the coordinate `X` is a root of `X² + 5X + 3`
(`R̄ = 2`) or of `X² + 4X + 5` (`R̄ = 4`).

`fibOKn q` is the check of one fibre: the leaves carry at most two points, and the modulus of
every leaf is `q`. `matOKn q r0` runs over the four fibres `(J̄, K̄)` with `R̄ = r0`.
-/

namespace NahmDR.TPoleCen

open FPoly BPoly Elim14 DU14 NahmDR.DUZ

/-- The quadratic `X² + bX + c`. -/
def nq (b c : ℕ) : FP := [(c : ZMod 7), (b : ZMod 7), ((1 : ℕ) : ZMod 7)]

/-- **One fibre with a quadratic leaf**, on the stripped equations: at most two points, and the
modulus of every leaf is `q`. -/
def fibOKn (q : FP) (a0 d0 : ZMod 7) (R AG J2 VG J3 D : BP) (r0 : ZMod 7) : Bool :=
  let L := solve (stripD a0 d0 D 6 (F1 R D r0)) (stripD a0 d0 D 6 (F2 J2 AG D r0))
    (stripD a0 d0 D 6 (F3 J3 VG AG D r0)) D
  boundOK 2 L && L.all fun p => feq p.1 q

/-- **The four fibres `J̄ ∈ {3, 4}`, `K̄ ∈ {0, 1}` with the scalar residue `r0`.** -/
def matOKn (q : FP) (r0 : ℕ) (a0 b0 d0 : ZMod 7) : Bool :=
  let SR := stage1 a0 b0 d0 cR
  let SA := stage1 a0 b0 d0 cAG
  let SJ2 := stage1 a0 b0 d0 cJ2
  let SV := stage1 a0 b0 d0 cVG
  let SJ3 := stage1 a0 b0 d0 cJ3
  let D := Dbp a0 b0 d0
  ([3, 4] : List ℕ).all fun B0 => ([0, 1] : List ℕ).all fun C0 =>
    let R := stage2 (B0 : ZMod 7) (C0 : ZMod 7) SR
    let AG := stage2 (B0 : ZMod 7) (C0 : ZMod 7) SA
    let J2 := stage2 (B0 : ZMod 7) (C0 : ZMod 7) SJ2
    let VG := stage2 (B0 : ZMod 7) (C0 : ZMod 7) SV
    let J3 := stage2 (B0 : ZMod 7) (C0 : ZMod 7) SJ3
    fibOKn q a0 d0 R AG J2 VG J3 D (r0 : ZMod 7)

end NahmDR.TPoleCen
