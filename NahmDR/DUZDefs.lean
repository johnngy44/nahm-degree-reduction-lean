import NahmDR.DU76Defs

/-!
# The determinant-unit census with the determinant stripped (zero coupling)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.3: the
census ideal is saturated by `U = XY(1 + X)(1 + Y)D`. At a residue with `b ≡ 0` the coefficient
equations `F₁, F₂, F₃` of `DU14` are divisible by powers of `D ≡ (a + X)(d + Y)`, so their
resultants vanish identically and `Elim14.solve` has no leaf. At a determinant-unit place `D` is a
unit, so the factor may be removed first: `stripD` divides by `D` while the division is exact
(the quotient `divX a (divY d A)` is computed by synthetic division and checked by `stepOK`:
`A - D Q = 0`), at most `n` times.

`matOKz` is `U1S.matOKx` with `fibOKz` (the census on the stripped equations).
-/

namespace NahmDR.DUZ

open FPoly BPoly Elim14 DU14

/-- Synthetic division by `Y + d` (coefficients in decreasing degree; untrusted). -/
def divYRev (d : ZMod 7) : ℕ → List FP → List FP
  | 0, _ => []
  | n + 1, a :: b :: rest => a :: divYRev d n (fsub b (fsmul d a) :: rest)
  | _ + 1, _ => []

/-- The quotient by `Y + d` (untrusted). -/
def divY (d : ZMod 7) (A : BP) : BP := (divYRev d A.length A.reverse).reverse

/-- The quotients of the coefficients by `X + a` (untrusted). -/
def divX (a : ZMod 7) (A : BP) : BP := A.map fun c => (fdivmod c [a, 1]).1

/-- The candidate quotient by `D = (a + X)(d + Y)`. -/
def stepQ (a0 d0 : ZMod 7) (A : BP) : BP := divX a0 (divY d0 A)

/-- The check `A = D · Q`. -/
def stepOK (D A Q : BP) : Bool := bzero (bsub A (bmul D Q))

/-- Remove the factor `D` (at most `n` times). -/
def stripD (a0 d0 : ZMod 7) (D : BP) : ℕ → BP → BP
  | 0, A => A
  | n + 1, A => if stepOK D A (stepQ a0 d0 A) then stripD a0 d0 D n (stepQ a0 d0 A) else A

/-- **One fibre**, on the stripped equations. -/
def fibOKz (a0 d0 : ZMod 7) (R AG J2 VG J3 D : BP) (v : ℕ → BP) (r0 : ZMod 7) : Bool :=
  let L := solve (stripD a0 d0 D 6 (F1 R D r0)) (stripD a0 d0 D 6 (F2 J2 AG D r0))
    (stripD a0 d0 D 6 (F3 J3 VG AG D r0)) D
  boundOK 4 L || boundOK 4 (refine4 v L)

/-- **The census at a matrix residue**, on the stripped equations, except the excluded fibres. -/
def matOKz (a0 b0 d0 : ZMod 7) : Bool :=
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
        fibOKz a0 d0 R AG J2 VG J3 D (vals4 a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7)) (r0 : ZMod 7)

end NahmDR.DUZ
