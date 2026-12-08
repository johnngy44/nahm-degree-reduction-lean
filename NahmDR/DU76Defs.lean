import NahmDR.DU14Defs
import NahmDR.Thm163Res
import NahmDR.Mats76
import NahmDR.Five76

/-!
# The determinant-unit census of the uncovered simple stratum: definitions (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 14.13
on the 76 uncovered simple residues. Of their `76 · 343` fibres, 368 are curve fibres (in the
428 of Theorem 16.3) and 32 have five determinant-unit points (`five32`: a rational point and a
quartic point; the norm test of `Five76` excludes the full set). The remaining fibres are
treated by the census `DU14.fibOK` at five representatives (`reps5`), one in each orbit of the
moves `S, J, T₁` (`Thm163Res`): `wordOf` gives a word of moves taking a residue to its
representative, and `transOK` checks that every fibre which is not excluded goes to a fibre of a
representative which is not excluded (`matOKx` is the census except the excluded fibres). The
words were found by `tools/u1s/trans76.py`; nothing about them is assumed.
-/

namespace NahmDR.U1S

open FPoly BPoly Elim14 Kap14 DU14

/-- The 32 five-point fibres `(a, b, d, B, C, r)`. -/
def five32 : List Sec16.R6 := [
    (0, 1, 3, 0, 0, 5),
    (0, 1, 3, 0, 1, 5),
    (0, 1, 4, 0, 0, 5),
    (0, 1, 4, 0, 1, 5),
    (1, 6, 4, 4, 3, 1),
    (1, 6, 4, 4, 4, 1),
    (1, 6, 5, 4, 3, 1),
    (1, 6, 5, 4, 4, 1),
    (2, 2, 3, 0, 4, 3),
    (2, 2, 3, 2, 6, 4),
    (2, 5, 2, 1, 6, 2),
    (2, 5, 2, 6, 1, 2),
    (3, 1, 0, 0, 0, 5),
    (3, 1, 0, 1, 0, 5),
    (3, 2, 2, 4, 0, 3),
    (3, 2, 2, 6, 2, 4),
    (3, 4, 3, 2, 5, 3),
    (3, 4, 3, 5, 2, 3),
    (4, 1, 0, 0, 0, 5),
    (4, 1, 0, 1, 0, 5),
    (4, 6, 1, 3, 4, 1),
    (4, 6, 1, 4, 4, 1),
    (5, 3, 5, 2, 6, 3),
    (5, 3, 5, 6, 2, 3),
    (5, 5, 6, 0, 4, 3),
    (5, 5, 6, 5, 2, 2),
    (5, 6, 1, 3, 4, 1),
    (5, 6, 1, 4, 4, 1),
    (6, 2, 6, 3, 5, 4),
    (6, 2, 6, 5, 3, 4),
    (6, 5, 5, 2, 5, 2),
    (6, 5, 5, 4, 0, 3)]

/-- The excluded fibres: the curve fibres of Theorem 16.3 and the five-point fibres. -/
def exFib (v : Sec16.R6) : Bool := decide (v ∈ Sec16.fibs428) || decide (v ∈ five32)

/-- The leaves of the elimination at a fibre. -/
def fibL (a0 b0 d0 B0 C0 r0 : ZMod 7) : List (FP × BP) :=
  solve (F1 (stage2 B0 C0 (stage1 a0 b0 d0 cR)) (Dbp a0 b0 d0) r0)
    (F2 (stage2 B0 C0 (stage1 a0 b0 d0 cJ2)) (stage2 B0 C0 (stage1 a0 b0 d0 cAG)) (Dbp a0 b0 d0) r0)
    (F3 (stage2 B0 C0 (stage1 a0 b0 d0 cJ3)) (stage2 B0 C0 (stage1 a0 b0 d0 cVG))
      (stage2 B0 C0 (stage1 a0 b0 d0 cAG)) (Dbp a0 b0 d0) r0) (Dbp a0 b0 d0)

/-- **The census at a matrix residue**, except the excluded fibres. -/
def matOKx (a0 b0 d0 : ZMod 7) : Bool :=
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
      exFib (a0, b0, d0, (B0 : ZMod 7), (C0 : ZMod 7), (r0 : ZMod 7)) ||
        fibOK R AG J2 VG J3 D (vals4 a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7)) (r0 : ZMod 7)

/-- The five representatives. -/
def reps5 : List (ZMod 7 × ZMod 7 × ZMod 7) := [(0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 1), (0, 6, 0)]

/-- The words of moves to the representatives. -/
def words76 : List ((ℕ × ℕ × ℕ) × String) := [
    ((0, 1, 1), ""),
    ((0, 1, 2), ""),
    ((0, 1, 3), ""),
    ((0, 1, 4), "JT"),
    ((0, 1, 5), "JT"),
    ((0, 1, 6), "JT"),
    ((0, 2, 1), ""),
    ((0, 2, 3), "JT"),
    ((0, 3, 1), "JTSTST"),
    ((0, 3, 5), "STST"),
    ((0, 4, 1), "STSTST"),
    ((0, 4, 5), "STSTSJ"),
    ((0, 5, 1), "SJ"),
    ((0, 5, 3), "JTSJ"),
    ((0, 6, 0), ""),
    ((0, 6, 1), "SJ"),
    ((0, 6, 6), "STST"),
    ((1, 1, 0), "S"),
    ((1, 1, 1), "J"),
    ((1, 1, 2), "TSJ"),
    ((1, 2, 0), "S"),
    ((1, 2, 5), "TSJ"),
    ((1, 3, 0), "SJTSTST"),
    ((1, 3, 3), "SJTSTSJ"),
    ((1, 4, 0), "TSTST"),
    ((1, 4, 3), "SJTST"),
    ((1, 5, 0), "J"),
    ((1, 5, 5), "T"),
    ((1, 6, 0), "J"),
    ((1, 6, 2), "T"),
    ((1, 6, 3), "T"),
    ((1, 6, 4), "T"),
    ((1, 6, 5), "J"),
    ((1, 6, 6), "J"),
    ((2, 1, 0), "S"),
    ((2, 1, 1), "STSJ"),
    ((2, 2, 3), "TST"),
    ((2, 5, 2), "TSJT"),
    ((2, 6, 1), "ST"),
    ((2, 6, 2), "JTS"),
    ((3, 1, 0), "S"),
    ((3, 1, 5), "TSJT"),
    ((3, 2, 0), "SJT"),
    ((3, 2, 2), "TTS"),
    ((3, 3, 1), "JTSTSJ"),
    ((3, 3, 4), "TST"),
    ((3, 4, 1), "JTST"),
    ((3, 4, 3), "TS"),
    ((3, 5, 0), "SJTSJ"),
    ((3, 5, 3), "TTST"),
    ((3, 6, 1), "ST"),
    ((3, 6, 5), "STTST"),
    ((4, 1, 0), "SJT"),
    ((4, 3, 3), "TTS"),
    ((4, 3, 4), "TSJT"),
    ((4, 4, 4), "TTST"),
    ((4, 4, 5), "TSJ"),
    ((4, 6, 1), "ST"),
    ((5, 1, 0), "SJT"),
    ((5, 1, 3), "STSJT"),
    ((5, 2, 1), "STSJ"),
    ((5, 2, 5), "TSJT"),
    ((5, 3, 0), "TST"),
    ((5, 3, 5), "JTS"),
    ((5, 4, 0), "TSTSJ"),
    ((5, 4, 4), "STSJ"),
    ((5, 5, 1), "ST"),
    ((5, 5, 6), "TSJ"),
    ((5, 6, 1), "SJ"),
    ((5, 6, 3), "TTST"),
    ((6, 1, 0), "SJT"),
    ((6, 1, 6), "TS"),
    ((6, 2, 6), "TTST"),
    ((6, 5, 5), "STSJ"),
    ((6, 6, 0), "TST"),
    ((6, 6, 1), "SJ")]

/-- The word of a residue. -/
def wordOf (a b d : ℕ) : String :=
  match words76.find? (fun e => decide (e.1 = (a, b, d))) with
  | some e => e.2
  | none => ""

/-- **The transport check.** -/
def transOK : Bool :=
  mats76.all fun M => (List.range 7).all fun B0 => (List.range 7).all fun C0 =>
    (List.range 7).all fun r0 =>
      exFib ((M.a : ZMod 7), (M.b : ZMod 7), (M.d : ZMod 7), (B0 : ZMod 7), (C0 : ZMod 7),
          (r0 : ZMod 7)) ||
        (match Sec16.applyWordL (wordOf M.a M.b M.d).toList ((M.a : ZMod 7), (M.b : ZMod 7),
            (M.d : ZMod 7), (B0 : ZMod 7), (C0 : ZMod 7), (r0 : ZMod 7)) with
          | some v' => decide ((v'.1, v'.2.1, v'.2.2.1) ∈ reps5) && !exFib v'
          | none => false)

/-- **The five-point check** at the 32 fibres. -/
def five32OK : Bool :=
  five32.all fun v => fiveOK (fibL v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2)

end NahmDR.U1S
