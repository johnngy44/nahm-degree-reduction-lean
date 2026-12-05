import NahmDR.T1Defs
import NahmDR.T1Lit5
import NahmDR.BPPsi

/-!
# Timing probe for the `T₁` transport checks (throwaway diagnostics)

Not imported by anything. Interpreted runs of `t1Chk1` on `Ψ₁`, `t1Chk 2`, `t1Chk 3` on
`Ψ₂, Ψ₃` (the parsed literals of `BPPsi.lean`), the parse of the fifth part of `Ψ₅`, and
`t1Chk 5` on one class of `Ψ₅` (the 1001 terms with `Y`-exponents `(1, 0, …, 0)`).
Python mirror (`tools/t1/t1ref.py`): about `1.1·10⁴`, `2.0·10⁵`, `2.8·10⁶` and `3.4·10⁶`
elementary steps.
-/

namespace NahmDR.T1

open Calc QPoly Univ

#eval show IO Unit from do
  let t0 ← IO.monoMsNow
  IO.println s!"seqOK: {seqOK origT} {seqOK starT}"
  IO.println s!"t1Chk1 psi1: {t1Chk1 (BP.psiLit 1)}"
  let t1 ← IO.monoMsNow
  IO.println s!"ms: {t1 - t0}"
  IO.println s!"t1Chk 2 psi2: {t1Chk 2 (BP.psiLit 2)}"
  let t2 ← IO.monoMsNow
  IO.println s!"ms: {t2 - t1}"
  IO.println s!"t1Chk 3 psi3: {t1Chk 3 (BP.psiLit 3)}"
  let t3 ← IO.monoMsNow
  IO.println s!"ms: {t3 - t2}"
  let P5 := psi5Part 5
  IO.println s!"psi5Part 5 terms: {P5.length}"
  let t4 ← IO.monoMsNow
  IO.println s!"parse ms: {t4 - t3}"
  let C := P5.filter fun t => t.1.drop 19 == [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  IO.println s!"class terms: {C.length}"
  IO.println s!"t1Chk 5 class: {t1Chk 5 C}"
  let t5 ← IO.monoMsNow
  IO.println s!"ms: {t5 - t4}"

end NahmDR.T1
