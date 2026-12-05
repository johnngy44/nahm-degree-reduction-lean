import NahmDR.BP24Defs

/-!
# A look at the boundary-pair computations, with timings

Not part of the proof. Prints, with the time since the start, the numbers of terms and the
checks of `BP24Defs`, and appends every line to `bp24_progress.txt` in the directory where `lake`
runs. Python (`tools/bp24/acomp2.py`, `base2.py`): `KA j` has 998, 5368, 19426 terms for
`j = 2, 3, 4`, all of weight `2j`; the base before division has 232, 819, 2121 terms for `z = 0`
and 4337 for `z = −1`, `j = 4`; every base term contains `t^{2j} u τ`. The first run (with
46-variable monomials and re-sorting after every product) took 18 s and 351 s for `KA 2`, `KA 3`
and 2192 s for the base of `E₂`, `z = −1`.
-/

open NahmDR NahmDR.Calc NahmDR.Deriv7 NahmDR.BP

def bpNote (t0 : Nat) (s : String) : IO Unit := do
  let t ← IO.monoMsNow
  let line := s!"{t - t0} ms: {s}"
  IO.println line
  IO.FS.withFile "bp24_progress.txt" IO.FS.Mode.append fun h => h.putStrLn line

def probeKA (j : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let p := psiLit j
  bpNote t0 s!"j = {j}: psiLit {p.length} terms"
  let s1 := KA1 j
  bpNote t0 s!"j = {j}: KA1 {s1.1.length} terms, flag {s1.2}"
  let s2 := substA (2 * j) 4 sDA s1
  bpNote t0 s!"j = {j}: after D {s2.1.length} terms, flag {s2.2}"
  let s3 := substAC (2 * j) 5 sYA s2
  bpNote t0 s!"j = {j}: KA {s3.1.length} terms, flag {s3.2}, ordOK {ordOK j s3.1}"

def probeBase (z i : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let p := baseE z i
  let j := i + 1
  bpNote t0 s!"z = {z}, E{i}: base {p.length} terms, baseOK {baseOK j p}, intOK {intOK p}, kbar {(kbar j p).length} terms"

#eval probeKA 1
#eval probeKA 2
#eval probeBase 0 0
#eval probeBase 1 0
#eval probeBase 0 1
#eval probeBase 1 1
#eval probeKA 3
#eval probeBase 0 2
#eval probeBase 1 2
#eval probeKA 4
#eval probeBase 0 3
#eval probeBase 1 3
