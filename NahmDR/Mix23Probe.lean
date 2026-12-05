import NahmDR.Mix23Defs

/-!
# A look at the mixed chart, with timings

Not part of the proof. `probeMix` runs the steps of `Mix23.mixAll` for one family, one equation
and one fibre at a time (the directions `(1, x, y, z)` of the first fibre only, with
`Norm22.dirStats`), and prints the time since the start, the numbers of terms and the flags
(`Mix23.runJ`). Every line is also appended to the file `mix23_progress.txt` in the directory
where `lake` runs, so that the progress can be followed while the file is being built. The
modules `Mix23ProbeS1`, `Mix23ProbeP1`, `Mix23ProbeP2` run it for the three families.
-/

open NahmDR NahmDR.Calc NahmDR.Norm22 NahmDR.Mix23

/-- Print a line with the time since `t0`, and append it to `mix23_progress.txt`. -/
def mixNote (t0 : Nat) (s : String) : IO Unit := do
  let t ← IO.monoMsNow
  let line := s!"{t - t0} ms: {s}"
  IO.println line
  IO.FS.withFile "mix23_progress.txt" IO.FS.Mode.append fun h => h.putStrLn line

/-- The steps of `mixAll` for the family `F`: the five equations, and for each fibre the numbers
of terms, `D` and the unit check of the phase; the directions `(1, x, y, z)` (`Norm22.dirStats`)
for the first fibre only. -/
def probeMix (name : String) (dual : Bool) (F : FamData) (fibs : List (Nat × Nat)) :
    IO Unit := do
  let t0 ← IO.monoMsNow
  mixNote t0 s!"{name}: baseM {baseM F}"
  let r1 := runJ F 1
  mixNote t0 s!"{name}: j = 1: terms {r1.1}, flags {r1.2.1}"
  let r2 := runJ F 2
  mixNote t0 s!"{name}: j = 2: terms {r2.1}, flags {r2.2.1}"
  let r3 := runJ F 3
  mixNote t0 s!"{name}: j = 3: terms {r3.1}, flags {r3.2.1}"
  let r4 := runJ F 4
  mixNote t0 s!"{name}: j = 4: terms {r4.1}, flags {r4.2.1}"
  let r5 := runJ F 5
  mixNote t0 s!"{name}: j = 5: terms {r5.1}, flags {r5.2.1}"
  let G : G5 := ⟨r1.2.2, r2.2.2, r3.2.2, r4.2.2, r5.2.2⟩
  let Dc := famDc F
  for af in fibs do
    let Gf := fibG G af.1 af.2
    let Du := clearW (specAF af.1 af.2 Dc)
    let ph := phaseChk dual (specOne Gf.g1) Du
    mixNote t0 s!"{name}: fibre {af}: terms {termsOf Gf}, D {Du.length}, phase {ph}"
  match fibs with
  | [] => pure ()
  | af :: _ =>
    let Gf := fibG G af.1 af.2
    let Du := clearW (specAF af.1 af.2 Dc)
    let s := dirStats dual Gf Du [0, 1, 2, 3, 4, 5, 6]
    mixNote t0 s!"{name}: fibre {af}: 343 directions (1, x, y, z) {s}"
