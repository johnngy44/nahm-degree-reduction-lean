import NahmDR.Norm22Defs

/-!
# A look at the normal census, with timings

Not part of the proof. For each family it runs the steps of `Norm22.famAll` one at a time on one
fibre and prints the time since the start, the numbers of terms and the flags. Every line is
also appended to the file `norm22_progress.txt` in the directory where `lake` runs, so that the
progress can be followed while the file is being built.

`tools/norm22/normal1.py` and `normal3.py` give: terms of `G₁, …, G₅` (the first components of
`postG`) `[120, 485, 1554, 3573, 6804]` (sum), `[32, 87, 194, 339, 521]` (product),
`[121, 379, 1226, 2815, 5384]` (dual sum); for each of the three fibres below, among the 343
directions `(1, x, y, z)`, 342 without a point and one with a point (statuses `0` and `1` of
`Norm22.dirStatus`). All flags must be `true`.
-/

open NahmDR NahmDR.Calc NahmDR.Norm22

/-- Print a line with the time since `t0`, and append it to `norm22_progress.txt`. -/
def probeNote (t0 : Nat) (s : String) : IO Unit := do
  let t ← IO.monoMsNow
  let line := s!"{t - t0} ms: {s}"
  IO.println line
  IO.FS.withFile "norm22_progress.txt" IO.FS.Mode.append fun h => h.putStrLn line

/-- The checks that do not depend on the family. -/
def probeBase : IO Unit := do
  let t0 ← IO.monoMsNow
  probeNote t0 s!"baseChk {baseChk}, famOfChk {famOfChk}"

/-- The steps of `famAll` for the family `F` and the fibre `(a, f)`. -/
def probeFam (name : String) (dual : Bool) (F : FamData) (a f : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  probeNote t0 s!"{name}: baseF {baseF F}"
  let e1 := eqT F 1
  probeNote t0 s!"{name}: eqT 1: {e1.1.length} terms, flag {e1.2}"
  let e2 := eqT F 2
  probeNote t0 s!"{name}: eqT 2: {e2.1.length} terms, flag {e2.2}"
  let e3 := eqT F 3
  probeNote t0 s!"{name}: eqT 3: {e3.1.length} terms, flag {e3.2}"
  let e4 := eqT F 4
  probeNote t0 s!"{name}: eqT 4: {e4.1.length} terms, flag {e4.2}"
  let e5 := eqT F 5
  probeNote t0 s!"{name}: eqT 5: {e5.1.length} terms, flag {e5.2}"
  let P1 := postG (eq1Of F e1.1)
  probeNote t0 s!"{name}: postG 1: {P1.1.length} terms, flag {P1.2}"
  let P2 := postG e2.1
  probeNote t0 s!"{name}: postG 2: {P2.1.length} terms, flag {P2.2}"
  let P3 := postG e3.1
  probeNote t0 s!"{name}: postG 3: {P3.1.length} terms, flag {P3.2}"
  let P4 := postG e4.1
  probeNote t0 s!"{name}: postG 4: {P4.1.length} terms, flag {P4.2}"
  let P5 := postG e5.1
  probeNote t0 s!"{name}: postG 5: {P5.1.length} terms, flag {P5.2}"
  let G : G5 := ⟨P1.1, P2.1, P3.1, P4.1, P5.1⟩
  let Dc := famDc F
  let Gf := fibG G a f
  let Du := clearW (specAF a f Dc)
  probeNote t0 s!"{name}: fibre ({a}, {f}): terms {termsOf Gf}, D {Du.length}"
  let ph := phaseChk dual (specOne Gf.g1) Du
  probeNote t0 s!"{name}: phaseChk {ph}"
  let s1 := dirStats dual Gf Du [0]
  probeNote t0 s!"{name}: 49 directions (1, 0, y, z): {s1}"
  let s2 := dirStats dual Gf Du [1, 2, 3, 4, 5, 6]
  probeNote t0 s!"{name}: 294 directions (1, x, y, z), x > 0: {s2}"
  let ok := fibChkN dual G Dc a f
  probeNote t0 s!"{name}: fibChkN (phase and 400 directions) {ok}"

#eval probeBase

#eval probeFam "sum" false famSum 0 2

#eval probeFam "product" false famProd 5 2

#eval probeFam "dual sum" true famDual 0 4
