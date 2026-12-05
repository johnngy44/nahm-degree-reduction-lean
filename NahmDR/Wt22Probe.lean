import NahmDR.Wt22Defs

/-!
# A look at the weighted forms of Section 22.2, with timings

Not part of the proof. It runs the steps of `Wt22.wtChk j` for `j = 1, 2, 3, 4` one at a time
and prints the time since the start of each `j`, the numbers of terms and the flags. Every line
is also appended to the file `wt22_progress.txt` in the directory where `lake` runs, so that the
progress can be followed while the file is being built.

`tools/wt22/wt4.py` gives, for `j = 1, 2, 3, 4`: universal `Ψⱼ` `28, 268, 2197, 13991` terms;
`chartW j` `83, 1370, 11341, 58734`; normal form `55 + 9, 767 + 231, 5661 + 2341,
27074 + 13471`; `formC j` in normal form `18, 140, 728, 2712`. All flags must be `true` and the
largest exponent of `1/h` must be `0`.
-/

open NahmDR NahmDR.Calc NahmDR.Wt22

/-- Print a line with the time since `t0`, and append it to `wt22_progress.txt`. -/
def wtNote (t0 : Nat) (s : String) : IO Unit := do
  let t ← IO.monoMsNow
  let line := s!"{t - t0} ms: {s}"
  IO.println line
  IO.FS.withFile "wt22_progress.txt" IO.FS.Mode.append fun h => h.putStrLn line

/-- The steps of `wtChk j`. -/
def probeW (j : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let p := get psi4s j
  wtNote t0 s!"j = {j}: universal Psi {p.length} terms, midChk {Cen22.midChk p}, divDOK {divDOK p}, intOK {Deriv7.intOK p}"
  let c0 := chart0 p
  wtNote t0 s!"j = {j}: chart0 {c0.length} terms"
  let cw := clearH (3 * j) c0
  wtNote t0 s!"j = {j}: chartW {cw.length} terms, largest exponent of 1/h {Univ.maxExp 26 cw}"
  let r := normY cw
  wtNote t0 s!"j = {j}: normY {r.1.length} + {r.2.length} terms"
  let n := QPoly.add r.1 (QPoly.mul wY0 r.2)
  let f := formC j
  wtNote t0 s!"j = {j}: formC {f.length} terms"
  let c := nfOf f
  wtNote t0 s!"j = {j}: normal form of formC {c.length} terms"
  let e := Univ.normalize (QPoly.sub n c)
  wtNote t0 s!"j = {j}: E {e.length} terms, wtGE {wtGE (2 * j + 1) e}, hasD {hasD e}, uvLE {uvLE (j + 1) e}, intOK {Deriv7.intOK n} {Deriv7.intOK c} {Deriv7.intOK e}, varsOK {Norm22.varsOK varsW n} {Norm22.varsOK varsW c}"

#eval do
  let t0 ← IO.monoMsNow
  wtNote t0 s!"baseW {baseW}"
  probeW 1
  probeW 2
  probeW 3
  probeW 4
