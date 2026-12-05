import NahmDR.Sec16H

/-!
# A light diagnostic for the half-shift census (not part of the proof)

For the families `famHS 0` and `famHS3 0 0 0 0 0 0 0`: the generic checks one by one, phase A,
the rows free of `x₆`, the lengths of the monomials, and the directions with entries `0, 1`.
-/

namespace NahmDR.Sec16

open Calc QPoly Univ Deriv7 FPoly Top5 Cen22 Trunc22

/-- The value lists of length `n` with entries `0, 1`. -/
def vals01 : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => [0, 1].flatMap fun x => (vals01 n).map fun l => x :: l

/-- Fix the scaled coordinates `ss` to the values `cs` (as `fixDir` of `Sec16XSem.lean`). -/
def fixDirL : List ℕ → List ℕ → G4 → G4
  | s :: ss, c :: cs, H => fixDirL ss cs (H.map (Norm22.sv s c))
  | _, _, H => H

/-- The checks of `postGU`, one by one. -/
def postParts (uv : ℕ) (e : QPoly) : List Bool :=
  let RW := uFix uv (L2X ex7) (cancelXW (substVar 1 (xC 26) (truncL (L2X ex7) e)))
  let Rq := substAll (subsPiX ex7) RW
  let Rp := cut36 Rq
  let G := lowerD 1 Rp
  [intOK e, Norm22.varsOK vsRWU RW, cut36OK Rq, decide (normalize (sub Rp (mul (xC 2) G)) = []),
    intOK G]

/-- The monomial lengths occurring in `p`. -/
def lens (p : QPoly) : List ℕ := (p.map fun t => t.1.length).dedup

/-- The light summary of a half-shift family. -/
def probeHL (uv : ℕ) (dual : Bool) (F : Fam16) (flat : List (List ℕ)) (k : ℕ) : List String :=
  let e1 := eqPX ex7 F 1
  let e2 := eqPX ex7 F 2
  let e3 := eqPX ex7 F 3
  let e4 := eqPX ex7 F 4
  let P0 := postGU uv (e0Of F e1.1)
  let P1 := postGU uv e2.1
  let P2 := postGU uv e3.1
  let P3 := postGU uv e4.1
  let H := fibGW ⟨P0.1, P1.1, P2.1, P3.1⟩ 0 0
  let Du := Norm22.clearW (Norm22.specAF 0 0 (famDc F))
  let H' := (H.map (Norm22.sv 6 0)).map (Norm22.sv 9 1)
  let res := (vals01 5).map fun cs =>
    let H2 := fixDirL ssH cs H'
    let bt := buildHG dual H2 Du
    let sh4 := [shOK H2.g1, shOK H2.g2, shOK H2.g3, shOK Du]
    let ok := decide (cs ∈ flat) || (sh4.all id &&
      chkW bt k [sh H2.g1, sh H2.g2, sh H2.g3] [Cen22.vX, Norm22.unit1 dual, sh Du])
    (cs, ok, sh4, bt.ok, (bt.fin.map List.length).getD 0)
  let bad := res.filter fun e => !e.2.1
  [s!"layout {layoutChk ex7}, base {baseF F}, mid {midAll}, eqs {(e1.2, e2.2, e3.2, e4.2)}",
    s!"post0 {postParts uv (e0Of F e1.1)}, post1 {postParts uv e2.1}",
    s!"post2 {postParts uv e3.1}, post3 {postParts uv e4.1}",
    s!"phase {phaseChkX dual ss7 H Du}, free of x6 {(Norm22.varsOK vsNo6 H.g1,
      Norm22.varsOK vsNo6 H.g2, Norm22.varsOK vsNo6 H.g3, Norm22.varsOK vsNo6 Du)}",
    s!"lengths {(lens H'.g1, lens H'.g2, lens H'.g3, lens Du)}, sizes {(H'.g1.length,
      H'.g2.length, H'.g3.length)}",
    s!"01-directions failing {bad.length} of {res.length}, first {bad.take 3}"]

#eval probeHL 7 true (famHS 0) [] 4

#eval probeHL 7 false (famHS3 0 0 0 0 0 0 0) flat3 4

end NahmDR.Sec16
