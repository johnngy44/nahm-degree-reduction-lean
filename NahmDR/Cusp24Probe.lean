import NahmDR.Cusp24Defs

/-!
# A look at the computation of the rank-one cusp, with timings

Not part of the proof. It runs the steps of `Cusp24.allChk` one at a time and prints the time
since the start, the numbers of terms and the flags. Every line is also appended to the file
`cusp24_progress.txt` in the directory where `lake` runs.

The python-flint version gives: normal forms `64`, `8002` terms; `K̃_{1,m}` (`m = 0, …, 3`)
`1, 156, 80, 15` terms; `K̃_{3,m}` (`m = 0, …, 4`) `1, 156, 2266, 14134, 12342` terms; `K₁₁`
modulo `t²` `52` terms; `Γ₃` `2585` terms; and in the classes `(H, B̄, C̄)`

* `(2, 0, 0)`: `κ₀ = -27`, `κ₁ = -99/2`, `(ū, υ₁) = (3, 5)`,
  `Γ₃ - 385/864 = 1249446989/4 η² - 10336958457/32 η - 485593437/8 t - 342653269/64 π_α
  - 73055269/8 π_z - 491934177/16 υ₂ - 105514181017/3456`;
* `(1, 3, 5)`: `κ₀ = -3/2`, `κ₁ = 3/2`, `(ū, υ₁) = (5, 5)`;
* `(5, 6, 6)`: `κ₀ = -3375/2`, `κ₁ = 7875/2`, `(ū, υ₁) = (1, 0)`.

All flags must be `true`.
-/

open NahmDR NahmDR.Calc NahmDR.Wt22 NahmDR.Cusp24

/-- Print a line with the time since `t0`, and append it to `cusp24_progress.txt`. -/
def cuNote (t0 : Nat) (s : String) : IO Unit := do
  let t ← IO.monoMsNow
  let line := s!"{t - t0} ms: {s}"
  IO.println line
  IO.FS.withFile "cusp24_progress.txt" IO.FS.Mode.append fun h => h.putStrLn line

/-- A rational number as numerator and denominator. -/
def rq (c : ℚ) : Int × Nat := (c.num, c.den)

/-- One class in detail. -/
def cuClass (t0 : Nat) (A1 A3 : QPoly × Bool) (H Bb Cb : Nat) : IO Unit := do
  let kap := stageC 1 Bb Cb A1
  let k0 := coefAt mon0 kap.1
  let k1 := coefAt monE kap.1
  let U := findU k0 k1
  let g := stepJ 2 9 (uSub U) (stageC 2 Bb Cb A3)
  let e := Univ.normalize (QPoly.sub g.1 (QPoly.const Cen22.nvC (385 / 864)))
  cuNote t0 s!"class ({H}, {Bb}, {Cb}): kappa {rq k0} {rq k1}, kap terms {kap.1.length}, U {U}, flags {kap.2} {g.2}, clsOne {clsOne A1 A3 Bb Cb}"
  let lst := e.map fun t => (wtJ t.1, rq t.2)
  cuNote t0 s!"  Gamma3 - 385/864 (weight, (numerator, denominator)): {lst}"

#eval do
  let t0 ← IO.monoMsNow
  let P := psi4s
  cuNote t0 s!"universal Psi_1, Psi_3: {(get P 1).length}, {(get P 3).length} terms"
  let p1 := nfOf (clearH (3 * 1) (chart0 (get P 1)))
  cuNote t0 s!"normal form of h^3 Psi_1: {p1.length} terms"
  let p3 := nfOf (clearH (3 * 3) (chart0 (get P 3)))
  cuNote t0 s!"normal form of h^9 Psi_3: {p3.length} terms"
  let K10 := kTil 1 0 p1
  let K11 := kTil 1 1 p1
  let K12 := kTil 1 2 p1
  let K13 := kTil 1 3 p1
  cuNote t0 s!"K~_1,m: {K10.length} {K11.length} {K12.length} {K13.length} terms; chk1 {chk1 p1 K10 K11 K12 K13}"
  let K30 := kTil 3 0 p3
  let K31 := kTil 3 1 p3
  cuNote t0 s!"K~_3,0 K~_3,1: {K30.length} {K31.length} terms"
  let K32 := kTil 3 2 p3
  cuNote t0 s!"K~_3,2: {K32.length} terms"
  let K33 := kTil 3 3 p3
  cuNote t0 s!"K~_3,3: {K33.length} terms"
  let K34 := kTil 3 4 p3
  cuNote t0 s!"K~_3,4: {K34.length} terms"
  cuNote t0 s!"shapes {shapeK 3 0 p3 K30} {shapeK 3 1 p3 K31} {shapeK 3 2 p3 K32} {shapeK 3 3 p3 K33} {shapeK 3 4 p3 K34}, orders {ordOK 1 K31} {ordOK 2 K32} {ordOK 3 K33} {ordOK 2 K34}"
  cuNote t0 s!"degree five: c5 {(c5 p3).length} terms, c5Rest {(c5Rest p3).length} terms, c5RestOK {c5RestOK p3}, c5Base {(c5Base p3).length} terms (must be 0), intOK {Deriv7.intOK (unD (c5 p3))}"
  cuNote t0 s!"chk3 {chk3 p3 K30 K31 K32 K33 K34}"
  let K := kSc 1 K11
  let G := gamP (kSc 1 K31) (kSc 2 K32) (kSc 3 K33) (kSc 2 K34)
  cuNote t0 s!"K11 mod t^2: {K.length} terms; Gamma3: {G.length} terms"
  let A1 := stageH 1 2 K
  let A3 := stageH 2 2 G
  cuNote t0 s!"H = 2: stageH {A1.1.length} {A3.1.length} terms, flags {A1.2} {A3.2}"
  cuClass t0 A1 A3 2 0 0
  let B1 := stageH 1 1 K
  let B3 := stageH 2 1 G
  cuClass t0 B1 B3 1 3 5
  let C1 := stageH 1 5 K
  let C3 := stageH 2 5 G
  cuClass t0 C1 C3 5 6 6
  for H in [1, 2, 3, 4, 5] do
    cuNote t0 s!"H = {H}: sHP {(sHP H).length} terms, sOK {sOK H}, clsH {clsH K G H}"
  cuNote t0 "done"
