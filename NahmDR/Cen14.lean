import NahmDR.Img14
import NahmDR.Jet14
import NahmDR.Div14Data

/-!
# The single-point census (Section 14): the computation, rational centres

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
For a rational E-dead centre and a shift residue, everything the single-point test needs is
computed once in the jet ring `J5 (ZMod 343)` (`Jet14`), with the second digits of
`a, b, d, B, C` as the five symbols:

* level 1 (precision `49` suffices): the centre `X₀ = H - a`, `Y₀ = b²/H - d`, the constants
  `C₁, C₂` without Teichmüller lifts (`Const14`), the binomial series, `x(s), y(s), X(s), Y(s)`,
  `G(s)` and the blocks `Ψ₁ = R₁`, `D`, `A_G`, `J₂` (`Img14`), each to six coefficients;
* level 2 (precision `343`): `F = 36/5 R² + D R A + D² J` from the truncated blocks, three
  Weierstrass rounds against the truncated `G` giving `F = Q G + c + E`, and the checks
  (`checkEnt`): the blocks vanish to the weights the test needs, `7^{⌈3 - n/3⌉} ∣ E_n`,
  `7 ∣ Q₀, Q₁, Q₂`, `49 ∣ c`, and for every second digit vector `c ≢ 0 mod 343`.

This file only computes; the semantic side is in later files. `#eval` at the end prints timings.
-/

namespace NahmDR.Cen14

open NahmDR.Jet14 NahmDR.Jet14.J5 NahmDR.Mod14 NahmDR.Img14

deriving instance DecidableEq for J5

/-- The base ring `ZMod 343`. -/
abbrev B3 : Type := ZMod (7 ^ 3)

/-- The census ring. -/
abbrev T : Type := J5 B3

/-- A unit jet's inverse (`(c(1 + t))⁻¹ = c⁻¹(1 - t + t²)`, `t³ = 0`). -/
def jinv (x : T) : T :=
  let ci := const (x.c⁻¹)
  let t := ci * x - 1
  ci * (1 - t + t * t)

/-- A census entry: matrix residues, shift residues, centre lift. -/
structure Ent where
  a : ℕ
  b : ℕ
  d : ℕ
  B : ℕ
  C : ℕ
  H : ℕ
deriving DecidableEq, Repr

/-! ## Parameters, centre, constants -/

def pa (E : Ent) : T := const (E.a : B3) + eps 0
def pb (E : Ent) : T := const (E.b : B3) + eps 1
def pd (E : Ent) : T := const (E.d : B3) + eps 2
def pB (E : Ent) : T := const (E.B : B3) + eps 3
def pC (E : Ent) : T := const (E.C : B3) + eps 4

def X0 (E : Ent) : T := const (E.H : B3) - pa E
def Y0 (E : Ent) : T := pb E * pb E * const ((E.H : B3)⁻¹) - pd E
def x0 (E : Ent) : T := X0 E * jinv (1 + X0 E)
def y0 (E : Ent) : T := Y0 E * jinv (1 + Y0 E)

def ξx (E : Ent) : T := x0 E ^ 6 - 1
def ξy (E : Ent) : T := y0 E ^ 6 - 1
def ξ1x (E : Ent) : T := (1 - x0 E) ^ 6 - 1
def ξ1y (E : Ent) : T := (1 - y0 E) ^ 6 - 1

/-- `(6b)⁻¹`. -/
def Qbi (E : Ent) : T := jinv (const 6 * pb E)
def inv6 : T := const (6 : B3)⁻¹

def c1x (E : Ent) : T := -(pa E * Qbi E)
def c11x (E : Ent) : T := Qbi E
def c2x (E : Ent) : T := (pb E * pb E - pa E * pd E) * Qbi E
def c21x (E : Ent) : T := pd E * Qbi E

/-- `C₁ ≡ (1 + c₁ₓξₓ)(1 + c₁ᵧξᵧ)(1 + c₁₁ₓξ₁ₓ)` (`Const14.πk_prod3`). -/
def C1 (E : Ent) : T := (1 + c1x E * ξx E) * ((1 + -inv6 * ξy E) * (1 + c11x E * ξ1x E))
def C2 (E : Ent) : T := (1 + c2x E * ξx E) * ((1 + -inv6 * ξ1y E) * (1 + c21x E * ξ1x E))

def κ (E : Ent) : T := -X0 E
def bi (E : Ent) : T := jinv (pb E)
def e1 (E : Ent) : T := bi E
def e2 (E : Ent) : T := -(pa E * bi E)
def e3 (E : Ent) : T := pd E * bi E
def e4 (E : Ent) : T := (pb E * pb E - pa E * pd E) * bi E

def invT (j : ℕ) : T := const ((j : B3)⁻¹)

/-- `(1 + κs)^e` to six coefficients. -/
def bsL (e κ' : T) : List T := lBs 6 (chooseR invT e) κ'

/-! ## The curve and the blocks (level 1) -/

def XsL (E : Ent) : List T := lfrac 6 (lxs 6 (x0 E)) (jinv (1 - x0 E))
def YsL (E : Ent) : List T :=
  lfrac 6 (lys 6 (y0 E) (C1 E) (bsL (e1 E) (κ E)) (bsL (e2 E) 1)) (jinv (1 - y0 E * C1 E))
def GsL (E : Ent) : List T :=
  lGc 6 (Y0 E) (C1 E) (C2 E) (bsL (e1 E) (κ E)) (bsL (e2 E) 1) (bsL (e3 E) (κ E)) (bsL (e4 E) 1)

/-- The monomial values at jets (zero exponents are skipped). -/
def evalMonR (v : ℕ → T) : ℕ → Mon → T
  | _, [] => 1
  | i, e :: es => if e = 0 then evalMonR v (i + 1) es else v i ^ e * evalMonR v (i + 1) es

/-- A polynomial at jets, coefficients reduced mod `343`. -/
def evalR (v : ℕ → T) : QPoly → T
  | [] => 0
  | (m, c) :: p => const (qmod 3 c) * evalMonR v 0 m + evalR v p

/-- The parameters as the variables `30, …, 34`. -/
def parV (E : Ent) (i : ℕ) : T :=
  if i = 30 then pa E else if i = 31 then pb E else if i = 32 then pd E else
    if i = 33 then pB E else if i = 34 then pC E else 0

/-- The part of `P` with `X^i Y^j` (variables `35`, `36`), those exponents set to `0`. -/
def pieceXY (P : QPoly) (i j : ℕ) : QPoly :=
  (P.filter fun t => t.1.getD 35 0 == i && t.1.getD 36 0 == j).map
    fun t => ((t.1.set 35 0).set 36 0, t.2)

def pieces (P : QPoly) : List (List QPoly) :=
  (List.range 5).map fun i => (List.range 5).map fun j => pieceXY P i j

def R1p : List (List QPoly) := pieces Div14.R1
def AGp : List (List QPoly) := pieces Div14.AG
def J2p : List (List QPoly) := pieces Div14.J2

/-- `X^i Y^j` along the curve, `i, j ≤ 4`. -/
def mkTab (Xs Ys : List T) : List (List (List T)) :=
  (List.range 5).map fun i => (List.range 5).map fun j => lmul 6 (lpow 6 Xs i) (lpow 6 Ys j)

/-- A block `Σ P_{ij}(a, b, d, B, C) X^i Y^j` along the curve. -/
def blockL (pc : List (List QPoly)) (v : ℕ → T) (tab : List (List (List T))) : List T :=
  (List.range 5).foldl (fun acc i => (List.range 5).foldl (fun acc j =>
    ladd 6 acc (lscale 6 (evalR v ((pc.getD i []).getD j [])) ((tab.getD i []).getD j []))) acc)
    (lC 6 0)

def DL (E : Ent) (Xs Ys : List T) : List T :=
  lsub 6 (lmul 6 (ladd 6 (lC 6 (pa E)) Xs) (ladd 6 (lC 6 (pd E)) Ys)) (lC 6 (pb E * pb E))

/-! ## Level 2 -/

/-- The first `n` coefficients of `L`, as a list of length `9`. -/
def tr9 (n : ℕ) (L : List T) : List T := (List.range 9).map fun i => if i < n then lget L i else 0

/-- `36/5 R² + D R A + D² J`. -/
def FL (R D A J : List T) : List T :=
  ladd 9 (ladd 9 (lscale 9 (const (qmod 3 (36 / 5))) (lmul 9 R R)) (lmul 9 (lmul 9 D R) A))
    (lmul 9 (lmul 9 D D) J)

/-- One Weierstrass round: `H = H_low + s³ H_high`, `q = H_high U⁻¹`, `H ← -q g_low`. -/
def wround (Ui glow : List T) (st : List T × List T × List T) : List T × List T × List T :=
  let H := st.1
  let q := lmul 9 ((List.range 9).map fun i => lget H (i + 3)) Ui
  (lsub 9 (lC 9 0) (lmul 9 q glow), ladd 9 st.2.1 q,
    ladd 9 st.2.2 ((List.range 9).map fun i => if i < 3 then lget H i else 0))

/-- `(Q, c)` with `F = Q G + c + E`. -/
def wdiv (F G : List T) : List T × List T :=
  let U := (List.range 9).map fun i => if i < 3 then lget G (i + 3) else 0
  let glow := (List.range 9).map fun i => if i < 3 then lget G i else 0
  let Ui := linv 9 U (jinv (lget G 3))
  let st := wround Ui glow (wround Ui glow (wround Ui glow (F, lC 9 0, lC 9 0)))
  (st.2.1, st.2.2)

def EL (F Q G c : List T) : List T := lsub 9 (lsub 9 F (lmul 9 Q G)) c

/-! ## The checks -/

/-- `7ᵏ ∣ z`. -/
def dv (k : ℕ) (z : B3) : Bool := z.val % 7 ^ k == 0

/-- `7ᵏ` divides the value at every second digit vector (`c + 7 Σ lᵢuᵢ + 49 Σ q uu`). -/
def jdv (k : ℕ) (x : T) : Bool :=
  dv k x.c && [x.l0, x.l1, x.l2, x.l3, x.l4].all (dv (k - 1)) &&
    [x.q00, x.q01, x.q02, x.q03, x.q04, x.q11, x.q12, x.q13, x.q14, x.q22, x.q23, x.q24, x.q33, x.q34, x.q44].all (dv (k - 2))

/-- The constant term is a unit mod `7`. -/
def unit7 (x : T) : Bool := x.c.val % 7 != 0

/-- The value does not depend on the last two symbols. -/
def indep34 (x : T) : Bool :=
  7 * x.l3 == 0 && 7 * x.l4 == 0 && 49 * x.q03 == 0 && 49 * x.q04 == 0 && 49 * x.q13 == 0 &&
    49 * x.q14 == 0 && 49 * x.q23 == 0 && 49 * x.q24 == 0 && 49 * x.q33 == 0 &&
      49 * x.q34 == 0 && 49 * x.q44 == 0

/-- For every second digit vector some `c_k ≢ 0 mod 343`. -/
def kill (c0 c1 c2 : T) : Bool :=
  indep34 c0 && indep34 c1 && indep34 c2 &&
    (List.range 7).all fun u0 => (List.range 7).all fun u1 => (List.range 7).all fun u2 =>
      evF (u0 : B3) (u1 : B3) (u2 : B3) 0 0 c0 != 0 || evF (u0 : B3) (u1 : B3) (u2 : B3) 0 0 c1 != 0 ||
        evF (u0 : B3) (u1 : B3) (u2 : B3) 0 0 c2 != 0

/-- `x · x⁻¹ = 1`. -/
def invOK (x : T) : Bool := x * jinv x == 1

/-- **All the checks for one entry.** -/
def checkEnt (E : Ent) : Bool :=
  let Xs := XsL E
  let Ys := YsL E
  let G := GsL E
  let tab := mkTab Xs Ys
  let R := blockL R1p (parV E) tab
  let A := blockL AGp (parV E) tab
  let J := blockL J2p (parV E) tab
  let D := DL E Xs Ys
  let R9 := tr9 6 R
  let D9 := tr9 5 D
  let A9 := tr9 4 A
  let J9 := tr9 5 J
  let G9 := tr9 6 G
  let F := FL R9 D9 A9 J9
  let qc := wdiv F G9
  let E9 := EL F qc.1 G9 qc.2
  -- units and inverses
  ((E.H : B3) * (E.H : B3)⁻¹ == 1) && ((6 : B3) * (6 : B3)⁻¹ == 1) &&
  ((List.range 5).all fun j => ((j + 1 : ℕ) : T) * invT (j + 1) == 1) &&
  invOK (1 + X0 E) && invOK (1 + Y0 E) && invOK (const 6 * pb E) && invOK (pb E) &&
  invOK (1 - x0 E) && invOK (1 - y0 E * C1 E) && invOK (lget G9 3) &&
  -- principal units
  jdv 1 (ξx E) && jdv 1 (ξy E) && jdv 1 (ξ1x E) && jdv 1 (ξ1y E) &&
  -- the blocks and G
  jdv 1 (lget R 0) && jdv 1 (lget R 1) && jdv 1 (lget R 2) &&
  jdv 1 (lget D 0) && jdv 1 (lget D 1) && unit7 (lget D 2) &&
  jdv 1 (lget A 0) && jdv 1 (lget J 0) && jdv 1 (lget J 1) &&
  jdv 1 (lget G 0) && jdv 1 (lget G 1) && jdv 1 (lget G 2) && unit7 (lget G 3) &&
  -- the division
  ((List.range 9).all fun n => jdv (min 3 ((11 - n) / 3)) (lget E9 n)) &&
  jdv 1 (lget qc.1 0) && jdv 1 (lget qc.1 1) && jdv 1 (lget qc.1 2) &&
  jdv 2 (lget qc.2 0) && jdv 2 (lget qc.2 1) && jdv 2 (lget qc.2 2) &&
  ((List.range 6).all fun n => lget qc.2 (n + 3) == 0) &&
  -- the verdict
  kill (lget qc.2 0) (lget qc.2 1) (lget qc.2 2)

/-- The 54 rational entries: for each E-dead matrix and shift residue, a failing centre. -/
def ratEnts : List Ent :=
  [⟨0, 6, 2, 0, 1, 5⟩,
    ⟨0, 6, 2, 0, 2, 5⟩,
    ⟨0, 6, 2, 0, 5, 5⟩,
    ⟨0, 6, 2, 1, 2, 3⟩,
    ⟨0, 6, 2, 1, 4, 5⟩,
    ⟨0, 6, 2, 3, 3, 5⟩,
    ⟨0, 6, 2, 4, 6, 5⟩,
    ⟨0, 6, 2, 6, 3, 5⟩,
    ⟨0, 6, 2, 6, 5, 5⟩,
    ⟨0, 6, 5, 0, 2, 5⟩,
    ⟨0, 6, 5, 0, 5, 5⟩,
    ⟨0, 6, 5, 0, 6, 5⟩,
    ⟨0, 6, 5, 1, 4, 5⟩,
    ⟨0, 6, 5, 1, 6, 1⟩,
    ⟨0, 6, 5, 3, 0, 5⟩,
    ⟨0, 6, 5, 4, 5, 5⟩,
    ⟨0, 6, 5, 6, 1, 5⟩,
    ⟨0, 6, 5, 6, 3, 5⟩,
    ⟨2, 6, 0, 1, 0, 5⟩,
    ⟨2, 6, 0, 2, 0, 5⟩,
    ⟨2, 6, 0, 2, 1, 5⟩,
    ⟨2, 6, 0, 3, 3, 5⟩,
    ⟨2, 6, 0, 3, 6, 3⟩,
    ⟨2, 6, 0, 4, 1, 5⟩,
    ⟨2, 6, 0, 5, 0, 5⟩,
    ⟨2, 6, 0, 5, 6, 5⟩,
    ⟨2, 6, 0, 6, 4, 5⟩,
    ⟨5, 5, 5, 0, 1, 6⟩,
    ⟨5, 5, 5, 1, 0, 6⟩,
    ⟨5, 5, 5, 2, 2, 6⟩,
    ⟨5, 5, 5, 2, 6, 6⟩,
    ⟨5, 5, 5, 3, 3, 6⟩,
    ⟨5, 5, 5, 4, 4, 6⟩,
    ⟨5, 5, 5, 4, 5, 3⟩,
    ⟨5, 5, 5, 5, 4, 6⟩,
    ⟨5, 5, 5, 6, 2, 6⟩,
    ⟨5, 6, 0, 0, 3, 3⟩,
    ⟨5, 6, 0, 1, 6, 3⟩,
    ⟨5, 6, 0, 2, 0, 3⟩,
    ⟨5, 6, 0, 3, 6, 3⟩,
    ⟨5, 6, 0, 4, 1, 3⟩,
    ⟨5, 6, 0, 5, 0, 3⟩,
    ⟨5, 6, 0, 5, 4, 3⟩,
    ⟨5, 6, 0, 6, 0, 3⟩,
    ⟨5, 6, 0, 6, 1, 1⟩,
    ⟨6, 6, 6, 0, 1, 4⟩,
    ⟨6, 6, 6, 1, 0, 4⟩,
    ⟨6, 6, 6, 1, 1, 4⟩,
    ⟨6, 6, 6, 2, 6, 4⟩,
    ⟨6, 6, 6, 4, 4, 4⟩,
    ⟨6, 6, 6, 5, 5, 4⟩,
    ⟨6, 6, 6, 5, 6, 4⟩,
    ⟨6, 6, 6, 6, 2, 4⟩,
    ⟨6, 6, 6, 6, 5, 2⟩]

/-! ## Diagnostics and timing (printed in the build log) -/

/-- The checks of `checkEnt`, by name (diagnostics only). -/
def diagEnt (E : Ent) : List (String × Bool) :=
  let Xs := XsL E
  let Ys := YsL E
  let G := GsL E
  let tab := mkTab Xs Ys
  let R := blockL R1p (parV E) tab
  let A := blockL AGp (parV E) tab
  let J := blockL J2p (parV E) tab
  let D := DL E Xs Ys
  let G9 := tr9 6 G
  let F := FL (tr9 6 R) (tr9 5 D) (tr9 4 A) (tr9 5 J)
  let qc := wdiv F G9
  let E9 := EL F qc.1 G9 qc.2
  [("H unit", (E.H : B3) * (E.H : B3)⁻¹ == 1), ("inv", invOK (1 + X0 E) && invOK (1 + Y0 E) &&
    invOK (const 6 * pb E) && invOK (pb E) && invOK (1 - x0 E) && invOK (1 - y0 E * C1 E) &&
    invOK (lget G9 3)),
   ("xi", jdv 1 (ξx E) && jdv 1 (ξy E) && jdv 1 (ξ1x E) && jdv 1 (ξ1y E)),
   ("R", jdv 1 (lget R 0) && jdv 1 (lget R 1) && jdv 1 (lget R 2)),
   ("D", jdv 1 (lget D 0) && jdv 1 (lget D 1) && unit7 (lget D 2)),
   ("A J", jdv 1 (lget A 0) && jdv 1 (lget J 0) && jdv 1 (lget J 1)),
   ("G", jdv 1 (lget G 0) && jdv 1 (lget G 1) && jdv 1 (lget G 2) && unit7 (lget G 3)),
   ("E", (List.range 9).all fun n => jdv (min 3 ((11 - n) / 3)) (lget E9 n)),
   ("Q", jdv 1 (lget qc.1 0) && jdv 1 (lget qc.1 1) && jdv 1 (lget qc.1 2)),
   ("c", jdv 2 (lget qc.2 0) && jdv 2 (lget qc.2 1) && jdv 2 (lget qc.2 2)),
   ("kill", kill (lget qc.2 0) (lget qc.2 1) (lget qc.2 2))]

#eval show IO Unit from do
  let t0 ← IO.monoMsNow
  let r := (ratEnts.take (1 + t0 % 1)).all checkEnt
  IO.println s!"checkEnt x1: {r}"
  let t1 ← IO.monoMsNow
  IO.println s!"checkEnt x1 ms: {t1 - t0}"
  match ratEnts.head? with
  | some E => IO.println s!"diag entry 0: {diagEnt E}"
  | none => pure ()
  let t2 ← IO.monoMsNow
  IO.println s!"diag ms: {t2 - t1}"

end NahmDR.Cen14
