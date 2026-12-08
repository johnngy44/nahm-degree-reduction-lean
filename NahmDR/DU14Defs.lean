import NahmDR.Elim14
import NahmDR.Kap14
import NahmDR.Div14Data
import NahmDR.Div14bStr
import NahmDR.Cen22Defs

/-!
# The determinant-unit census: the fibres (Proposition 14.13)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 14.13.
At a determinant-unit point with `Ψ₁ = rD³`, `Ψ₂ = Ψ₃ = 0` the divided forms give

  `F₁ = R - rD³`,  `F₂ = J₂ + rD²A_G + 36/5 r²D⁴`,
  `F₃ = J₃ + rD²V_G + 138/5 r²D⁴A_G + 2652/25 r³D⁶`,

all `0`. A *fibre* is a class of `(a, b, d, B, C, r)` modulo `7`. For each fibre the reductions
`F̄ᵢ ∈ 𝔽₇[X, Y]` are computed (`stage1`: the terms at `a₀, b₀, d₀`, as a polynomial in `B, C` with
coefficients in `𝔽₇[X, Y]`; `stage2`: at `B₀, C₀`), and `Elim14.solve` is checked to give at most
four points (`fibOK`). In six fibres `Ψ₄ = 0` is needed as well: on each leaf the universal `Ψ₄`
is evaluated in `𝔽₇[X, Y]/(m, G)` (`evL`) and the leaf is refined (`refine4`).

`matOK a₀ b₀ d₀`: all `343` fibres of the matrix residue.
-/

namespace NahmDR.DU14

open FPoly BPoly Elim14 Kap14

/-! ## The divided forms, compact -/

/-- `R`, `A_G`, `J₂`, `V_G`, `J₃` in the variables `a, b, d, B, C, X, Y` (`30, …, 36`). -/
def cR : List (List ℕ × ℚ) := compact 30 7 Div14.R1
def cAG : List (List ℕ × ℚ) := compact 30 7 Div14.AG
def cJ2 : List (List ℕ × ℚ) := compact 30 7 Div14.J2
def cVG : List (List ℕ × ℚ) := compact 30 7 Div14b.VG
def cJ3 : List (List ℕ × ℚ) := compact 30 7 Div14b.J3

/-- The universal `Ψ₄` in the variables `2, …, 29`. -/
def c4 : List (List ℕ × ℚ) := compact 2 28 (BP.psiLit 4)

/-- The shapes and the integrality of the data. -/
def dataOK : Bool :=
  shapeOK 30 7 Div14.R1 && shapeOK 30 7 Div14.AG && shapeOK 30 7 Div14.J2 &&
    shapeOK 30 7 Div14b.VG && shapeOK 30 7 Div14b.J3 && shapeOK 2 28 (BP.psiLit 4) &&
    intOK cR && intOK cAG && intOK cJ2 && intOK cVG && intOK cJ3 && intOK c4

/-! ## Specialisation -/

/-- Modify the entry `n` (padding with `d`). -/
def modD {α : Type*} (f : α → α) (d : α) : ℕ → List α → List α
  | 0, [] => [f d]
  | 0, a :: l => f a :: l
  | n + 1, [] => d :: modD f d n []
  | n + 1, a :: l => a :: modD f d n l

/-- `c Xᵏ Yˡ`. -/
def monXY (c : ZMod 7) (k l : ℕ) : BP := bshift l [fshift k [c]]

/-- Add `c Bⁱ Cʲ Xᵏ Yˡ`. -/
def addMon (c : ZMod 7) (i j k l : ℕ) (S : List (List BP)) : List (List BP) :=
  modD (fun row => modD (fun A => badd A (monXY c k l)) [] j row) [] i S

/-- The coefficient of a term at `a₀, b₀, d₀`. -/
def tcoef (a0 b0 d0 : ZMod 7) (t : List ℕ × ℚ) : ZMod 7 :=
  Residue7.red t.2 * a0 ^ t.1.getD 0 0 * b0 ^ t.1.getD 1 0 * d0 ^ t.1.getD 2 0

/-- Stage 1: the terms at `a₀, b₀, d₀`, a polynomial in `B, C` over `𝔽₇[X, Y]`. -/
def stage1 (a0 b0 d0 : ZMod 7) (L : List (List ℕ × ℚ)) : List (List BP) :=
  L.foldl (fun S t => addMon (tcoef a0 b0 d0 t) (t.1.getD 3 0) (t.1.getD 4 0) (t.1.getD 5 0)
    (t.1.getD 6 0) S) []

/-- A row at `C₀`. -/
def rowAt (C0 : ZMod 7) : List BP → BP
  | [] => []
  | A :: row => badd A (bscale [C0] (rowAt C0 row))

/-- Stage 2: at `B₀, C₀`. -/
def stage2 (B0 C0 : ZMod 7) : List (List BP) → BP
  | [] => []
  | row :: S => badd (rowAt C0 row) (bscale [B0] (stage2 B0 C0 S))

/-! ## The fibre polynomials -/

/-- `D = (a₀ + X)(d₀ + Y) - b₀²`. -/
def Dbp (a0 b0 d0 : ZMod 7) : BP := bsub (bmul [[a0, 1]] [[d0], [1]]) [[b0 * b0]]

def c36 : ZMod 7 := Residue7.red (36 / 5)
def c138 : ZMod 7 := Residue7.red (138 / 5)
def c2652 : ZMod 7 := Residue7.red (2652 / 25)

def F1 (R D : BP) (r0 : ZMod 7) : BP := bsub R (bscale [r0] (bpow D 3))

def F2 (J2 AG D : BP) (r0 : ZMod 7) : BP :=
  badd J2 (badd (bscale [r0] (bmul (bpow D 2) AG)) (bscale [c36 * r0 ^ 2] (bpow D 4)))

def F3 (J3 VG AG D : BP) (r0 : ZMod 7) : BP :=
  badd J3 (badd (bscale [r0] (bmul (bpow D 2) VG))
    (badd (bscale [c138 * r0 ^ 2] (bmul (bpow D 4) AG)) (bscale [c2652 * r0 ^ 3] (bpow D 6))))

/-! ## `Ψ₄` on a leaf -/

/-- Reduce modulo `m` and `G` (`s` an inverse of the leading coefficient of `G`). -/
def rdL (m s : FP) (G A : BP) : BP := remY m s (A.length + 1) (bred m A) G

def powL (m s : FP) (G A : BP) : ℕ → BP
  | 0 => [[1]]
  | n + 1 => rdL m s G (bmul (powL m s G A n) A)

def monL (m s : FP) (G : BP) (v : ℕ → BP) : ℕ → List ℕ → BP
  | _, [] => [[1]]
  | i, e :: es => rdL m s G (bmul (powL m s G (v i) e) (monL m s G v (i + 1) es))

/-- `[P, P·A, …, P·Aⁿ]` modulo `m` and `G`. -/
def powsAux (m s : FP) (G A : BP) : ℕ → BP → List BP
  | 0, P => [P]
  | n + 1, P => P :: powsAux m s G A n (rdL m s G (bmul P A))

/-- The power table of the variables at a leaf: row `i` is `vᵢ⁰, …, vᵢ¹²` (the exponents of `c4`
are at most `12`). -/
def powTab (m s : FP) (G : BP) (v : ℕ → BP) : List (List BP) :=
  (List.range 28).map fun i => powsAux m s G (v i) 12 [[1]]

/-- `vᵢᵉ` from the table (by `powL` if the table does not have it). -/
def tabPow (m s : FP) (G : BP) (T : List (List BP)) (v : ℕ → BP) (i e : ℕ) : BP :=
  match (T.getD i [])[e]? with
  | some P => P
  | none => powL m s G (v i) e

/-- A monomial at a leaf from the power table; zero exponents cost nothing. -/
def monT (m s : FP) (G : BP) (T : List (List BP)) (v : ℕ → BP) : ℕ → List ℕ → BP
  | _, [] => [[1]]
  | i, 0 :: es => monT m s G T v (i + 1) es
  | i, (e + 1) :: es => rdL m s G (bmul (tabPow m s G T v i (e + 1)) (monT m s G T v (i + 1) es))

/-- A compact polynomial in `𝔽₇[X, Y]/(m, G)`, with an accumulator (tail recursive: `c4` has
about 14000 terms, too deep for a non-tail recursion in the interpreter). -/
def evLAux (m s : FP) (G : BP) (T : List (List BP)) (v : ℕ → BP) :
    BP → List (List ℕ × ℚ) → BP
  | acc, [] => acc
  | acc, t :: L =>
    evLAux m s G T v (badd acc (bscale [Residue7.red t.2] (monT m s G T v 0 t.1))) L

/-- A compact polynomial in `𝔽₇[X, Y]/(m, G)` (the power table is built once per leaf). -/
def evL (m s : FP) (G : BP) (v : ℕ → BP) (L : List (List ℕ × ℚ)) : BP :=
  evLAux m s G (powTab m s G v) v [] L

/-- `P_k` modulo `7`. -/
def pk (k : ℕ) : FP := (Calc.pnc k).map fun z : ℤ => (z : ZMod 7)

/-- The universal variables `2, …, 29` at a fibre. -/
def vals4 (a0 b0 d0 B0 C0 : ZMod 7) (j : ℕ) : BP :=
  if j = 0 then Dbp a0 b0 d0 else if j = 1 then [[d0], [1]] else if j = 2 then [[-b0]] else
    if j = 3 then [[a0, 1]] else if j = 4 then [[B0]] else if j = 5 then [[C0]] else
      if j ≤ 16 then [pk (j - 6)] else if j ≤ 27 then (pk (j - 17)).map fun c => [c] else []

/-- Refine the leaves with `Ψ₄`. -/
def refine4 (v : ℕ → BP) (L : List (FP × BP)) : List (FP × BP) :=
  let L1 := L.flatMap fun p =>
    let G := btr (bred p.1 p.2)
    gcdY 200 p.1 p.2 (evL p.1 (finvMod (G.getLastD []) p.1) G v c4)
  let L2 := L1.flatMap fun p => normY 200 p.1 p.2
  let L3 := L2.flatMap (radStep 200)
  L3.flatMap fun p => normY 200 p.1 p.2

/-! ## The census -/

/-- **One fibre.** -/
def fibOK (R AG J2 VG J3 D : BP) (v : ℕ → BP) (r0 : ZMod 7) : Bool :=
  let L := solve (F1 R D r0) (F2 J2 AG D r0) (F3 J3 VG AG D r0) D
  boundOK 4 L || boundOK 4 (refine4 v L)

/-- **All fibres of a matrix residue.** -/
def matOK (a0 b0 d0 : ZMod 7) : Bool :=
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
      fibOK R AG J2 VG J3 D (vals4 a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7)) (r0 : ZMod 7)

/-- The regular residues `49a + 7b + d`. -/
def regs : List ℕ :=
  (List.range 343).filter fun n =>
    Cen22.regular ((n / 49 : ℕ) : ZMod 7) ((n / 7 % 7 : ℕ) : ZMod 7) ((n % 7 : ℕ) : ZMod 7)

/-- The census over a list of residues. -/
def chunkOK (L : List ℕ) : Bool :=
  L.all fun n => matOK ((n / 49 : ℕ) : ZMod 7) ((n / 7 % 7 : ℕ) : ZMod 7) ((n % 7 : ℕ) : ZMod 7)

end NahmDR.DU14
