import NahmDR.FamilyHTab

/-!
# Family H: the orbit classes, tables

Row E1a.H of Table 6 (Section 7 of "A complete classification of modular Nahm sums of rank two",
arXiv:2611.12868); the analogue of Proposition 6.1 for the two orbit classes of `FamilyHTab.lean`.
The proofs are in `FamilyHOrb.lean`; this file holds the computable data and the
`native_decide` checks.

Orbit `i = 1`: `τ₀ = -2`, `b₀ = 1`, `φ = X² - X - 1`; orbit `i = 2`: `τ₀ = 4`, `b₀ = -1/2`,
`φ = X² + X - 1`. Write `τ = τ₀ + π ŝ`, `B/C = b₀ + π t̂`, `1/C = π ŵ`. For `j = 2, 3`
(`D = j + 1` is the degree of `Qⱼ` in `B, C`) the polynomial

  `U = (π ŵ)^D Qⱼ(X; τ, B, C)`   (`substU`, in the variables `z₁ z₂ X ŝ t̂ ŵ π`)

decomposes as

  `U = φ S₀ + π (ŝ (φ S_s + a_s) + t̂ (φ S_t + a_t) + ŵ (φ S_w + a_w)) + π² U₂`

with `a_• = a_{•,0} + a_{•,1} X` (`decomp`; `U₂ = hiPart U`). `orb_check` verifies this identity
with the calculator, the shape of `Qⱼ`, and that all the coefficients are `7`-integral.
`lin_check`: the four residue equations `ŝ ā_{s,k} + t̂ ā_{t,k} + ŵ ā_{w,k} = 0` (`j = 2, 3`,
`k = 0, 1`) have only the trivial solution over `𝔽₇`.
-/

namespace NahmDR

namespace FamilyH

open Calc QPoly Residue7

/-! ## The substitution -/

/-- `τ₀ + π ŝ`. -/
def tauSub (τ0 : ℚ) : QPoly := add (const 7 τ0) (mul (var 7 6) (var 7 3))

/-- `b₀ + π t̂`. -/
def bSub (b0 : ℚ) : QPoly := add (const 7 b0) (mul (var 7 6) (var 7 4))

/-- `π ŵ`. -/
def wSub : QPoly := mul (var 7 6) (var 7 5)

/-- The term `c Xᵃ τᵉ B^{e_B} C^{e_C}` becomes `c Xᵃ τᵉ b^{e_B} w^{D - e_B - e_C}`. -/
def termU (D : ℕ) (τ0 b0 : ℚ) (t : Mon × ℚ) : QPoly :=
  smul t.2 (mul (pow 7 (var 7 2) (t.1.getD 2 0)) (mul (pow 7 (tauSub τ0) (t.1.getD 3 0))
    (mul (pow 7 (bSub b0) (t.1.getD 4 0)) (pow 7 wSub (D - t.1.getD 4 0 - t.1.getD 5 0)))))

def substU (D : ℕ) (τ0 b0 : ℚ) (Q : QPoly) : QPoly :=
  Q.foldr (fun t acc => add (termU D τ0 b0 t) acc) []

/-- The terms of degree `≥ 2` in `π`, divided by `π²`. -/
def hiPart (U : QPoly) : QPoly :=
  (U.filter fun t => decide (2 ≤ t.1.getD 6 0)).map fun t => (t.1.set 6 (t.1.getD 6 0 - 2), t.2)

/-- The shape of `Qⱼ`: monomials of length six, no `z₁ z₂`, degree `≤ D` in `B, C`. -/
def shapeQ (D : ℕ) (Q : QPoly) : Bool :=
  Q.all fun t => decide (t.1.length = 6) && decide (t.1.getD 0 0 = 0) &&
    decide (t.1.getD 1 0 = 0) && decide (t.1.getD 4 0 + t.1.getD 5 0 ≤ D)

/-! ## The orbit data -/

def tau0 (i : ℕ) : ℚ := if i = 1 then -2 else 4

def b0 (i : ℕ) : ℚ := if i = 1 then 1 else -1 / 2

/-- `φ = X² - X - 1` (orbit `1`), `X² + X - 1` (orbit `2`). -/
def phiQ (i : ℕ) : QPoly :=
  if i = 1 then add (pow 7 (var 7 2) 2) (sub (neg (var 7 2)) (const 7 1))
  else add (pow 7 (var 7 2) 2) (sub (var 7 2) (const 7 1))

def QH (j : ℕ) : QPoly := if j = 2 then Q2Hlit else Q3Hlit

/-- The quotients `S₀, S_s, S_t, S_w` (orbit `i`, equation `j`, index `k = 0, 1, 2, 3`), as
polynomials in `X` (variable `2` of `z₁ z₂ X ŝ t̂ ŵ π`). -/
def Slit : ℕ → ℕ → ℕ → QPoly
  | 1, 2, 0 => ofString 7
    "0 0 8 0 0 0 0 -63 2;0 0 7 0 0 0 0 -54 1;0 0 6 0 0 0 0 102 1;0 0 5 0 0 0 0 494 3;\
    0 0 4 0 0 0 0 -415 3;0 0 3 0 0 0 0 -494 3;0 0 2 0 0 0 0 102 1;0 0 1 0 0 0 0 54 1;\
    0 0 0 0 0 0 0 -63 2"
  | 1, 2, 1 => ofString 7
    "0 0 8 0 0 0 0 171 2;0 0 7 0 0 0 0 141 1;0 0 6 0 0 0 0 -401 2;0 0 5 0 0 0 0 -417 2;\
    0 0 4 0 0 0 0 455 1;0 0 3 0 0 0 0 637 2;0 0 2 0 0 0 0 -91 2;0 0 1 0 0 0 0 374 1;\
    0 0 0 0 0 0 0 643 1"
  | 1, 2, 2 => ofString 7
    "0 0 8 0 0 0 0 -162 1;0 0 7 0 0 0 0 -729 2;0 0 6 0 0 0 0 297 2;0 0 5 0 0 0 0 384 1;\
    0 0 4 0 0 0 0 -1455 2;0 0 3 0 0 0 0 -1833 2;0 0 2 0 0 0 0 -474 1;0 0 1 0 0 0 0 -2581 2;\
    0 0 0 0 0 0 0 -4429 2"
  | 1, 2, 3 => ofString 7
    "0 0 8 0 0 0 0 -189 4;0 0 7 0 0 0 0 -63 4;0 0 6 0 0 0 0 519 4;0 0 5 0 0 0 0 -123 1;\
    0 0 4 0 0 0 0 -1635 4;0 0 3 0 0 0 0 -943 4;0 0 2 0 0 0 0 -184 1;0 0 1 0 0 0 0 -1627 4;\
    0 0 0 0 0 0 0 -896 1"
  | 1, 3, 0 => ofString 7
    "0 0 12 0 0 0 0 -1377 8;0 0 11 0 0 0 0 -999 4;0 0 10 0 0 0 0 2691 4;0 0 9 0 0 0 0 1515 4;\
    0 0 8 0 0 0 0 -17215 8;0 0 7 0 0 0 0 -2341 6;0 0 6 0 0 0 0 19271 6;0 0 5 0 0 0 0 2341 6;\
    0 0 4 0 0 0 0 -17215 8;0 0 3 0 0 0 0 -1515 4;0 0 2 0 0 0 0 2691 4;0 0 1 0 0 0 0 999 4;\
    0 0 0 0 0 0 0 -1377 8"
  | 1, 3, 1 => ofString 7
    "0 0 12 0 0 0 0 4887 8;0 0 11 0 0 0 0 3987 8;0 0 10 0 0 0 0 -25029 8;0 0 9 0 0 0 0 -3305 4;\
    0 0 8 0 0 0 0 94025 12;0 0 7 0 0 0 0 -1562 3;0 0 6 0 0 0 0 -223181 24;\
    0 0 5 0 0 0 0 21889 8;0 0 4 0 0 0 0 42155 8;0 0 3 0 0 0 0 -2300 3;0 0 2 0 0 0 0 5207 12;\
    0 0 1 0 0 0 0 5549 4;0 0 0 0 0 0 0 70357 24"
  | 1, 3, 2 => ofString 7
    "0 0 12 0 0 0 0 -972 1;0 0 11 0 0 0 0 -1863 2;0 0 10 0 0 0 0 11205 2;0 0 9 0 0 0 0 4410 1;\
    0 0 8 0 0 0 0 -21045 2;0 0 7 0 0 0 0 -1823 1;0 0 6 0 0 0 0 30903 2;0 0 5 0 0 0 0 7805 2;\
    0 0 4 0 0 0 0 1120 1;0 0 3 0 0 0 0 35390 3;0 0 2 0 0 0 0 54026 3;0 0 1 0 0 0 0 89137 3;\
    0 0 0 0 0 0 0 46470 1"
  | 1, 3, 3 => ofString 7
    "0 0 12 0 0 0 0 -1377 4;0 0 11 0 0 0 0 1701 4;0 0 10 0 0 0 0 8181 4;0 0 9 0 0 0 0 -555 2;\
    0 0 8 0 0 0 0 5745 2;0 0 7 0 0 0 0 21161 2;0 0 6 0 0 0 0 19729 4;0 0 5 0 0 0 0 16019 4;\
    0 0 4 0 0 0 0 50705 4;0 0 3 0 0 0 0 140545 6;0 0 2 0 0 0 0 256303 6;0 0 1 0 0 0 0 189928 3;\
    0 0 0 0 0 0 0 403739 4"
  | 2, 2, 0 => ofString 7
    "0 0 8 0 0 0 0 -63 16;0 0 7 0 0 0 0 27 4;0 0 6 0 0 0 0 51 4;0 0 5 0 0 0 0 -247 12;\
    0 0 4 0 0 0 0 -415 24;0 0 3 0 0 0 0 247 12;0 0 2 0 0 0 0 51 4;0 0 1 0 0 0 0 -27 4;\
    0 0 0 0 0 0 0 -63 16"
  | 2, 2, 1 => ofString 7
    "0 0 8 0 0 0 0 -9 4;0 0 7 0 0 0 0 -123 16;0 0 6 0 0 0 0 179 4;0 0 5 0 0 0 0 -637 16;\
    0 0 4 0 0 0 0 -285 16;0 0 3 0 0 0 0 -13 1;0 0 2 0 0 0 0 1651 16;0 0 1 0 0 0 0 -2157 16;\
    0 0 0 0 0 0 0 1477 8"
  | 2, 2, 2 => ofString 7
    "0 0 8 0 0 0 0 -81 8;0 0 7 0 0 0 0 243 4;0 0 6 0 0 0 0 -621 4;0 0 5 0 0 0 0 357 2;\
    0 0 4 0 0 0 0 -105 2;0 0 3 0 0 0 0 351 4;0 0 2 0 0 0 0 -933 2;0 0 1 0 0 0 0 3067 4;\
    0 0 0 0 0 0 0 -8291 8"
  | 2, 2, 3 => ofString 7
    "0 0 8 0 0 0 0 297 8;0 0 7 0 0 0 0 -639 8;0 0 6 0 0 0 0 213 8;0 0 5 0 0 0 0 -72 1;\
    0 0 4 0 0 0 0 1755 8;0 0 3 0 0 0 0 -1739 8;0 0 2 0 0 0 0 677 2;0 0 1 0 0 0 0 -5171 8;\
    0 0 0 0 0 0 0 1019 1"
  | 2, 3, 0 => ofString 7
    "0 0 12 0 0 0 0 1377 128;0 0 11 0 0 0 0 -999 64;0 0 10 0 0 0 0 -2691 64;\
    0 0 9 0 0 0 0 1515 64;0 0 8 0 0 0 0 17215 128;0 0 7 0 0 0 0 -2341 96;\
    0 0 6 0 0 0 0 -19271 96;0 0 5 0 0 0 0 2341 96;0 0 4 0 0 0 0 17215 128;\
    0 0 3 0 0 0 0 -1515 64;0 0 2 0 0 0 0 -2691 64;0 0 1 0 0 0 0 999 64;0 0 0 0 0 0 0 1377 128"
  | 2, 3, 1 => ofString 7
    "0 0 12 0 0 0 0 2619 128;0 0 11 0 0 0 0 -4527 128;0 0 10 0 0 0 0 -1737 128;\
    0 0 9 0 0 0 0 -8275 64;0 0 8 0 0 0 0 71045 192;0 0 7 0 0 0 0 783 16;\
    0 0 6 0 0 0 0 -160681 384;0 0 5 0 0 0 0 -121871 384;0 0 4 0 0 0 0 119975 128;\
    0 0 3 0 0 0 0 -12545 16;0 0 2 0 0 0 0 189019 192;0 0 1 0 0 0 0 -361207 192;\
    0 0 0 0 0 0 0 1202161 384"
  | 2, 3, 2 => ofString 7
    "0 0 12 0 0 0 0 -243 16;0 0 11 0 0 0 0 567 4;0 0 10 0 0 0 0 -783 2;0 0 9 0 0 0 0 4275 8;\
    0 0 8 0 0 0 0 -9555 16;0 0 7 0 0 0 0 259 2;0 0 6 0 0 0 0 7639 8;0 0 5 0 0 0 0 3123 8;\
    0 0 4 0 0 0 0 -56125 16;0 0 3 0 0 0 0 84415 24;0 0 2 0 0 0 0 -83833 24;\
    0 0 1 0 0 0 0 169283 24;0 0 0 0 0 0 0 -190011 16"
  | 2, 3, 3 => ofString 7
    "0 0 12 0 0 0 0 -1539 16;0 0 11 0 0 0 0 -1053 16;0 0 10 0 0 0 0 12825 16;\
    0 0 9 0 0 0 0 -4065 8;0 0 7 0 0 0 0 -10187 8;0 0 6 0 0 0 0 17677 16;\
    0 0 5 0 0 0 0 -15035 16;0 0 4 0 0 0 0 54535 16;0 0 3 0 0 0 0 -130175 24;\
    0 0 2 0 0 0 0 197081 24;0 0 1 0 0 0 0 -159569 12;0 0 0 0 0 0 0 343345 16"
  | _, _, _ => []

/-- The remainders `(a₀, a₁)`, `a₀ + a₁ X`, of `A_s, A_t, A_w` (`k = 1, 2, 3`) modulo `φ`. -/
def aLit : ℕ → ℕ → ℕ → ℚ × ℚ
  | 1, 2, 1 => ((625 : ℚ), ((1875 : ℚ) / 2))
  | 1, 2, 2 => (((-4375 : ℚ) / 2), ((-6875 : ℚ) / 2))
  | 1, 2, 3 => (((-3125 : ℚ) / 4), ((-5625 : ℚ) / 4))
  | 1, 3, 1 => (((15625 : ℚ) / 6), ((109375 : ℚ) / 24))
  | 1, 3, 2 => ((46875 : ℚ), ((453125 : ℚ) / 6))
  | 1, 3, 3 => (((203125 : ℚ) / 2), ((1984375 : ℚ) / 12))
  | 2, 2, 1 => (((3125 : ℚ) / 16), ((-625 : ℚ) / 2))
  | 2, 2, 2 => (((-4375 : ℚ) / 4), ((6875 : ℚ) / 4))
  | 2, 2, 3 => (((8125 : ℚ) / 8), ((-13125 : ℚ) / 8))
  | 2, 3, 1 => (((296875 : ℚ) / 96), ((-640625 : ℚ) / 128))
  | 2, 3, 2 => (((-46875 : ℚ) / 4), ((453125 : ℚ) / 24))
  | 2, 3, 3 => (((171875 : ℚ) / 8), ((-1671875 : ℚ) / 48))
  | _, _, _ => (0, 0)

/-- `a₀ + a₁ X`. -/
def linX (a : ℚ × ℚ) : QPoly := add (const 7 a.1) (smul a.2 (var 7 2))

/-- The decomposition of `U`. -/
def decomp (i j : ℕ) (U : QPoly) : QPoly :=
  add (mul (phiQ i) (Slit i j 0))
    (add (mul (var 7 6)
        (add (mul (var 7 3) (add (mul (phiQ i) (Slit i j 1)) (linX (aLit i j 1))))
          (add (mul (var 7 4) (add (mul (phiQ i) (Slit i j 2)) (linX (aLit i j 2))))
            (mul (var 7 5) (add (mul (phiQ i) (Slit i j 3)) (linX (aLit i j 3)))))))
      (mul (pow 7 (var 7 6) 2) (hiPart U)))

/-- `7`-integrality of a rational. -/
def int7q (q : ℚ) : Bool := decide (¬ 7 ∣ q.den)

/-- All the checks for orbit `i` and equation `j` (`U` is computed once). -/
def orbCheckU (i j : ℕ) (U : QPoly) : Bool :=
  shapeQ (j + 1) (QH j) && decide (sub U (decomp i j U) = []) && FamilyT.int7B (hiPart U) &&
    FamilyT.int7B (Slit i j 0) && FamilyT.int7B (Slit i j 1) && FamilyT.int7B (Slit i j 2) &&
      FamilyT.int7B (Slit i j 3) && int7q (aLit i j 1).1 && int7q (aLit i j 1).2 &&
        int7q (aLit i j 2).1 && int7q (aLit i j 2).2 && int7q (aLit i j 3).1 &&
          int7q (aLit i j 3).2

def orbCheck (i j : ℕ) : Bool := orbCheckU i j (substU (j + 1) (tau0 i) (b0 i) (QH j))

/-- **The decompositions.** -/
theorem orb_check :
    orbCheck 1 2 = true ∧ orbCheck 1 3 = true ∧ orbCheck 2 2 = true ∧ orbCheck 2 3 = true := by
  native_decide

/-- **The residue equations have only the trivial solution.** -/
theorem lin_check (i : ℕ) (hi : i = 1 ∨ i = 2) : ∀ x y z : ZMod 7,
    x * red (aLit i 2 1).1 + y * red (aLit i 2 2).1 + z * red (aLit i 2 3).1 = 0 →
    x * red (aLit i 2 1).2 + y * red (aLit i 2 2).2 + z * red (aLit i 2 3).2 = 0 →
    x * red (aLit i 3 1).1 + y * red (aLit i 3 2).1 + z * red (aLit i 3 3).1 = 0 →
    x * red (aLit i 3 1).2 + y * red (aLit i 3 2).2 + z * red (aLit i 3 3).2 = 0 →
    x = 0 ∧ y = 0 ∧ z = 0 := by
  rcases hi with rfl | rfl <;> native_decide

end FamilyH

end NahmDR
