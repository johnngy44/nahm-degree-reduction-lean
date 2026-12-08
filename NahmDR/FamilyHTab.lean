import NahmDR.FamilyHQ
import NahmDR.QuintTTab

/-!
# Family H: the residue tables

Row E1a.H of Table 6 (Section 7 of "A complete classification of modular Nahm sums of rank two",
arXiv:2611.12868). This file holds the computable definitions and the `native_decide` tables for
family H; their meaning is proved in `FamilyHCert.lean` (kept apart so that the tables are not
recomputed when the proofs change).

* `24 l² F_H = GH24l(τ, l B, l C, l) - 24 r l² D_N³` coefficientwise (`GH24l`, `D3f`). The
  reductions modulo seven of the members of the pencil spanned by `GH24l` and `D_N³` are
  `pencilL` (`ρ ∈ 𝔽₇` gives `G - ρ D³`, `none` gives `D³`); `l̄ = 1` in the integral chart and
  `l̄ = 0` (the top forms) in the shift-pole chart.
* `mkCertH`, `certOKH`: gcd certificates as in `FPoly`, now also splitting off `X - 1`.
* `int_tab`: integral chart. For every residue class of `(τ, B, C)` and every member of the pencil,
  a common divisor of the member and `Q̄₂` coprime to `X, X ± 1` has degree `≤ 4`.
* `caseI_tab`: shift-pole chart. For every `(τ̄, B̂̄, Ĉ̄)` with `(B̂̄, Ĉ̄) ≠ 0` and every member of
  the pencil of top forms, the stripped gcd with the top forms of `Q₂, Q₃` has degree `≤ 4`, or
  every candidate for `μ̄` has a cube factor (`candOK`), or the class is one of the twelve orbit
  classes and the gcd is `φψ²` (`orbOK`).
* `sep_tab`: `D̄_N = (τ̄ - 1)(1 - X²) + 2X` is separable for every `τ̄`.
* `topdegH`: the degrees in `B, C` of the terms of `Q₂, Q₃` are at most `3, 4`.
-/

set_option linter.unusedSectionVars false

namespace NahmDR

namespace FamilyH

open Polynomial FPoly Residue7 QPoly QuintT

/-! ## The coefficients of the pencil -/

section Coeffs

variable {R : Type*} [CommRing R]

/-- The coefficients of `D_N³`, `D_N = (τ - 1)(1 - X²) + 2X`. -/
def D3f (τ : R) : ℕ → R
  | 0 => τ ^ 3 - 3 * τ ^ 2 + 3 * τ - 1
  | 1 => 6 * τ ^ 2 - 12 * τ + 6
  | 2 => -3 * τ ^ 3 + 9 * τ ^ 2 + 3 * τ - 9
  | 3 => -12 * τ ^ 2 + 24 * τ - 4
  | 4 => 3 * τ ^ 3 - 9 * τ ^ 2 - 3 * τ + 9
  | 5 => 6 * τ ^ 2 - 12 * τ + 6
  | 6 => -τ ^ 3 + 3 * τ ^ 2 - 3 * τ + 1
  | _ => 0

/-- `l² GH24(τ, B/l, C/l)` (the shifts scaled by `l`). -/
def GH24l (τ B C l : R) : ℕ → R
  | 0 => 12 * τ ^ 3 * B ^ 2 - 24 * τ ^ 2 * B ^ 2 + 24 * τ ^ 2 * B * C + 12 * τ ^ 2 * C ^ 2
      + 12 * τ * B ^ 2 - 48 * τ * B * C - 24 * τ * C ^ 2 + 24 * B * C + 12 * C ^ 2
  | 1 => -12 * τ ^ 3 * B ^ 2 - τ ^ 3 * l ^ 2 + 84 * τ ^ 2 * B ^ 2 - 24 * τ ^ 2 * B * C
      + 12 * τ ^ 2 * C * l + 9 * τ ^ 2 * l ^ 2 - 84 * τ * B ^ 2 + 144 * τ * B * C
      - 24 * τ * B * l + 48 * τ * C ^ 2 - 48 * τ * C * l - 21 * τ * l ^ 2 + 12 * B ^ 2
      - 120 * B * C + 24 * B * l - 48 * C ^ 2 + 36 * C * l + 13 * l ^ 2
  | 2 => -24 * τ ^ 3 * B ^ 2 - 3 * τ ^ 3 * l ^ 2 - 48 * τ ^ 2 * B * C + 24 * τ ^ 2 * B * l
      - 36 * τ ^ 2 * C ^ 2 + 12 * τ ^ 2 * C * l + 18 * τ ^ 2 * l ^ 2 + 120 * τ * B ^ 2
      - 24 * τ * B * l + 72 * τ * C ^ 2 + 24 * τ * C * l - 15 * τ * l ^ 2 - 48 * B ^ 2
      + 144 * B * C - 48 * B * l + 12 * C ^ 2 - 84 * C * l + 8 * l ^ 2
  | 3 => 24 * τ ^ 3 * B ^ 2 + 2 * τ ^ 3 * l ^ 2 - 120 * τ ^ 2 * B ^ 2 + 48 * τ ^ 2 * B * C
      - 24 * τ ^ 2 * B * l - 24 * τ ^ 2 * C * l - 18 * τ ^ 2 * l ^ 2 + 72 * τ * B ^ 2
      - 192 * τ * B * C + 120 * τ * B * l - 96 * τ * C ^ 2 + 96 * τ * C * l + 30 * τ * l ^ 2
      + 24 * B ^ 2 + 48 * B * C - 48 * B * l + 96 * C ^ 2 - 24 * C * l - 14 * l ^ 2
  | 4 => 12 * τ ^ 3 * B ^ 2 + 6 * τ ^ 3 * l ^ 2 + 24 * τ ^ 2 * B ^ 2 + 24 * τ ^ 2 * B * C
      - 24 * τ ^ 2 * B * l + 36 * τ ^ 2 * C ^ 2 - 24 * τ ^ 2 * C * l - 24 * τ ^ 2 * l ^ 2
      - 84 * τ * B ^ 2 + 48 * τ * B * C - 24 * τ * B * l - 72 * τ * C ^ 2 + 30 * τ * l ^ 2
      + 48 * B ^ 2 - 72 * B * C + 48 * B * l - 12 * C ^ 2 + 24 * C * l - 8 * l ^ 2
  | 5 => -12 * τ ^ 3 * B ^ 2 - τ ^ 3 * l ^ 2 + 36 * τ ^ 2 * B ^ 2 - 24 * τ ^ 2 * B * C
      + 24 * τ ^ 2 * B * l + 12 * τ ^ 2 * C * l + 9 * τ ^ 2 * l ^ 2 - 36 * τ * B ^ 2
      + 48 * τ * B * C - 48 * τ * B * l + 48 * τ * C ^ 2 - 48 * τ * C * l - 21 * τ * l ^ 2
      + 12 * B ^ 2 - 24 * B * C + 24 * B * l - 48 * C ^ 2 + 36 * C * l + 13 * l ^ 2
  | 6 => -3 * τ ^ 3 * l ^ 2 - 12 * τ ^ 2 * C ^ 2 + 12 * τ ^ 2 * C * l + 6 * τ ^ 2 * l ^ 2
      + 24 * τ * C ^ 2 - 24 * τ * C * l - 3 * τ * l ^ 2 - 12 * C ^ 2 + 12 * C * l
  | _ => 0

end Coeffs

/-! ## Reductions -/

/-- `GH24l t b c l` as an `FP` list (`l = 1`: the integral chart; `l = 0`: the top form). -/
def topL (t b c l : ZMod 7) : FP :=
  [GH24l t b c l 0, GH24l t b c l 1, GH24l t b c l 2, GH24l t b c l 3, GH24l t b c l 4,
    GH24l t b c l 5, GH24l t b c l 6]

/-- `D_N³` at a residue. -/
def d3L (t : ZMod 7) : FP := [D3f t 0, D3f t 1, D3f t 2, D3f t 3, D3f t 4, D3f t 5, D3f t 6]

/-- The members of the pencil: `some ρ` gives `g - ρ d`, `none` gives `d`. -/
def pencilL (g d : FP) : Option (ZMod 7) → FP
  | some ρ => fsub g (fsmul ρ d)
  | none => d

def pencilIdx : List (Option (ZMod 7)) :=
  [some 0, some 1, some 2, some 3, some 4, some 5, some 6, none]

def sevens : List (ZMod 7) := [0, 1, 2, 3, 4, 5, 6]

theorem mem_sevens : ∀ x : ZMod 7, x ∈ sevens := by decide

theorem mem_pencilIdx : ∀ ρ : ZMod 7, some ρ ∈ pencilIdx := by decide

theorem none_mem_pencilIdx : (none : Option (ZMod 7)) ∈ pencilIdx := by decide

/-! ## Certificates splitting off `X`, `X + 1`, `X - 1` -/

/-- The value at `1`. -/
def fev1 : FP → ZMod 7
  | [] => 0
  | a :: l => a + fev1 l

/-- Split off the largest power of `X - 1`. -/
def fstripXm1 : ℕ → FP → ℕ × FP
  | 0, p => (0, ftrim p)
  | n + 1, p =>
    let p' := ftrim p
    if p' ≠ [] ∧ fev1 p' = 0 then
      let r := fstripXm1 n (fdivmod p' [-1, 1]).1
      (r.1 + 1, r.2)
    else (0, p')

/-- A certificate `(As, g, a, b, c, gp)` for three polynomials:
`∑ Aᵢ Pᵢ = g = Xᵃ (X + 1)ᵇ (X - 1)ᶜ gp`. Untrusted: only `certOKH` is used. -/
def mkCertH (P₁ P₂ P₃ : FP) : List FP × FP × ℕ × ℕ × ℕ × FP :=
  let r₁ := fxgcd P₁ P₂
  let r₂ := fxgcd r₁.1 P₃
  let As := [fmul r₂.2.1 r₁.2.1, fmul r₂.2.1 r₁.2.2, r₂.2.2]
  let sa := fstripX (r₂.1.length + 1) r₂.1
  let sb := fstripX1 (sa.2.length + 1) sa.2
  let sc := fstripXm1 (sb.2.length + 1) sb.2
  (As, r₂.1, sa.1, sb.1, sc.1, sc.2)

/-- The check of a certificate. -/
def certOKH (Ps As : List FP) (g gp : FP) (a b c : ℕ) : Bool :=
  feq (combo As Ps) g &&
    feq (fmul (fpow [0, 1] a) (fmul (fpow [1, 1] b) (fmul (fpow [-1, 1] c) gp))) g &&
      !fzero gp

/-! ## Cube factors and the orbit classes -/

/-- `p³ ∣ M` with `p` of degree `≥ 1` (checked by multiplying back). -/
def cubeAt (M p : FP) : Bool :=
  decide (2 ≤ p.length) && decide (p.getD (p.length - 1) 0 ≠ 0) &&
    feq (fmul (fpow p 3) (fdivmod M (fpow p 3)).1) M

/-- The monic linear and quadratic polynomials over `𝔽₇`. -/
def wits : List FP :=
  (List.range 56).map fun k =>
    if k < 7 then [-((k : ℕ) : ZMod 7), 1]
    else [(((k - 7) % 7 : ℕ) : ZMod 7), (((k - 7) / 7 : ℕ) : ZMod 7), 1]

def cubeAny (M : FP) : Bool := wits.any (cubeAt M)

/-- Horner evaluation. -/
def fev7 : FP → ZMod 7 → ZMod 7
  | [], _ => 0
  | a :: l, x => a + x * fev7 l x

/-- Every candidate for `μ̄` (of degree `≥ 5`) dividing `gp` has a cube factor: `gp` itself, and,
when `deg gp = 6`, the quotients `gp / (X - x)` at the roots `x ∈ 𝔽₇`. -/
def candOK (gp : FP) : Bool :=
  cubeAny gp && (decide (gp.length ≤ 6) || sevens.all fun x =>
    decide (fev7 gp x ≠ 0) ||
      (feq (fmul [-x, 1] (fdivmod gp [-x, 1]).1) gp && cubeAny (fdivmod gp [-x, 1]).1))

/-- `φ ψ²` for the two orbits: `(X² - X - 1)(X² + 3X - 1)²` (`τ̄ = 5`) and
`(X² + X - 1)(X² - 3X - 1)²` (`τ̄ = 4`). -/
def orbTarget : ℕ → FP
  | 1 => [6, 5, 0, 2, 0, 5, 1]
  | _ => [6, 2, 0, 5, 0, 2, 1]

/-- The orbit classes: `τ̄ = 5`, `B̂̄ = Ĉ̄ ≠ 0` (index `1`) and `τ̄ = 4`, `B̂̄ = 3 Ĉ̄ ≠ 0`
(index `2`). -/
def orbIdx (t b c : ZMod 7) : ℕ :=
  if t = 5 ∧ b = c ∧ c ≠ 0 then 1 else if t = 4 ∧ b = 3 * c ∧ c ≠ 0 then 2 else 0

def orbOK (t b c : ZMod 7) (gp : FP) : Bool :=
  decide (orbIdx t b c ≠ 0) && sevens.all (fun x => decide (fev7 gp x ≠ 0)) &&
    feq (fsmul (finv (flead gp)) gp) (orbTarget (orbIdx t b c))

/-! ## The rows -/

/-- Integral chart: the certificate for `[L, Q̄₂]` has `deg gp ≤ 4`. -/
def intOKk (Ps : List FP) (k : List FP × FP × ℕ × ℕ × ℕ × FP) : Bool :=
  certOKH Ps k.1 k.2.1 k.2.2.2.2.2 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 &&
    decide (k.2.2.2.2.2.length ≤ 5)

def intOK (Ps : List FP) : Bool :=
  intOKk Ps (mkCertH (Ps.getD 0 []) (Ps.getD 1 []) (Ps.getD 2 []))

def intRow (q2 g d : FP) : Bool := pencilIdx.all fun o => intOK [pencilL g d o, q2]

def intTab (Q2 : QPoly) : Bool :=
  sevens.all fun t => sevens.all fun b => sevens.all fun c =>
    intRow (redQ t b c Q2) (topL t b c 1) (d3L t)

/-- Shift-pole chart: the stripped gcd has degree `≤ 4`, or `candOK`, or `orbOK`. -/
def caseIOKk (t b c : ZMod 7) (Ps : List FP) (k : List FP × FP × ℕ × ℕ × ℕ × FP) : Bool :=
  certOKH Ps k.1 k.2.1 k.2.2.2.2.2 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 &&
    decide (k.2.2.2.2.2.length ≤ 7) &&
      (decide (k.2.2.2.2.2.length ≤ 5) || candOK k.2.2.2.2.2 || orbOK t b c k.2.2.2.2.2)

def caseIOK (t b c : ZMod 7) (Ps : List FP) : Bool :=
  caseIOKk t b c Ps (mkCertH (Ps.getD 0 []) (Ps.getD 1 []) (Ps.getD 2 []))

def caseIRow (T2 T3 : FP) (t b c : ZMod 7) : Bool :=
  pencilIdx.all fun o => caseIOK t b c [pencilL (topL t b c 0) (d3L t) o, T2, T3]

def caseITab (Q2 Q3 : QPoly) : Bool :=
  sevens.all fun t => sevens.all fun b => sevens.all fun c =>
    decide (b = 0 ∧ c = 0) ||
      caseIRow (redQ t b c (topQ 3 Q2)) (redQ t b c (topQ 4 Q3)) t b c

/-- `D̄_N = (t - 1) + 2X + (1 - t) X²` and its derivative `2 + 2(1 - t) X`. -/
def dNL (t : ZMod 7) : FP := [t - 1, 2, 1 - t]

def dNL' (t : ZMod 7) : FP := [2, 2 * (1 - t)]

/-- Bezout multipliers for `D̄_N` and its derivative. -/
def sepCert (t : ZMod 7) : FP × FP :=
  let r := fxgcd (dNL t) (dNL' t)
  (fsmul (finv (flead r.1)) r.2.1, fsmul (finv (flead r.1)) r.2.2)

def sepOK (t : ZMod 7) : Bool :=
  feq (fadd (fmul (sepCert t).1 (dNL t)) (fmul (sepCert t).2 (dNL' t))) [1]

/-! ## The tables -/

/-- **Integral chart.** -/
theorem int_tab : intTab Q2Hlit = true := by
  native_decide

/-- **Shift-pole chart.** -/
theorem caseI_tab : caseITab Q2Hlit Q3Hlit = true := by
  native_decide

/-- `D̄_N` is separable. -/
theorem sep_tab : ∀ t : ZMod 7, sepOK t = true := by
  native_decide

/-- The degrees in `B, C` of the terms of `Q₂, Q₃` are at most `3, 4`. -/
theorem topdegH : (Q2Hlit.all fun t => decide (deg45 0 t.1 ≤ 3)) = true ∧
    (Q3Hlit.all fun t => decide (deg45 0 t.1 ≤ 4)) = true := by
  native_decide

end FamilyH

end NahmDR
