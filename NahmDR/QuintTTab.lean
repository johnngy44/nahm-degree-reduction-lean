import NahmDR.FamilyTInt

/-!
# Family T: the quintic minimal polynomial (definitions and residue tables)

Row E1a.T of Table 6 (Section 7 of the paper). This file holds the computable definitions and the
`native_decide` tables used by `QuintTDefs.lean` and `QuintT.lean` (kept apart so that the tables
are not recomputed when the proofs change).

`F_T = (1/12) (W + (1 - 12 r) H)` coefficientwise, with `H = (1 + X + h)² (1 + X - h)³`
(coefficients `Hf h i`) and `W` independent of `r` (coefficients `Wf h B C 1 i`); scaling the
shifts by `l` gives `Wf h (l B) (l C) l`. The reductions modulo seven are `quintL`, the top parts
in `B, C` of `Q₂, Q₃, Q₄` are `topQ`, and the tables are

* `case0_table`: for the eleven classes of `FamilyT.famTExc` and every `ψ̄ ∈ 𝔽₇`, the reduction
  `H̄ + ψ̄ W̄` is incompatible with `Q̄₂, Q̄₃, Q̄₄` (a gcd certificate of degree `≤ 4`) or has a
  triple root; `case0_wnz`: `W̄ ≠ 0` on these classes;
* `caseI_rows`: for every `(h̄, B̂̄, Ĉ̄)` with `(B̂̄, Ĉ̄) ≠ 0` and every `ψ̄`, the reduction
  `H̄ + ψ̄ W̄₀` is incompatible with the top forms of `Q₂, Q₃, Q₄`, or has a triple root;
* `Wf4_ne`: the coefficient of `X⁴` of `W̄₀` is `6 (B̂̄² + Ĉ̄²) ≠ 0` when `(B̂̄, Ĉ̄) ≠ 0`;
* `topdeg_ok`: the degrees in `B, C` of the terms of `Q₂, Q₃, Q₄` are at most `3, 4, 5`.
-/

set_option linter.unusedSectionVars false

namespace NahmDR

namespace QuintT

open Polynomial FPoly Residue7 QPoly FamilyT

/-! ## The coefficients -/

section Coeffs

variable {R : Type*} [CommRing R]

/-- The coefficients of `H = (1 + X + h)² (1 + X - h)³` (index = power of `X`). -/
def Hf (h : R) : ℕ → R
  | 0 => -h ^ 5 + h ^ 4 + 2 * h ^ 3 - 2 * h ^ 2 - h + 1
  | 1 => h ^ 4 + 4 * h ^ 3 - 6 * h ^ 2 - 4 * h + 5
  | 2 => 2 * h ^ 3 - 6 * h ^ 2 - 6 * h + 10
  | 3 => -2 * h ^ 2 - 4 * h + 10
  | 4 => -h + 5
  | 5 => 1
  | _ => 0

/-- `l² W(h, B/l, C/l)`, where `W = 12 F_T - (1 - 12 r) H` (it does not depend on `r`). -/
def Wf (h B C l : R) : ℕ → R
  | 0 => 6 * B ^ 2 * h ^ 3 - 6 * B ^ 2 * h ^ 2 - 6 * B ^ 2 * h + 6 * B ^ 2
      + 12 * B * C * h ^ 4 - 12 * B * C * h ^ 3 - 12 * B * C * h ^ 2 + 12 * B * C * h
      + 6 * C ^ 2 * h ^ 3 - 6 * C ^ 2 * h ^ 2 - 6 * C ^ 2 * h + 6 * C ^ 2
      + h ^ 5 * l ^ 2 - h ^ 4 * l ^ 2 - 2 * h ^ 3 * l ^ 2 + 2 * h ^ 2 * l ^ 2 + h * l ^ 2 - l ^ 2
  | 1 => 6 * B ^ 2 * h ^ 3 - 12 * B ^ 2 * h ^ 2 - 18 * B ^ 2 * h + 24 * B ^ 2
      - 12 * B * C * h ^ 3 - 24 * B * C * h ^ 2 + 36 * B * C * h + 6 * B * h ^ 4 * l
      - 6 * B * h ^ 2 * l + 6 * C ^ 2 * h ^ 3 - 12 * C ^ 2 * h ^ 2 - 18 * C ^ 2 * h
      + 24 * C ^ 2 + 6 * C * h ^ 4 * l - 6 * C * h ^ 2 * l + 2 * h ^ 5 * l ^ 2
      - 3 * h ^ 4 * l ^ 2 - 2 * h ^ 3 * l ^ 2 + 4 * h ^ 2 * l ^ 2 + 3 * h * l ^ 2 - 4 * l ^ 2
  | 2 => -6 * B ^ 2 * h ^ 2 - 18 * B ^ 2 * h + 36 * B ^ 2 - 12 * B * C * h ^ 2
      + 36 * B * C * h - 12 * B * h ^ 2 * l - 6 * C ^ 2 * h ^ 2 - 18 * C ^ 2 * h + 36 * C ^ 2
      - 12 * C * h ^ 2 * l + h ^ 4 * l ^ 2 + 2 * h ^ 3 * l ^ 2 + 2 * h ^ 2 * l ^ 2
      + 3 * h * l ^ 2 - 6 * l ^ 2
  | 3 => -6 * B ^ 2 * h + 24 * B ^ 2 + 12 * B * C * h - 6 * B * h ^ 2 * l - 6 * C ^ 2 * h
      + 24 * C ^ 2 - 6 * C * h ^ 2 * l + 2 * h ^ 3 * l ^ 2 + h * l ^ 2 - 4 * l ^ 2
  | 4 => 6 * B ^ 2 + 6 * C ^ 2 - l ^ 2
  | 5 => 0
  | _ => 0

end Coeffs

/-! ## Reductions modulo seven -/

/-- The reduction `H̄ + ψ̄ W̄_l` as an `FP` list. -/
def quintL (h b c l ψ : ZMod 7) : FP :=
  [Hf h 0 + ψ * Wf h b c l 0, Hf h 1 + ψ * Wf h b c l 1, Hf h 2 + ψ * Wf h b c l 2,
    Hf h 3 + ψ * Wf h b c l 3, Hf h 4 + ψ * Wf h b c l 4, Hf h 5 + ψ * Wf h b c l 5]

/-- The degree in `B, C` of a monomial of the variables `z₁ z₂ X h B C` (start index `i`). -/
def deg45 : ℕ → Mon → ℕ
  | _, [] => 0
  | i, e :: es => (if i = 4 ∨ i = 5 then e else 0) + deg45 (i + 1) es

/-- The part of `Q` of degree `D` in `B, C` (the other coefficients replaced by `0`). -/
def topQ (D : ℕ) (Q : QPoly) : QPoly :=
  Q.map fun t => (t.1, if deg45 0 t.1 = D then t.2 else 0)

/-- The top forms of `Q₂, Q₃, Q₄` (degrees `3, 4, 5` in `B, C`) at residues `h̄, B̂̄, Ĉ̄`. -/
def topsT (h b c : ZMod 7) : List FP :=
  [redQ h b c (topQ 3 Q2lit), redQ h b c (topQ 4 Q3lit), redQ h b c (topQ 5 Q4lit)]

/-- Some `Q` of `Qs` has a gcd with `L` of degree `≤ 4` (after removing `X`, `X + 1`). -/
def quintOK (L : FP) (Qs : List FP) : Bool := Qs.any fun Q => checkPs [L, Q, Q] 4

/-- `(X - c)³` divides `L` (checked by multiplying back the computed quotient). -/
def tripleAt (L : FP) (c : ZMod 7) : Bool :=
  feq (fmul (fpow [-c, 1] 3) (fdivmod L (fpow [-c, 1] 3)).1) L

def tripleOK (L : FP) : Bool := [(0 : ZMod 7), 1, 2, 3, 4, 5, 6].any (tripleAt L)

def caseOK (L : FP) (Qs : List FP) : Bool := quintOK L Qs || tripleOK L

/-- `W̄ ≠ 0` at the residues `(a, b, c)` (scale `1`). -/
def wnz (a b c : ZMod 7) : Bool :=
  [0, 1, 2, 3, 4, 5].any fun i => decide (Wf a b c 1 i ≠ 0)

/-! ## The tables -/

/-- **Integral chart, the eleven classes.** -/
theorem case0_table : ∀ t ∈ famTExc, ∀ ψ : ZMod 7,
    caseOK (quintL t.1 t.2.1 t.2.2 1 ψ) (famTPs t.1 t.2.1 t.2.2) = true := by
  native_decide

theorem case0_wnz : ∀ t ∈ famTExc, wnz t.1 t.2.1 t.2.2 = true := by
  native_decide

/-- One row of the shift-pole table (the top forms are computed once per row). -/
def caseIrow (h b c : ZMod 7) : Bool :=
  let Ts := topsT h b c
  [(0 : ZMod 7), 1, 2, 3, 4, 5, 6].all fun ψ => caseOK (quintL h b c 0 ψ) Ts

/-- **Shift-pole chart.** -/
theorem caseI_rows : ∀ h b c : ZMod 7, (b ≠ 0 ∨ c ≠ 0) → caseIrow h b c = true := by
  native_decide

/-- The coefficient of `X⁴` of `W̄₀` does not vanish when `(B̂̄, Ĉ̄) ≠ 0`. -/
theorem Wf4_ne : ∀ a x y : ZMod 7, (x ≠ 0 ∨ y ≠ 0) → Wf a x y 0 4 ≠ 0 := by
  native_decide

/-- The degrees in `B, C` of the terms of `Q₂, Q₃, Q₄` are at most `3, 4, 5`. -/
theorem topdeg_ok : (Q2lit.all fun t => decide (deg45 0 t.1 ≤ 3)) = true ∧
    (Q3lit.all fun t => decide (deg45 0 t.1 ≤ 4)) = true ∧
    (Q4lit.all fun t => decide (deg45 0 t.1 ≤ 5)) = true := by
  native_decide

end QuintT

end NahmDR
