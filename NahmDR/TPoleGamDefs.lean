import NahmDR.Sec16H

/-!
# Theorem 11.16: the gamma fibres — the family and the checks

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.26. At
the inverse residue `(1, 0, 0)` the six curve fibres `(J̄, K̄, R̄) = (0, 4, R̄)`, `R̄ ≠ 3`, have the
base point `(a, b, d, B, C, r) = (1, 0, 0, 0, 1/2, r₀)` and the exact curve

  `Γ : 2XY - X + Y - 1 = 24 r₀ (X + 1) Y`,   that is   `T Y = X + 1`, `T = α (X + 1) - 1`,

with `α = 2 - 24 r₀` a unit. There `Ψ₂ ≡ 0`, `Ψ₄|Γ = 0`, and `Ψ₃|Γ` has content exactly `7`. This
is the structure of the half-shift families of `Sec16H.lean` (they correspond by the move `T₁`),
and the machinery of that file applies: the six parameters are normal coordinates, the constant
term is moved to the coordinate `u = 7`, and the rows `1, 2, 3` involve neither `ω` (modulo
`7`) nor `r`.

* `famGam αn`: the family with `α = αn`, `r₀ = (2 - αn)/24`: `X = (T + 1)/α - 1`,
  `Y_c = (1 + W)/α`, `a = 1 + n_a`, `b = n₁`, `d = n₂`, `B = n₃`, `C = 1/2 + n_C`,
  `r = r₀ + n₄`. The units are `T`, `T + 1 = α (1 + X)` and `D`.
* In the rows `E1b.n.tpole` the inverse matrix has `v(a - 1) ≥ 3` and `v(b) ≥ 2`, so the scaled
  coordinates of `b` and `a` are `0`: `dirsG` runs over the 343 directions `(0, c₂, c₃, c₅, 0)`
  of `(b, d, B, C, a)/7`. For each of them the derivation of the rows `1, 2, 3` ends with `1`
  or with a radical of degree at most `2` (`Sec16.dirChkH` with the bound `2`), and `endG` checks
  the end: `1`, a radical of degree at most `1`, or a radical `r₀ + r₁ T + r₂ T²` for which the
  two norm conditions fail (`normBad3 = false`).
* `normBad3`: if two places have the two roots of the radical as residues of `T`, then
  `α² X₁ X₂ = (T₁ + 1 - α)(T₂ + 1 - α)` and `α² T₁ T₂ (1 + Y₁)(1 + Y₂) = ((α + 1) T₁ + 1)((α + 1) T₂ + 1)`;
  by Vieta the conditions `X₁ X₂ = ±1` and `(1 + Y₁)(1 + Y₂) = ±1` are
  `r₀ - (1 - α) r₁ + (1 - α)² r₂ = ± α² r₂` and `(α + 1)² r₀ - (α + 1) r₁ + r₂ = ± α² r₀`.
* `famAllG`: the generic checks (`Sec16.famChkU`) and the census, in one pass.
-/

namespace NahmDR

namespace Sec16

open Calc QPoly Univ Deriv7 FPoly Top5 Cen22 Trunc22

/-- **The gamma family** with `α = αn`: the base point `(1, 0, 0, 0, 1/2, (2 - α)/24)`, the
curve `T Y = X + 1` with `T = α (X + 1) - 1`. The normal coordinates `a - 1` (`x₃₀`),
`b, d, B` (`x₃₃, x₃₄, x₃₅`), `C - 1/2` (`x₃₁`), `r - r₀` (`x₂₉`). -/
def famGam (αn : ℕ) : Fam16 where
  X := sub (smul (1 / (αn : ℚ)) (add Norm22.yT (cC 1))) (cC 1)
  Yc := smul (1 / (αn : ℚ)) (add (cC 1) Norm22.yW)
  a := add (cC 1) Norm22.yA
  b := Norm22.y1
  d := Norm22.y2
  B := Norm22.y3
  C := add (const nvC (1 / 2)) Norm22.yF
  c1 := cC 1
  c1r := add (const nvC ((2 - (αn : ℚ)) / 24)) Norm22.y4

/-- **The two norm conditions** for the two roots of `r₀ + r₁ T + r₂ T²`, with `α = al`. -/
def normBad3 (al r0 r1 r2 : ZMod 7) : Bool :=
  (r0 - (1 - al) * r1 + (1 - al) ^ 2 * r2 == al ^ 2 * r2 ||
      r0 - (1 - al) * r1 + (1 - al) ^ 2 * r2 == -(al ^ 2 * r2)) &&
    ((al + 1) ^ 2 * r0 - (al + 1) * r1 + r2 == al ^ 2 * r0 ||
      (al + 1) ^ 2 * r0 - (al + 1) * r1 + r2 == -(al ^ 2 * r0))

/-- **The check of the end of a direction**: no radical, a radical of degree at most `1`, or a
radical of degree `2` for which the norm conditions fail. -/
def endG (αn : ℕ) : Option FP → Bool
  | none => true
  | some rad => decide (rad.length ≤ 2) ||
      (decide (rad.length = 3) &&
        !normBad3 ((αn : ℕ) : ZMod 7) (rad.getD 0 0) (rad.getD 1 0) (rad.getD 2 0))

/-- **The directions `(0, c₂, c₃, c₅, 0)`** of the scaled coordinates `b, d, B, C, a`: the
check of the rows `1, 2, 3` with the bound `2`, and the check of the end. -/
def dirsG (αn : ℕ) (dual : Bool) (Du : QPoly) (H : G4) : Bool :=
  let H3 := H.map (Norm22.sv 3 0)
  (List.range 7).all fun (c2 : ℕ) =>
    let H4 := H3.map (Norm22.sv 4 c2)
    (List.range 7).all fun (c3 : ℕ) =>
      let H5 := H4.map (Norm22.sv 5 c3)
      (List.range 7).all fun (c5 : ℕ) =>
        let H8 := (H5.map (Norm22.sv 7 c5)).map (Norm22.sv 8 0)
        dirChkH dual H8 Du 2 && endG αn (buildHG dual H8 Du).fin

/-- **The check of the fibre**: phase A, the rows `1, 2, 3` and `D` free of `x₆`, and the
directions `(0, c₂, c₃, c₅, 0)` with `r` set to `0` and `u = 1`. -/
def fibChkG (αn : ℕ) (dual : Bool) (G : G4) (Dc : QPoly) : Bool :=
  let H := fibGW G 0 0
  let Du := Norm22.clearW (Norm22.specAF 0 0 Dc)
  phaseChkX dual ss7 H Du && Norm22.varsOK vsNo6 H.g1 && Norm22.varsOK vsNo6 H.g2 &&
    Norm22.varsOK vsNo6 H.g3 && Norm22.varsOK vsNo6 Du &&
    dirsG αn dual Du ((H.map (Norm22.sv 6 0)).map (Norm22.sv 9 1))

/-- **The generic checks and the census of a gamma family, in one pass.** -/
def famAllG (uv : ℕ) (dual : Bool) (αn : ℕ) : Bool :=
  let F := famGam αn
  let e1 := eqPX ex7 F 1
  let e2 := eqPX ex7 F 2
  let e3 := eqPX ex7 F 3
  let e4 := eqPX ex7 F 4
  let P0 := postGU uv (e0Of F e1.1)
  let P1 := postGU uv e2.1
  let P2 := postGU uv e3.1
  let P3 := postGU uv e4.1
  layoutChk ex7 && baseF F && midAll && (e1.2 && e2.2 && e3.2 && e4.2) &&
    (P0.2 && P1.2 && P2.2 && P3.2) && fibChkG αn dual ⟨P0.1, P1.1, P2.1, P3.1⟩ (famDc F)

end Sec16

end NahmDR
