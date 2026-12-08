import NahmDR.Sec16Defs

/-!
# Theorem 11.16: the exact loci of the curve fibres `X + Y + 1 = 0`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.26. At
the inverse residue `(1, 0, 0)` nine of the fifteen curve fibres `(J̄, K̄, R̄)` have the curve
`X + Y + 1 = 0` and `R̄ = 3`: the line family `K̄ = J̄ + 4` (seven fibres) and the two isolated
fibres `(3, 1)`, `(4, 0)`. At the exact matrix `diag(1, 0)` the four coefficient equations
vanish identically along `X + Y + 1 = 0`

* on the line `C = B + 1/2`, `r = 1/12`, for every `B` (`famTL`), and
* at the points `(B, C) = (-1/2, 1)` and `(1/2, 0)`, `r = 1/12` (`famTI`).

In the chart of `Sec16Defs.lean`, `X = T - 1`, `Y_c = -T`, `Ω = X + Y + 1`.

* `famTL`: the kept parameters are `B` (`x₃₀`) and `h` (`x₃₁`); the normal coordinates are
  `d = n₁`, `C = B + 1/2 + n₂`, `b = n₃`, `12 r = 1 + n₄`, and `a = 1 + h b` (in the inverse
  chart of the rows `E1b.n.tpole`, `a - 1 = h²/(τ - h²) = h b`).
* `famTI bq cq`: the kept parameter is `h` (`x₃₁`); the normal coordinates are `d = n₁`,
  `B = bq + n₂`, `C = cq + n₃`, `12 r = 1 + n₄`, and `a = 1 + h² d`, `b = h d`.

The checks `Sec16.famAllZ true …` (the family is an exact locus, and with `ω = 0` each of the 400
normalized directions has a derivation ending with `1` or with `T - t₀`) are in
`TPoleCurL.lean`, `TPoleCurI3.lean`, `TPoleCurI4.lean`.
-/

namespace NahmDR.TPoleCur

open Calc QPoly Univ Deriv7 FPoly Top5 Cen22 Trunc22 Trunc16 NahmDR.Sec16

/-- **The line family** `C = B + 1/2`, `r = 1/12` at the matrix `diag(1, 0)`, along
`X + Y + 1 = 0`. -/
def famTL : Fam16 where
  X := sub Norm22.yT (cC 1)
  Yc := neg Norm22.yT
  a := add (cC 1) (mul Norm22.yF Norm22.y3)
  b := Norm22.y3
  d := Norm22.y1
  B := Norm22.yA
  C := add (add Norm22.yA (const nvC (1 / 2))) Norm22.y2
  c1 := cC 12
  c1r := add (cC 1) Norm22.y4

/-- The seven fibres `B ≡ 0, …, 6`, `h ≡ 0` of the line family. -/
def fibsTL : List (ℕ × ℕ) := (List.range 7).map fun j => (j, 0)

/-- **An isolated exact point** `(B, C) = (bq, cq)`, `r = 1/12` at the matrix `diag(1, 0)`, along
`X + Y + 1 = 0`. -/
def famTI (bq cq : ℚ) : Fam16 where
  X := sub Norm22.yT (cC 1)
  Yc := neg Norm22.yT
  a := add (cC 1) (mul (mul Norm22.yF Norm22.yF) Norm22.y1)
  b := mul Norm22.yF Norm22.y1
  d := Norm22.y1
  B := add (const nvC bq) Norm22.y2
  C := add (const nvC cq) Norm22.y3
  c1 := cC 12
  c1r := add (cC 1) Norm22.y4

/-- The fibre `h ≡ 0` of an isolated point (the parameter `x₃₀` is not used). -/
def fibsTI : List (ℕ × ℕ) := [(0, 0)]

end NahmDR.TPoleCur
