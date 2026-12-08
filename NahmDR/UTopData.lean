import NahmDR.TData

/-!
# The top shift forms of `Ψ₁`, `Ψ₂`, `Ψ₃` modulo `h`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), the residue census
of the determinant-unit part (`v₇(h) > 0`, `τ ∈ ℤ₇`).

For `A = (1, -h; -h, τ)` and `j = 1, 2, 3` write `Ψⱼ = mainⱼ + Δⱼ` with

  `main₁ = B²(1 + X)²(τ + Y)³/2 + C²(1 + X)³(τ + Y)²/2`,
  `main₂ = -B³X(1 + X)⁴(τ + Y)⁶/6 - C³Y(1 + Y)(1 + X)⁶(τ + Y)³/6`,
  `main₃ = B⁴X(X - 1)(1 + X)⁶(τ + Y)⁹/24 - C⁴Y(1 + Y)(τ - 2Y + 2τY - Y²)(1 + X)⁹(τ + Y)⁴/24`.

These are the top shift forms of `Ψⱼ` at `h = 0`, where the matrix is diagonal and `λⱼ` splits
into a `B`-part depending on `X` and a `C`-part depending on `Y`. The check `rem_ok` says: every
term of `Δⱼ` has a `7`-integral coefficient, and either has shift degree `≤ j`, or has shift
degree `j + 1` and a factor `h`. The polynomials `Ψ₁, Ψ₂` are those of `UData.canPsi` and `Ψ₃`
is `TData.psi3B`, so the check runs the verified calculator; no literals are involved.
-/

namespace NahmDR

namespace UTopData

open Calc QPoly

/-- The shift degree of a monomial: the exponents of the variables `6, 7` (`B, C`). -/
def bcDeg : ℕ → Mon → ℕ
  | _, [] => 0
  | i, e :: es => (if i = 6 ∨ i = 7 then e else 0) + bcDeg (i + 1) es

/-- The exponent of the variable `4` (`h`). -/
def hDeg : ℕ → Mon → ℕ
  | _, [] => 0
  | i, e :: es => (if i = 4 then e else 0) + hDeg (i + 1) es

/-- A term of `Δⱼ`: `7`-integral, of shift degree `≤ j`, or `≤ j + 1` with a factor `h`. -/
def remOK (j : ℕ) (t : Mon × ℚ) : Bool :=
  decide (¬ 7 ∣ t.2.den) &&
    (decide (bcDeg 0 t.1 ≤ j) || (decide (bcDeg 0 t.1 ≤ j + 1) && decide (1 ≤ hDeg 0 t.1)))

/-- `1 + X`, in the variables `z₁ z₂ X Y h τ B C`. -/
def oneX : QPoly := add (const 8 1) (var 8 2)

/-- `τ + Y`. -/
def tauY : QPoly := add (var 8 5) (var 8 3)

def main1 : QPoly :=
  add (mul (const 8 (1 / 2)) (mul (pow 8 (var 8 6) 2) (mul (pow 8 oneX 2) (pow 8 tauY 3))))
    (mul (const 8 (1 / 2)) (mul (pow 8 (var 8 7) 2) (mul (pow 8 oneX 3) (pow 8 tauY 2))))

def main2 : QPoly :=
  add (mul (const 8 (-1 / 6)) (mul (pow 8 (var 8 6) 3)
      (mul (var 8 2) (mul (pow 8 oneX 4) (pow 8 tauY 6)))))
    (mul (const 8 (-1 / 6)) (mul (pow 8 (var 8 7) 3)
      (mul (var 8 3) (mul (add (const 8 1) (var 8 3)) (mul (pow 8 oneX 6) (pow 8 tauY 3))))))

/-- `τ - 2Y + 2τY - Y²`. -/
def q3 : QPoly :=
  add (var 8 5) (add (mul (const 8 (-2)) (var 8 3))
    (add (mul (const 8 2) (mul (var 8 5) (var 8 3))) (neg (pow 8 (var 8 3) 2))))

def main3 : QPoly :=
  add (mul (const 8 (1 / 24)) (mul (pow 8 (var 8 6) 4)
      (mul (var 8 2) (mul (sub (var 8 2) (const 8 1)) (mul (pow 8 oneX 6) (pow 8 tauY 9))))))
    (mul (const 8 (-1 / 24)) (mul (pow 8 (var 8 7) 4)
      (mul (var 8 3) (mul (add (const 8 1) (var 8 3))
        (mul q3 (mul (pow 8 oneX 9) (pow 8 tauY 4)))))))

/-- **The remainders of `Ψ₁` and `Ψ₂`.** -/
theorem rem12_ok : (sub (get UData.canPsi 1) main1).all (remOK 1) = true ∧
    (sub (get UData.canPsi 2) main2).all (remOK 2) = true := by
  native_decide

/-- **The remainder of `Ψ₃`.** -/
theorem rem3_ok : (sub TData.psi3B main3).all (remOK 3) = true := by
  native_decide

end UTopData

end NahmDR
