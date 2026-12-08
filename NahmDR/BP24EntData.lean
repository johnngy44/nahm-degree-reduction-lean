import NahmDR.BP24Data
import NahmDR.Cen22Defs

/-!
# The boundary pairs: the checks of the entry table

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.16
(the entry table). Two compiled runs (`native_decide`).

* **`v(D) = 0`** (`a0Chk`). At the central matrix `A₀ = (0 1; 1 0)` the leading forms
  `Q_{2,3}`, `Q_{3,4}` of `Cen22Defs.lean` (the top shift parts of `Ψ₂`, `Ψ₃` divided by
  `D³`, `D⁴`), with `E₀ = Q_{1,2} − ρD`, have no determinant-unit residue point in the two
  boundary shift directions `(0 : 1)` and `(1 : −1)`, for each of the seven residues `ρ`: the
  derivation built by `Cen22.buildW` is accepted by the checker of `Deriv7.lean` and ends with
  the constant `1`. These fourteen fibres are not in the census of Section 22.4, because `A₀`
  is not a regular matrix residue.
* **`0 < v(D) ≤ k`** (`entChk`). The forms `KA j` of `BP24Defs.lean` (`j = 1, 2, 3`; weight `2j`
  in `A₁ = a`, `A₂ = b − 1`, `A₃ = d`, `A₄ = XY − 1`) are specialized to the boundary
  direction: `A₁ ↦ ā A₃`, `A₂ ↦ b̄ A₃` with `(ā, b̄) = (0, 0)` or `(1, −1)`, `τB ↦ 0` or `−1`,
  `τ ↦ 0` (`specM`). Modulo `7`, with `T = A₃`, `S = A₄`:

    `KA 1 ≡ 4 u₁ G²`,  `KA 2 ≡ u₂ · S ℓ · G³`,  `KA 3 ≡ u₃ · S (3G + ℓ e) · G⁴`,

  where `G = S + XT` and `uⱼ = X^{3j+1}` (`z = 0`), `G = SX + T(X + 1)²` and
  `u₁ = (X + 1)²`, `u₂ = X(X + 1)³`, `u₃ = X(X + 1)⁴` (`z = −1`). The proofs use only that
  `ℓ`, `e` are integral and that `G`, `uⱼ`, `3` are units: then `S ℓ ≡ 0` and
  `S(3G + ℓe) ≡ 0` give `S ≡ 0`.

`tools/bp24/` has the python-flint and Singular prototypes (`lits.py`, `ec.py`, `a0fib.py`).
-/

namespace NahmDR

namespace BP

open Calc QPoly Univ Univ5 Deriv7 Soft24

/-! ## The central matrix -/

/-- One fibre at `A₀`: the derivation is accepted and ends with the constant `1`. -/
def a0One (u v r : ℕ) : Bool :=
  Cen22.fibCheckW Cen22.cp0 ⟨0, 1, 0, u, v, r⟩ &&
    (Cen22.buildW Cen22.cp0 ⟨0, 1, 0, u, v, r⟩).pt.isNone

/-- The fourteen fibres: directions `(0 : 1)` and `(1 : 6)`, seven residues `ρ`. -/
def a0Chk : Bool := (List.range 7).all fun (r : ℕ) => a0One 0 1 r && a0One 1 6 r

/-! ## The boundary directions -/

/-- The specialization to the boundary direction. -/
def specM (z : ℕ) (p : QPoly) : QPoly :=
  if z = 0 then substVar 0 [] (substVar 1 [] (substVar 7 [] (substVar 8 [] p)))
  else substVar 0 (xA 2) (substVar 1 (neg (xA 2)) (substVar 7 (cA (-1)) (substVar 8 [] p)))

/-- `G`: the determinant, divided by the scale (times `X` if `z = −1`). -/
def gM (z : ℕ) : QPoly :=
  if z = 0 then add (xA 3) (mul (xA 6) (xA 2))
  else add (mul (xA 3) (xA 6)) (mul (xA 2) (pow nvA (add (xA 6) (cA 1)) 2))

/-- `ℓ`. -/
def lM (z : ℕ) : QPoly := if z = 0 then add (xA 6) (cA 2) else add (xA 6) (cA 6)

/-- `e`. -/
def eM (z : ℕ) : QPoly :=
  if z = 0 then
    add (mul (xA 3) (add (mul (cA 3) (xA 6)) (cA 3)))
      (mul (xA 2) (add (mul (cA 2) (pow nvA (xA 6) 2)) (xA 6)))
  else
    add (mul (xA 3) (mul (cA 3) (pow nvA (xA 6) 2)))
      (mul (xA 2) (add (add (add (mul (cA 2) (pow nvA (xA 6) 3))
        (mul (cA 5) (pow nvA (xA 6) 2))) (mul (cA 4) (xA 6))) (cA 1)))

/-- The unit `uⱼ`. -/
def uM (z j : ℕ) : QPoly :=
  if z = 0 then pow nvA (xA 6) (3 * j + 1)
  else if j = 1 then pow nvA (add (xA 6) (cA 1)) 2
  else mul (xA 6) (pow nvA (add (xA 6) (cA 1)) (j + 1))

/-- The three forms modulo `7`. -/
def litM (z j : ℕ) : QPoly :=
  if j = 1 then mul (cA 4) (mul (uM z 1) (pow nvA (gM z) 2))
  else if j = 2 then mul (mul (uM z 2) (mul (xA 3) (lM z))) (pow nvA (gM z) 3)
  else mul (mul (uM z 3) (mul (xA 3) (add (mul (cA 3) (gM z)) (mul (lM z) (eM z)))))
    (pow nvA (gM z) 4)

/-- The check for one form: it is `7`-integral, and its specializations are the literals modulo
`7`. -/
def entOne (j : ℕ) : Bool :=
  let K := (KA j).1
  intOK K && smallOK (normalize (sub (specM 0 K) (litM 0 j))) &&
    smallOK (normalize (sub (specM 1 K) (litM 1 j)))

/-- The check for `j = 1, 2, 3`. -/
def entChk : Bool := [1, 2, 3].all entOne

theorem a0Chk_ok : a0Chk = true := by
  native_decide

theorem entChk_ok : entChk = true := by
  native_decide

end BP

end NahmDR
