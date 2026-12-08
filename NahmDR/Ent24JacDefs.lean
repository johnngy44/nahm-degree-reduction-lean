import NahmDR.Ent24PairDefs

/-!
# The isolated points of the entry table: divided differences and the Jacobian test

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.3: "the
excluded nonflat points have unique unramified lifts by their Jacobian test". Here are the
finite data for the uniqueness of the point over its residue.

Two places of one matrix and shift, at equal depth `‖D‖ = ‖t‖`, differ only in `X` and in
`σ = (XY − 1)/t`. In the scaled coordinates the reduced forms `R′ⱼ(p, q, g, σ; X, τB)` are
compared by **exact divided differences**: with the second point `(σ′, X′)` in the unused
variables `x₄`, `x₅`,

  `R′ⱼ(σ, X) − R′ⱼ(σ′, X′) = (σ − σ′) · Q₃ⱼ + (X − X′) · Q₆ⱼ`

as polynomials over `ℚ` (`ddChk`; no Taylor remainder). At the residue point of a pair,
`Q₃ⱼ`, `Q₆ⱼ` are the partial derivatives of `R′ⱼ`. For each of the `108` pairs with a point
`(x₀, T₀, S₀)`, with `σ₀ = S₀/T₀`, the check `jacO` gives the residues of `Q₃ᵢ`, `Q₆ᵢ`, `Q₃₄`,
`Q₆₄` at `(α, β, γ, σ₀, σ₀, x₀, x₀, u)` for `i = 2` or `3` (`pickJ`), and
`Q₃ᵢ Q₆₄ − Q₃₄ Q₆ᵢ ≢ 0` modulo `7`. The equations `R′₂`, `R′₃` alone never suffice: their
Jacobian vanishes at all `108` points; `(2, 4)` works at `96` points and `(3, 4)` at the other
`12` (`jacCount_ok`). The prototype is `tools/ent24/jac3.py`.
-/

namespace NahmDR

namespace Ent24

open Calc QPoly Univ Univ5 Deriv7 Soft24 BP

/-! ## Divided differences -/

/-- The exact divided difference in the variable `i`, with the second point in the variable
`c`: `N − N[xᵢ := x_c] = (xᵢ − x_c) · ddq i c N`. -/
def ddq (i c : ℕ) (N : QPoly) : QPoly :=
  normalize (N.flatMap fun t => (List.range (t.1.getD i 0)).map fun j =>
    ((t.1.set i j).set c (t.1.getD c 0 + (t.1.getD i 0 - 1 - j)), t.2))

/-- `R′ⱼ` at `σ′` (the variable `x₄`). -/
def RS (j : ℕ) : QPoly := substVar 3 (xA 4) (Rr j)

/-- `R′ⱼ` at `σ′` and `X′` (the variables `x₄`, `x₅`). -/
def RSS (j : ℕ) : QPoly := substVar 6 (xA 5) (RS j)

/-- The divided difference of `R′ⱼ` in `σ`. -/
def Q3 (j : ℕ) : QPoly := ddq 3 4 (Rr j)

/-- The divided difference of `R′ⱼ(σ′, ·)` in `X`. -/
def Q6 (j : ℕ) : QPoly := ddq 6 5 (RS j)

/-- All coefficients are zero. -/
def zeroP (p : QPoly) : Bool := p.all fun t => decide (t.2 = 0)

/-- The variables of `ks` do not occur. -/
def freeL (ks : List ℕ) (p : QPoly) : Bool :=
  p.all fun t => ks.all fun k => decide (t.1.getD k 0 = 0)

/-- The facts on `R′ⱼ`: the exact identity of divided differences; `Q₃ⱼ`, `Q₆ⱼ` are
`7`-integral; `R′ⱼ` is free of `x₄, x₅, x₉` and `R′ⱼ(σ′, X′)` of `x₃, x₆, x₉`; and `R′ⱼ` is
homogeneous of degree `j − 1` in `A₁, …, A₄`. -/
def ddOne (j : ℕ) : Bool :=
  zeroP (normalize (sub (sub (Rr j) (RSS j))
    (add (mul (sub (xA 3) (xA 4)) (Q3 j)) (mul (sub (xA 6) (xA 5)) (Q6 j))))) &&
  intOK (Q3 j) && intOK (Q6 j) && freeL [4, 5, 9] (Rr j) && freeL [3, 6, 9] (RSS j) &&
  (Rr j).all fun t => decide (wdegA t.1 = j - 1) && decide (t.1.getD 4 0 = 0)

/-- The check of the divided differences, `j = 2, 3, 4`. -/
def ddChk : Bool := [2, 3, 4].all ddOne

/-! ## The Jacobian at the residue point of a pair -/

/-- The specialization to the residue point `(α, β, γ, s, s, x, x, u)`. -/
def spJ (α β γ s x u : ℕ) (P : QPoly) : QPoly :=
  substVar 0 (cA (α : ℚ)) (substVar 1 (cA (β : ℚ)) (substVar 2 (cA (γ : ℚ))
    (substVar 3 (cA (s : ℚ)) (substVar 4 (cA (s : ℚ)) (substVar 5 (cA (x : ℚ))
      (substVar 6 (cA (x : ℚ)) (substVar 7 (cA (u : ℚ)) P)))))))

/-- The residue of `P` at the residue point. -/
def jc (α β γ s x u : ℕ) (P : QPoly) : ℕ := (cfA (spJ α β γ s x u P) 0 0).val

/-- `P ≡ jc` at the residue point. -/
def congJ (α β γ s x u : ℕ) (P : QPoly) : Bool :=
  smallOK (normalize (sub (spJ α β γ s x u P) (cA ((jc α β γ s x u P : ℕ) : ℚ))))

/-- `Q₃ᵢ Q₆₄ − Q₃₄ Q₆ᵢ` at the residue point, modulo `7` (with `−1 ≡ 6`). -/
def detJ (α β γ s x u i : ℕ) : ℕ :=
  jc α β γ s x u (Q3 i) * jc α β γ s x u (Q6 4) +
    6 * (jc α β γ s x u (Q3 4) * jc α β γ s x u (Q6 i))

/-- The equation paired with `R′₄`: `2` if that Jacobian is a unit, else `3`. -/
def pickJ (α β γ s x u : ℕ) : ℕ := if detJ α β γ s x u 2 % 7 = 0 then 3 else 2

/-- `σ₀ = S₀/T₀` for an outcome `(kind, x₀, T₀, S₀)`. -/
def sig0 (o : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  ((o.2.2.2 : ZMod 7) * FPoly.finv (o.2.2.1 : ZMod 7)).val

/-- **The Jacobian test of a pair with the point `o`**: `σ₀ T₀ ≡ S₀`, the four residues, and
the determinant is not divisible by `7`. -/
def jacO (α β γ u : ℕ) (o : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide ((sig0 o * o.2.2.1) % 7 = o.2.2.2 % 7) &&
  congJ α β γ (sig0 o) o.2.1 u (Q3 (pickJ α β γ (sig0 o) o.2.1 u)) &&
  congJ α β γ (sig0 o) o.2.1 u (Q6 (pickJ α β γ (sig0 o) o.2.1 u)) &&
  congJ α β γ (sig0 o) o.2.1 u (Q3 4) && congJ α β γ (sig0 o) o.2.1 u (Q6 4) &&
  decide (detJ α β γ (sig0 o) o.2.1 u (pickJ α β γ (sig0 o) o.2.1 u) % 7 ≠ 0)

/-- The Jacobian test at all pairs with a point. -/
def jacChk : Bool := dirs57.all fun d => (List.range 7).all fun u =>
  (pairOut d.1 d.2.1 d.2.2 u).1 != 2 || jacO d.1 d.2.1 d.2.2 u (pairOut d.1 d.2.1 d.2.2 u)

/-- The pairs with a point where the test fails (for inspection; it is empty). -/
def jacBad : List (ℕ × ℕ × ℕ × ℕ) :=
  dirs57.flatMap fun d => ((List.range 7).filter fun u =>
    (pairOut d.1 d.2.1 d.2.2 u).1 == 2 &&
      !jacO d.1 d.2.1 d.2.2 u (pairOut d.1 d.2.1 d.2.2 u)).map fun u => (d.1, d.2.1, d.2.2, u)

/-- The equation paired with `R′₄`, for each pair with a point (for the count: `96` times `2`
and `12` times `3`). -/
def jacPickL : List ℕ :=
  dirs57.flatMap fun d => (List.range 7).filterMap fun u =>
    if (pairOut d.1 d.2.1 d.2.2 u).1 == 2 then
      some (pickJ d.1 d.2.1 d.2.2 (sig0 (pairOut d.1 d.2.1 d.2.2 u))
        (pairOut d.1 d.2.1 d.2.2 u).2.1 u)
    else none

end Ent24

end NahmDR
