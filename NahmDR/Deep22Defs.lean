import NahmDR.Wt22Defs

/-!
# Lemma 22.2 (deep nonsoft places): the polynomials and the checks

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.3. At a
nonsoft place with `v(D) > k` the weighted identities `Cⱼ(L, T, W) + Eⱼ = 0`, `j = 2, 3, 4`,
have no solution. The proof scales the three forms by the dominant one of `L, T, W` and reads
the result modulo `7`, or, on the ramified boundary, along its Newton polygon. This file has the
scaled forms as polynomials in two variables `x₀, x₁` (monomials of length `36`, as everywhere
in the chart), and the Boolean checks on their coefficients. `Deep22Data.lean` evaluates the
checks and `Deep22.lean` uses them.

**Classes.** `clsOK L cls p` says that every term of `p` lies in one of the classes `(v, d)` of
the list `cls`: its coefficient is divisible by `7^v` and its degree in the variables of `L` is
at least `d`. At a point whose coordinates in `L` are at most `μ ≤ 1`, such a polynomial is at
most `max 7^{-v} μ^d`.

**The forms.**
* `F0 = C₂(ℓ, 1, ζ)`: `T` dominates. The constant term `405` is a unit.
* `Gw = C₂/W²` in `a = L²/W`, `g = LT/W`, `c = T²/W`: `W` dominates. The constant term is `48`.
* `Pj j = Cⱼ(1, t, z)`: `L` dominates. Modulo `7` the ideal `(P₂, P₃, P₄)` is `(t, z)`
  (`certT`, `certZ`), and `Pⱼ = t Aⱼ + z Bⱼ` with `A₂ ≡ 1`, `A₃ ≡ 0`, `B₃ ≡ 1` modulo `(t, z)`.
* `Fz j = Cⱼ(ℓ, 1, 1 + Z)` and `Fr j = Cⱼ(ℓ, 1, 1 + ρℓ)`: the ramified boundary `T² ~ W`. The
  coefficients `Gr j k` of `ℓᵏ` in `Fr j` carry the Newton polygon:
  `Fr 3 = c₃ + 7(⋯)ℓ + 7(⋯)ℓ² + κ(ρ)ℓ³ + ⋯` with `c₃ = 7γ`, and
  `Fr 4 = 49(⋯) + 7g(ρ)ℓ + 7(⋯)ℓ² + 7(⋯)ℓ³ + q₄(ρ)ℓ⁴ + ⋯`; at `ρ ≡ 1, 4` the numbers `κ(ρ)` and
  `Θ(ρ) = γ q₄(ρ) - κ(ρ) g(ρ)` are units.

`tools/deep22/` has the python version of all the checks.
-/

namespace NahmDR

namespace Deep22

open Calc QPoly Univ Deriv7 FPoly Top5 Cen22 Trunc22 Wt22

/-! ## Classes of terms -/

/-- `7^v` divides the numerator. -/
def numDvd (v : ℕ) (c : ℚ) : Bool := decide ((7 : ℤ) ^ v ∣ c.num)

/-- Every term lies in one of the classes `(v, d)`: coefficient divisible by `7^v`, degree in the
variables of `L` at least `d`. -/
def clsOK (L : List ℕ) (cls : List (ℕ × ℕ)) (p : QPoly) : Bool :=
  p.all fun t => cls.any fun vd => numDvd vd.1 t.2 && decide (vd.2 ≤ sdegL L t.1)

/-- `p - c`, for a rational `c`. -/
def subC (p : QPoly) (c : ℚ) : QPoly := normalize (sub p (const nvC c))

/-- `p - c`, for a natural `c`. -/
def subN (p : QPoly) (c : ℕ) : QPoly := normalize (sub p (cC c))

/-- The polynomial is `0`. -/
def isZero (p : QPoly) : Bool := decide (normalize p = [])

/-- `p ≡ c (mod 7)` after the substitution `x₁ := r`. -/
def resAt (r c : ℕ) (p : QPoly) : Bool :=
  smallOK (normalize (sub (substVar 1 (cC r) p) (cC c)))

/-! ## Dividing by a variable -/

/-- The terms that contain the variable `i`. -/
def withV (i : ℕ) (p : QPoly) : QPoly := p.filter fun t => decide (t.1.getD i 0 ≠ 0)

/-- The other terms. -/
def noV (i : ℕ) (p : QPoly) : QPoly := p.filter fun t => !decide (t.1.getD i 0 ≠ 0)

/-- Every term contains the variable `i`. -/
def hasV (i : ℕ) (p : QPoly) : Bool := p.all fun t => decide (t.1.getD i 0 ≠ 0)

/-- Lower the exponent of the variable `i` by one. -/
def lowerV (i : ℕ) (p : QPoly) : QPoly := p.map fun t => (t.1.set i (t.1.getD i 0 - 1), t.2)

/-! ## The scaled forms -/

/-- `C₂(ℓ, 1, ζ)`, with `ℓ = x₀`, `ζ = x₁`. -/
def F0 : QPoly := formOf 2 (xC 0) (cC 1) (xC 1)

/-- `C₂(L, T, W)/W²` in `a = L²/W = x₀`, `g = LT/W = x₁`, `c = T²/W = x₂`:
`48 + 6a + 96g + 450c + ag + 18g² + 135gc + 405c²`. -/
def Gw : QPoly :=
  add (cC 48) (add (smul 6 (xC 0)) (add (smul 96 (xC 1)) (add (smul 450 (xC 2))
    (add (mul (xC 0) (xC 1)) (add (smul 18 (mul (xC 1) (xC 1)))
      (add (smul 135 (mul (xC 1) (xC 2))) (smul 405 (mul (xC 2) (xC 2)))))))))

/-- `Pⱼ = Cⱼ(1, t, z)`, with `t = x₀`, `z = x₁`. -/
def Pj (j : ℕ) : QPoly := formOf j (cC 1) (xC 0) (xC 1)

/-- `Aⱼ = Pⱼ(t, 0)/t`. -/
def PA (j : ℕ) : QPoly := lowerV 0 (noV 1 (Pj j))

/-- `Bⱼ = (Pⱼ - Pⱼ(t, 0))/z`. -/
def PB (j : ℕ) : QPoly := lowerV 1 (withV 1 (Pj j))

/-- `Cⱼ(ℓ, 1, 1 + Z)`, with `ℓ = x₀`, `Z = x₁`. -/
def Fz (j : ℕ) : QPoly := formOf j (xC 0) (cC 1) (add (cC 1) (xC 1))

/-- `Cⱼ(ℓ, 1, 1 + ρℓ)`, with `ℓ = x₀`, `ρ = x₁`. -/
def Fr (j : ℕ) : QPoly := formOf j (xC 0) (cC 1) (add (cC 1) (mul (xC 1) (xC 0)))

/-- The coefficient of `ℓᵏ` in `Fr j`, a polynomial in `ρ`. -/
def Gr (j k : ℕ) : QPoly := groupAt 0 k (Fr j)

/-- `48 Z²`. -/
def lead0 : QPoly := smul 48 (mul (xC 1) (xC 1))

/-- The quadratic form `24ℓ² + 96ℓZ + 48Z²` of `Fz 2`. -/
def quad2 : QPoly :=
  add (smul 24 (mul (xC 0) (xC 0))) (add (smul 96 (mul (xC 0) (xC 1)))
    (smul 48 (mul (xC 1) (xC 1))))

/-- `c₃ = C₃(0, 1, 1) = 7γ`. -/
def c3 : ℚ := 316323 / 2

/-- `γ = c₃/7`. -/
def gam : ℚ := 45189 / 2

/-- `g(ρ)`: the coefficient of `ℓ` in `Fr 4`, divided by `7`. -/
def g41 : QPoly := smul (1 / 7) (Gr 4 1)

/-- `Θ(ρ) = γ q₄(ρ) - κ(ρ) g(ρ)`. -/
def Theta : QPoly := sub (smul gam (Gr 4 4)) (mul (Gr 3 3) g41)

/-! ## The certificates of `(P₂, P₃, P₄) = (t, z)` modulo `7` -/

/-- The monomial `x₀ⁱ x₁ᵏ`. -/
def mon2 (i k : ℕ) : Mon := [i, k] ++ List.replicate 34 0

/-- The polynomial with the terms `c x₀ⁱ x₁ᵏ`. -/
def polyOf (l : List (ℚ × ℕ × ℕ)) : QPoly := l.map fun t => (mon2 t.2.1 t.2.2, t.1)

/-- A small step with the constant `1` and no units: `∑ gᵢ sᵢ ≡ r (mod 7)`. -/
def smallStep (gs : List QPoly) (r : QPoly) : Step := ⟨false, gs, 1, [], [], r, 1⟩

/-- `t ≡ g₂ P₂ + g₃ P₃ + g₄ P₄ (mod 7)`. -/
def certT : List QPoly :=
  [polyOf [(1, 0, 0), (3, 0, 1), (6, 0, 2), (2, 0, 3), (2, 1, 0), (5, 1, 1), (6, 1, 2), (1, 2, 0),
      (6, 2, 1), (1, 2, 2), (3, 3, 0), (2, 3, 1), (2, 4, 0), (6, 4, 1), (6, 5, 0), (5, 6, 0)],
    polyOf [(1, 0, 0), (1, 0, 1), (4, 1, 0), (2, 1, 1), (4, 2, 0), (5, 3, 0)],
    polyOf [(5, 0, 0), (5, 0, 1), (2, 1, 0), (2, 2, 0)]]

/-- `z ≡ g₂ P₂ + g₃ P₃ + g₄ P₄ (mod 7)`. -/
def certZ : List QPoly :=
  [polyOf [(2, 0, 1), (1, 0, 2), (2, 0, 3), (6, 1, 0), (4, 1, 1), (2, 1, 2), (1, 2, 0), (3, 2, 1),
      (3, 2, 2), (4, 3, 0), (5, 3, 1), (2, 4, 0), (4, 4, 1), (1, 5, 0), (1, 6, 0)],
    polyOf [(1, 0, 0), (6, 0, 1), (1, 0, 2), (6, 0, 3), (1, 1, 0), (3, 1, 1), (6, 1, 2), (3, 2, 0),
      (1, 2, 2), (4, 3, 0)],
    polyOf [(2, 0, 0), (1, 0, 1), (5, 0, 2), (3, 1, 0), (6, 2, 0)]]

/-! ## The checks -/

/-- Every form has weight `2j`: `i + m + 2l = 2j` for every term `c Lⁱ Tᵐ Wˡ` of `Cⱼ`. -/
def tabChk : Bool :=
  [1, 2, 3, 4].all fun j => (cTab j).all fun t => decide (t.2.1 + t.2.2.1 + 2 * t.2.2.2 = 2 * j)

/-- `T` dominates: `C₂(ℓ, 1, ζ) = 405 + (terms with ℓ or ζ)`. -/
def chkT : Bool := intOK (subN F0 405) && clsOK [0, 1] [(0, 1)] (subN F0 405)

/-- `W` dominates: `Gw = 48 + (terms with a, g or c)`. -/
def chkW : Bool := intOK (subN Gw 48) && clsOK [0, 1, 2] [(0, 1)] (subN Gw 48)

/-- `L` dominates: the ideal `(P₂, P₃, P₄)` contains `t` and `z` modulo `7`. -/
def chkI : Bool :=
  stepOK nvC [Pj 2, Pj 3, Pj 4] [] (smallStep certT (xC 0)) &&
    stepOK nvC [Pj 2, Pj 3, Pj 4] [] (smallStep certZ (xC 1))

/-- `L` dominates: `Pⱼ = t Aⱼ + z Bⱼ`, `j = 2, 3`, with `A₂ ≡ 1`, `A₃ ≡ 0`, `B₃ ≡ 1` modulo
`(t, z)` and `B₂` integral. -/
def chkL : Bool :=
  hasV 0 (noV 1 (Pj 2)) && hasV 1 (withV 1 (Pj 2)) && hasV 0 (noV 1 (Pj 3)) &&
    hasV 1 (withV 1 (Pj 3)) && intOK (subN (PA 2) 1) && clsOK [0, 1] [(0, 1)] (subN (PA 2) 1) &&
    intOK (PB 2) && intOK (PA 3) && clsOK [0, 1] [(0, 1)] (PA 3) && intOK (subN (PB 3) 1) &&
    clsOK [0, 1] [(0, 1)] (subN (PB 3) 1)

/-- The ramified boundary, in `ℓ, Z`: `Fz 2 - 48Z²` has only terms divisible by `7` or by `ℓ`;
`Fz 3 - c₃` has only terms divisible by `7` (and of positive degree) or of degree at least three;
`Fz 2` minus its quadratic form has only terms divisible by `7` or of degree at least three. -/
def chkZ : Bool :=
  let r0 := normalize (sub (Fz 2) lead0)
  let r1 := subC (Fz 3) c3
  let r2 := normalize (sub (Fz 2) quad2)
  intOK r0 && clsOK [0] [(1, 0), (0, 1)] r0 && intOK r1 && clsOK [0, 1] [(1, 1), (0, 3)] r1 &&
    intOK r2 && clsOK [0, 1] [(1, 0), (0, 3)] r2

/-- The Newton polygon of `Fr 3`: degree five in `ℓ`; `c₃`, two coefficients divisible by `7`,
then `κ(ρ)` with `κ(1) ≡ 6`, `κ(4) ≡ 1`. -/
def chkR3 : Bool :=
  decide (maxExp 0 (Fr 3) < 6) && isZero (sub (Gr 3 0) (const nvC c3)) &&
    intOK (Gr 3 1) && clsOK [] [(1, 0)] (Gr 3 1) && intOK (Gr 3 2) && clsOK [] [(1, 0)] (Gr 3 2) &&
    intOK (Gr 3 3) && intOK (Gr 3 4) && intOK (Gr 3 5) && resAt 1 6 (Gr 3 3) &&
    resAt 4 1 (Gr 3 3)

/-- The Newton polygon of `Fr 4`: degree six in `ℓ`; a constant divisible by `49`, then
`7g(ρ)`, two coefficients divisible by `7`, then `q₄(ρ)`; and `Θ(1) ≡ 2`, `Θ(4) ≡ 1`. -/
def chkR4 : Bool :=
  decide (maxExp 0 (Fr 4) < 7) && intOK (Gr 4 0) && clsOK [] [(2, 0)] (Gr 4 0) &&
    intOK g41 && isZero (sub (Gr 4 1) (smul 7 g41)) && intOK (Gr 4 2) &&
    clsOK [] [(1, 0)] (Gr 4 2) && intOK (Gr 4 3) && clsOK [] [(1, 0)] (Gr 4 3) &&
    intOK (Gr 4 4) && intOK (Gr 4 5) && intOK (Gr 4 6) && intOK Theta && resAt 1 2 Theta &&
    resAt 4 1 Theta

end Deep22

end NahmDR
