import Mathlib

/-!
# The formal coefficients `λⱼ` (Section 3)

Definitions for "Classification of symmetric rank-two modular Nahm sums"
(arXiv:2611.12868, version of 8 November 2026), Section 3, pp. 11–12.

STATUS: frozen on 15 November 2026, after a row-by-row comparison with Section 3 checked by the
author (`docs/freeze_review.md`). Do not edit the definitions without a new review. Every
definition below transcribes one display of Section 3. A line-by-line Python mirror
(`tools/lean_mirror.py`) agrees exactly with the independent reference implementation for
`Ψ₁, …, Ψ₅` at random rational points (`tools/test_mirror.py`), and `NahmDR/LamOne.lean` proves the
closed form of `λ₁` from these definitions.

Notation of the paper:
* `A = (a b; b d)`, linear shifts `β = (B, C)`, `X = x/(1 - x)`, `Y = y/(1 - y)`;
* `P₀(u) = u`, `P_{n+1}(u) = u(1 + u)P_n'(u)`;
* `U_n(z) = -∑_{j=0}^{⌊(n+2)/2⌋} B_j (-1)^{n-2j+2} / (j! (n-2j+2)!) ∑_i P_{n-j}(X_i) z_i^{n-2j+2}
            - 1_{n=1} (B z₁ + C z₂)`, with Bernoulli numbers `B₁ = -1/2`;
* `∑_j T_j s^{2j} = E exp(∑_{n≥1} U_n(z) sⁿ)` for the centred Gaussian of covariance
  `(A + diag(X, Y))⁻¹`;
* `∑_{j≥1} λ_j t^j = log ∑_{j≥0} T_j t^j`, and `Ψ_j = D^{3j} λ_j` with `D = (a + X)(d + Y) - b²`.
-/

noncomputable section

namespace NahmDR

open Finset

/-- `P₀(u) = u` and `P_{n+1}(u) = u (1 + u) P_n'(u)` (Section 3). The coefficients are integers. -/
def Pn : ℕ → Polynomial ℤ
  | 0 => Polynomial.X
  | n + 1 => Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative (Pn n)

section Series

variable {R : Type*} [CommSemiring R]

/-- Cauchy product of two coefficient sequences, i.e. multiplication of formal power series in one
variable, written on coefficients. -/
def cauchy (f g : ℕ → R) : ℕ → R :=
  fun n => ∑ k ∈ range (n + 1), f k * g (n - k)

/-- The coefficient sequence of the constant series `1`. -/
def unitSeq : ℕ → R :=
  fun n => if n = 0 then 1 else 0

/-- `cpow f k` is the coefficient sequence of the `k`-th power of the series with coefficients `f`. -/
def cpow (f : ℕ → R) : ℕ → ℕ → R
  | 0 => unitSeq
  | k + 1 => cauchy (cpow f k) f

end Series

variable {F : Type*} [Field F] [CharZero F]

/-- `P_k(u)` for `u ∈ F`. -/
def evalP (k : ℕ) (u : F) : F :=
  (Pn k).eval₂ (Int.castRingHom F) u

/-- `U_n(z₁, z₂)` of Section 3, a polynomial in the Gaussian variables `z₁ = X 0`, `z₂ = X 1`.
Here `X Y` are the values of `X = x/(1-x)` and `Y = y/(1-y)`, and `B C` are the linear shifts. -/
def U (B C X Y : F) (n : ℕ) : MvPolynomial (Fin 2) F :=
  -(∑ j ∈ range ((n + 2) / 2 + 1),
      MvPolynomial.C ((bernoulli j : F) * (-1 : F) ^ (n + 2 - 2 * j) /
          ((Nat.factorial j : F) * (Nat.factorial (n + 2 - 2 * j) : F))) *
        (MvPolynomial.C (evalP (n - j) X) * MvPolynomial.X 0 ^ (n + 2 - 2 * j) +
          MvPolynomial.C (evalP (n - j) Y) * MvPolynomial.X 1 ^ (n + 2 - 2 * j))) -
    (if n = 1 then MvPolynomial.C B * MvPolynomial.X 0 + MvPolynomial.C C * MvPolynomial.X 1
      else 0)

/-- Coefficients of `exp(f)` for a series `f` with `f 0 = 0`. The value at `n` is exact, because
`f^k` has no terms below degree `k`. -/
def expSeq (f : ℕ → MvPolynomial (Fin 2) F) : ℕ → MvPolynomial (Fin 2) F :=
  fun n => ∑ k ∈ range (n + 1), MvPolynomial.C ((Nat.factorial k : F)⁻¹) * cpow f k n

/-- Coefficients of `log(1 + u)` for a series `u` with `u 0 = 0`. -/
def logSeq (u : ℕ → F) : ℕ → F :=
  fun n => ∑ k ∈ range (n + 1),
    if k = 0 then 0 else (-1 : F) ^ (k + 1) / (k : F) * cpow u k n

/-- The Gaussian moment `E[z₁^i z₂^k]` for the covariance matrix `(s11 s12; s12 s22)`
(Isserlis–Wick): the sum over `m` counts the `m` mixed pairings. -/
def moment (s11 s12 s22 : F) (i k : ℕ) : F :=
  ∑ m ∈ range (min i k + 1),
    if (i - m) % 2 = 0 ∧ (k - m) % 2 = 0 then
      (Nat.factorial i : F) * (Nat.factorial k : F) /
          ((Nat.factorial ((i - m) / 2) : F) * (Nat.factorial ((k - m) / 2) : F) *
            (Nat.factorial m : F) * (2 : F) ^ ((i - m) / 2 + (k - m) / 2)) *
        s11 ^ ((i - m) / 2) * s22 ^ ((k - m) / 2) * s12 ^ m
    else 0

/-- The Wick expectation `E[p(z)]`, extended linearly from the moments. -/
def wick (s11 s12 s22 : F) (p : MvPolynomial (Fin 2) F) : F :=
  ∑ m ∈ p.support, MvPolynomial.coeff m p * moment s11 s12 s22 (m 0) (m 1)

/-- The Hessian determinant `D = (a + X)(d + Y) - b²`. -/
def hessDet (a b d X Y : F) : F :=
  (a + X) * (d + Y) - b ^ 2

/-- `T_j`: the coefficient of `s^{2j}` in `E exp(∑_{n ≥ 1} U_n(z) sⁿ)`, for the covariance
`(A + diag(X, Y))⁻¹ = D⁻¹ (d + Y, -b; -b, a + X)`. -/
def Tcoeff (a b d B C X Y : F) (j : ℕ) : F :=
  let D := hessDet a b d X Y
  wick ((d + Y) / D) (-b / D) ((a + X) / D)
    (expSeq (fun n => if n = 0 then 0 else U B C X Y n) (2 * j))

/-- `λ_j`: the coefficient of `t^j` in `log ∑_{j ≥ 0} T_j t^j` (note `T₀ = 1`). -/
def lam (a b d B C X Y : F) (j : ℕ) : F :=
  logSeq (fun k => if k = 0 then 0 else Tcoeff a b d B C X Y k) j

/-- The polynomial numerators `Ψ_j = D^{3j} λ_j`. -/
def Psi (a b d B C X Y : F) (j : ℕ) : F :=
  hessDet a b d X Y ^ (3 * j) * lam a b d B C X Y j

end NahmDR
