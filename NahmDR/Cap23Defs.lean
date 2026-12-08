import NahmDR.Cen23Defs
import NahmDR.Cubic22

/-!
# Section 23.9: the local lengths at the critical points (definitions)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.9,
"Determinant support and local lengths". For `b` a unit, at a determinant point with
`h = a + X`, the local length is `m + 2` where `m` is the multiplicity of `h̄` as a root of
`q_A`; only the roots outside the excluded factors

  `h (h - a) (h - a + 1) (b² - dh) (b² + (1 - d)h)`

occur at places (they are the letters `X, 1 + X, Y, 1 + Y` and the chart `h = 0`), and for every
matrix residue there is at most one such root, a single linear factor (types `16, 60, 16, 6`).

`Soft22.lean` counts the solutions in a residue disc with the series
`G(s) = 1 - Y((1 - Xs)^{1/b}(1 + s)^{-a/b} - 1) - (1 - Xs)^{d/b}(1 + s)^{(b² - ad)/b}`.
Here `Pg n a b d X Y = n! bⁿ Gₙ` is an integer polynomial (`dsc F b i = i! bⁱ C(F/b, i)`), and
Strassmann's theorem bounds the number of zeros by the first `n` with `Gₙ` a unit.

* `splitZ`: `q_A` splits over `𝔽₇` with the roots `qr a b d 0, 1, 2` (Vieta, by degree).
* `rootsOK`: every root is excluded or the critical root `critZ`.
* `capZ`: the first `n ≥ 1` with `Pg n ≠ 0` at the critical point `(critX, critY)`.
* `capAll`: the checks for every row of `M23` with `b ≠ 0`; the cap is at most five, and five
  exactly for the six rows `six23` (`sixChk`).
-/

namespace NahmDR

namespace Cap23

open Cubic22

section Gen

variable {R : Type*} [CommRing R]

/-- `∏_{k < i} (F - k b)`, which is `i! bⁱ C(F/b, i)`. -/
def dsc (F b : R) (i : ℕ) : R := ∏ k ∈ Finset.range i, (F - (k : R) * b)

/-- `Σᵢ C(n, i) dsc(F, b, i) κⁱ dsc(F', b, n - i)`, which is `n! bⁿ` times the coefficient of
`sⁿ` in `(1 + κs)^{F/b} (1 + s)^{F'/b}`. -/
def cprod (F F' b κ : R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : R) * dsc F b i * κ ^ i * dsc F' b (n - i)

/-- `n! bⁿ Gₙ` (`n ≥ 1`). -/
def Pg (n : ℕ) (a b d X Y : R) : R :=
  -Y * cprod 1 (-a) b (-X) n - cprod d (b ^ 2 - a * d) b (-X) n

end Gen

/-! ## The roots of `q_A` modulo `7` -/

/-- The multiplicity of `r` as a root of `q_A` (by the Taylor coefficients). -/
def multZ (a b d r : ZMod 7) : ℕ :=
  if qcub a b d r ≠ 0 then 0 else if dqcub a b d r ≠ 0 then 1 else
    if 3 * k3 d * r + k2 b d ≠ 0 then 2 else 3

/-- The roots of `q_A` in `𝔽₇`, with multiplicity. -/
def rootsZ (a b d : ZMod 7) : List (ZMod 7) :=
  (List.range 7).flatMap fun i => List.replicate (multZ a b d (i : ZMod 7)) (i : ZMod 7)

/-- The roots, padded with the first one. -/
def qr (a b d : ZMod 7) (i : ℕ) : ZMod 7 := (rootsZ a b d).getD i ((rootsZ a b d).getD 0 0)

def vieta3 (c k2 k1 k0 r1 r2 r3 : ZMod 7) : Bool :=
  decide (k2 = -(c * (r1 + r2 + r3))) && decide (k1 = c * (r1 * r2 + r1 * r3 + r2 * r3)) &&
    decide (k0 = -(c * (r1 * r2 * r3)))

def vieta2 (c k1 k0 r1 r2 : ZMod 7) : Bool :=
  decide (k1 = -(c * (r1 + r2))) && decide (k0 = c * (r1 * r2))

def vieta1 (c k0 r1 : ZMod 7) : Bool := decide (k0 = -(c * r1))

/-- `q_A` splits over `𝔽₇` with the roots `qr a b d 0, 1, 2`. -/
def splitZ (a b d : ZMod 7) : Bool :=
  if k3 d ≠ 0 then vieta3 (k3 d) (k2 b d) (k1 a b) (k0 a b) (qr a b d 0) (qr a b d 1) (qr a b d 2)
  else if k2 b d ≠ 0 then vieta2 (k2 b d) (k1 a b) (k0 a b) (qr a b d 0) (qr a b d 1)
  else if k1 a b ≠ 0 then vieta1 (k1 a b) (k0 a b) (qr a b d 0)
  else decide (k0 a b ≠ 0)

/-- The excluded roots: `h = 0, a, a - 1`, `b² = dh`, `b² + (1 - d)h = 0`. -/
def exclZ (a b d h : ZMod 7) : Bool :=
  decide (h = 0) || decide (h = a) || decide (h = a - 1) || decide (b ^ 2 = d * h) ||
    decide (b ^ 2 + (1 - d) * h = 0)

/-- The roots that are not excluded. -/
def critL (a b d : ZMod 7) : List (ZMod 7) := (rootsZ a b d).filter fun r => !exclZ a b d r

/-- The critical root (`0` if there is none). -/
def critZ (a b d : ZMod 7) : ZMod 7 := (critL a b d).headD 0

def hasCritZ (a b d : ZMod 7) : Bool := !(critL a b d).isEmpty

/-- Every root is excluded or the critical root. -/
def rootsOK (a b d : ZMod 7) : Bool :=
  ([0, 1, 2] : List ℕ).all fun i => exclZ a b d (qr a b d i) || decide (qr a b d i = critZ a b d)

/-- The residue point of the critical root: `X = h - a`, `Y = b²/h - d`. -/
def critX (a b d : ZMod 7) : ZMod 7 := critZ a b d - a

def critY (a b d : ZMod 7) : ZMod 7 := b ^ 2 * (critZ a b d)⁻¹ - d

/-- The cap at the critical point: the first `n ≥ 1` with `Pₙ ≠ 0`. -/
def capZ (a b d : ZMod 7) : ℕ :=
  ((([1, 2, 3, 4, 5, 6] : List ℕ).find? fun n =>
    decide (Pg n a b d (critX a b d) (critY a b d) ≠ 0))).getD 7

/-- The checks for a row with `b ≠ 0`. -/
def capChk (a b d : ℕ) : Bool :=
  splitZ (a : ZMod 7) (b : ZMod 7) (d : ZMod 7) && rootsOK (a : ZMod 7) (b : ZMod 7) (d : ZMod 7) &&
    (!hasCritZ (a : ZMod 7) (b : ZMod 7) (d : ZMod 7) ||
      (decide (critZ (a : ZMod 7) (b : ZMod 7) (d : ZMod 7) ≠ 0) &&
        decide (capZ (a : ZMod 7) (b : ZMod 7) (d : ZMod 7) ≤ 5) &&
        decide (Pg (capZ (a : ZMod 7) (b : ZMod 7) (d : ZMod 7)) (a : ZMod 7) (b : ZMod 7)
          (d : ZMod 7) (critX (a : ZMod 7) (b : ZMod 7) (d : ZMod 7))
          (critY (a : ZMod 7) (b : ZMod 7) (d : ZMod 7)) ≠ 0)))

/-- All rows of `M23` with `b ≠ 0`. -/
def capAll : Bool := Cen23.M23.all fun t => decide (t.2.1 = 0) || capChk t.1 t.2.1 t.2.2

/-- The six rows with a cap-five critical point. -/
def six23 : List (ℕ × ℕ × ℕ) := [(2, 2, 6), (2, 5, 6), (4, 1, 4), (4, 6, 4), (6, 2, 2), (6, 5, 2)]

/-- The cap is five exactly at the six rows. -/
def sixChk : Bool :=
  Cen23.M23.all fun t => decide (t.2.1 = 0) ||
    (decide (hasCritZ (t.1 : ZMod 7) (t.2.1 : ZMod 7) (t.2.2 : ZMod 7) = true ∧
      capZ (t.1 : ZMod 7) (t.2.1 : ZMod 7) (t.2.2 : ZMod 7) = 5) == decide (t ∈ six23))

end Cap23

end NahmDR
