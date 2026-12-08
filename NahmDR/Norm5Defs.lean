import NahmDR.Cubic22
import NahmDR.Cen22Defs

/-!
# The norm test of the whole-field assembly: definitions

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.6.
A field of degree five over a regular shift pole would have, at the five places over `7`, the
residues of `h = a + X` equal to the three roots of the cubic

  `q(h) = c₃h³ + c₂h² + c₁h + c₀`, `c₃ = d(d-1)`, `c₂ = -b²(b+2d-1)`, `c₁ = b³(2a-1+b)`,
  `c₀ = -b³a(a-1)`,

and twice the soft residue `s`. Then `G(λ, μ) = ∏ (λh + μ)` over the five places is

  `c₃ G(λ, μ) = -(λs + μ)² Q*(λ, μ)`, `Q*(λ, μ) = -c₃μ³ + c₂μ²λ - c₁μλ² + c₀λ³`,

and the norms of the global units `X, 1 + X, Y, 1 + Y` are `±1`:

  `G(1, -a) = ±1`, `G(1, 1-a) = ±1`, `G(-d, b²) = ±G(1, 0)`, `G(1-d, b²) = ±G(1, 0)`.

`norm5Chk` says that this never happens for a regular residue matrix; `Norm5Data.lean` evaluates
it. `tools/norm5/norm5.py` is the python version.
-/

namespace NahmDR

namespace Norm5

open Cen22 (regular)

open Cubic22 (k3 k2 k1 k0 discQ)

section Alg

variable {R : Type*} [CommRing R]

/-- `Q*(λ, μ) = λ³ q(-μ/λ)` for `q = c₃z³ + c₂z² + c₁z + c₀`. -/
def Qs (c3 c2 c1 c0 l m : R) : R :=
  -(c3 * m ^ 3) + c2 * m ^ 2 * l - c1 * m * l ^ 2 + c0 * l ^ 3

/-- `c₃ G(λ, μ)` in the configuration of degree five. -/
def Gc (a b d s l m : R) : R :=
  -((l * s + m) ^ 2 * Qs (k3 d) (k2 b d) (k1 a b) (k0 a b) l m)

theorem map_k3 {S : Type*} [CommRing S] (φ : R →+* S) (d : R) : φ (k3 d) = k3 (φ d) := by
  simp only [k3, map_sub, map_mul, map_one]

theorem map_Gc {S : Type*} [CommRing S] (φ : R →+* S) (a b d s l m : R) :
    φ (Gc a b d s l m) = Gc (φ a) (φ b) (φ d) (φ s) (φ l) (φ m) := by
  simp only [Gc, Qs, k3, k2, k1, k0, map_sub, map_add, map_mul, map_pow, map_neg, map_one,
    map_ofNat]

end Alg

/-- The four norm conditions with the signs `e₁, …, e₄`. -/
def normOK (a b d s e1 e2 e3 e4 : ZMod 7) : Bool :=
  decide (Gc a b d s 1 (-a) = k3 d * e1) && decide (Gc a b d s 1 (1 - a) = k3 d * e2) &&
    decide (Gc a b d s (-d) (b ^ 2) = Gc a b d s 1 0 * e3) &&
      decide (Gc a b d s (1 - d) (b ^ 2) = Gc a b d s 1 0 * e4)

/-- The signs. -/
def sgns : List (ZMod 7) := [1, -1]

/-- **The norm test**: for a regular residue matrix with `c₃ ≠ 0`, no soft residue and no signs
satisfy the four norm conditions. -/
def norm5Chk : Bool :=
  (List.range 7).all fun a => (List.range 7).all fun b => (List.range 7).all fun d =>
    (List.range 7).all fun s =>
      !regular (a : ZMod 7) (b : ZMod 7) (d : ZMod 7) || decide (k3 (d : ZMod 7) = 0) ||
        sgns.all fun e1 => sgns.all fun e2 => sgns.all fun e3 => sgns.all fun e4 =>
          !normOK (a : ZMod 7) (b : ZMod 7) (d : ZMod 7) (s : ZMod 7) e1 e2 e3 e4

/-- A regular residue matrix has `b ≠ 0` and a cubic with nonzero discriminant. -/
def regChk : Bool :=
  (List.range 7).all fun a => (List.range 7).all fun b => (List.range 7).all fun d =>
    !regular (a : ZMod 7) (b : ZMod 7) (d : ZMod 7) ||
      (decide ((b : ZMod 7) ≠ 0) && decide (discQ (a : ZMod 7) (b : ZMod 7) (d : ZMod 7) ≠ 0))

end Norm5

end NahmDR
