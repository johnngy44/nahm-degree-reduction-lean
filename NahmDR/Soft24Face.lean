import NahmDR.Soft24Wt
import NahmDR.Soft24Approx

/-!
# Theorem 24.1: the faces

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 24.1 and
24.2. Every boundary record of `Pⱼ` has a coefficient `c Fⁿ h^α (1 + h)^β V^γ` (`bdFull`). Its
full exponent `(n, l, i, t, α, β, γ)` in `F, D, Z, π, h, 1 + h, V` is a vector `E7 r : V7`.

The thirteen lower faces of the Newton polyhedron (`A, B, C, D, E, AB, AE, BC, CD, CE, DE, CDE,
ABCE`, numbered `0, …, 12`) carry a base vertex and at most two ratio vectors `r₁, r₂`; every
record of the face has full exponent `E₀ + c₁ r₁ + c₂ r₂` with `c₁, c₂ ≥ 0` (`faceCo`). So the
face part of `Pⱼ` is `M7 E₀ · Nⱼ(y₁, y₂)`, `yₖ = M7 rₖ`, with a polynomial `Nⱼ` with rational
coefficients (`facePoly`, `lead_eq`): for `ABCE` it is the paper's `p₂, p₃, p₄` in `R, S`. The
ratios are units on the face (`faceWit`: each `rₖ` joins the base to another vertex of the face).

**Certificates.** For every face, `Σⱼ Aⱼ Nⱼ = y^α + 7E` with `7`-integral `Aⱼ, E` (`certA`,
`certAl`, `certE`; `tools/soft24/facecert.py`). If all `‖Nⱼ(y)‖ < 1` at units `y`, the left side
is small and the right side is a unit (`cert_false`). For `ABCE` this is the paper's identity
`A₂N₂ + A₃N₃ + A₄N₄ = 1` in `𝔽₇[R, S]`; for the other faces the paper's arguments (ratios that
must equal both 3 and 2, the system `3N - 6W - 2M = 0`, …) are such identities.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Deriv7

namespace NahmDR.Soft24

/-! ## Exponent vectors -/

/-- An exponent vector in `F, D, Z, π, h, 1 + h, V`. -/
structure V7 where
  f : ℤ
  d : ℤ
  z : ℤ
  p : ℤ
  h : ℤ
  g : ℤ
  v : ℤ
deriving DecidableEq

def V7.add (a b : V7) : V7 := ⟨a.f + b.f, a.d + b.d, a.z + b.z, a.p + b.p, a.h + b.h, a.g + b.g, a.v + b.v⟩

def V7.smul (k : ℕ) (a : V7) : V7 :=
  ⟨k * a.f, k * a.d, k * a.z, k * a.p, k * a.h, k * a.g, k * a.v⟩

/-- A boundary entry `(c, (n, l, i, t), (α, β, γ), q, cert)`. -/
abbrev BdEnt := ℚ × Rec × (ℕ × ℕ × ℕ) × ℕ × List (ℕ × ℕ)

/-- The full exponent of a boundary entry. -/
def E7 (r : BdEnt) : V7 :=
  ⟨r.2.1.1, r.2.1.2.1, r.2.1.2.2.1, r.2.1.2.2.2, r.2.2.1.1, r.2.2.1.2.1, r.2.2.1.2.2⟩

/-! ## The face data -/

/-- The vertices of the faces. -/
def faceV : ℕ → List ℕ
  | 0 => [0]
  | 1 => [1]
  | 2 => [2]
  | 3 => [3]
  | 4 => [4]
  | 5 => [0, 1]
  | 6 => [0, 4]
  | 7 => [1, 2]
  | 8 => [2, 3]
  | 9 => [2, 4]
  | 10 => [3, 4]
  | 11 => [2, 3, 4]
  | 12 => [0, 1, 2, 4]
  | _ => []

/-- The base vertex. -/
def faceB : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 0
  | 6 => 0
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 3
  | 11 => 2
  | 12 => 0
  | _ => 0

/-- The first ratio vector. -/
def faceR1 : ℕ → V7
  | 0 => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | 5 => ⟨-1, 1, 1, -1, 1, 0, 0⟩
  | 6 => ⟨-2, 2, 0, -1, 3, 1, 1⟩
  | 7 => ⟨-1, 1, -1, 0, 2, 1, 1⟩
  | 8 => ⟨0, 1, -1, 0, 1, 0, 1⟩
  | 9 => ⟨0, 0, -2, 1, 1, 1, 1⟩
  | 10 => ⟨0, -2, 0, 1, -1, 1, -1⟩
  | 11 => ⟨0, 1, -1, 0, 1, 0, 1⟩
  | 12 => ⟨-1, 1, 1, -1, 1, 0, 0⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- The second ratio vector. -/
def faceR2 : ℕ → V7
  | 0 => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | 6 => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | 7 => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | 8 => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | 9 => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | 10 => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | 11 => ⟨0, 0, -2, 1, 1, 1, 1⟩
  | 12 => ⟨-2, 2, 0, -1, 3, 1, 1⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- The full exponent of the base vertex of `Pⱼ`. -/
def faceE0 : ℕ → ℕ → V7
  | 0, 2 => ⟨4, 0, 0, 3, 0, 0, 0⟩
  | 0, 3 => ⟨6, 0, 0, 4, 0, 0, 0⟩
  | 0, 4 => ⟨8, 0, 0, 5, 0, 0, 0⟩
  | 1, 2 => ⟨1, 3, 3, 0, 3, 0, 0⟩
  | 1, 3 => ⟨2, 4, 4, 0, 4, 0, 0⟩
  | 1, 4 => ⟨3, 5, 5, 0, 5, 0, 0⟩
  | 2, 2 => ⟨0, 4, 2, 0, 5, 1, 1⟩
  | 2, 3 => ⟨0, 6, 2, 0, 8, 2, 2⟩
  | 2, 4 => ⟨0, 8, 2, 0, 11, 3, 3⟩
  | 3, 2 => ⟨0, 6, 0, 0, 7, 1, 3⟩
  | 3, 3 => ⟨0, 8, 0, 0, 10, 2, 4⟩
  | 3, 4 => ⟨0, 10, 0, 0, 13, 3, 5⟩
  | 4, 2 => ⟨0, 4, 0, 1, 6, 2, 2⟩
  | 4, 3 => ⟨0, 6, 0, 1, 9, 3, 3⟩
  | 4, 4 => ⟨0, 8, 0, 1, 12, 4, 4⟩
  | 5, 2 => ⟨4, 0, 0, 3, 0, 0, 0⟩
  | 5, 3 => ⟨6, 0, 0, 4, 0, 0, 0⟩
  | 5, 4 => ⟨8, 0, 0, 5, 0, 0, 0⟩
  | 6, 2 => ⟨4, 0, 0, 3, 0, 0, 0⟩
  | 6, 3 => ⟨6, 0, 0, 4, 0, 0, 0⟩
  | 6, 4 => ⟨8, 0, 0, 5, 0, 0, 0⟩
  | 7, 2 => ⟨1, 3, 3, 0, 3, 0, 0⟩
  | 7, 3 => ⟨2, 4, 4, 0, 4, 0, 0⟩
  | 7, 4 => ⟨3, 5, 5, 0, 5, 0, 0⟩
  | 8, 2 => ⟨0, 4, 2, 0, 5, 1, 1⟩
  | 8, 3 => ⟨0, 6, 2, 0, 8, 2, 2⟩
  | 8, 4 => ⟨0, 8, 2, 0, 11, 3, 3⟩
  | 9, 2 => ⟨0, 4, 2, 0, 5, 1, 1⟩
  | 9, 3 => ⟨0, 6, 2, 0, 8, 2, 2⟩
  | 9, 4 => ⟨0, 8, 2, 0, 11, 3, 3⟩
  | 10, 2 => ⟨0, 6, 0, 0, 7, 1, 3⟩
  | 10, 3 => ⟨0, 8, 0, 0, 10, 2, 4⟩
  | 10, 4 => ⟨0, 10, 0, 0, 13, 3, 5⟩
  | 11, 2 => ⟨0, 4, 2, 0, 5, 1, 1⟩
  | 11, 3 => ⟨0, 6, 2, 0, 8, 2, 2⟩
  | 11, 4 => ⟨0, 8, 2, 0, 11, 3, 3⟩
  | 12, 2 => ⟨4, 0, 0, 3, 0, 0, 0⟩
  | 12, 3 => ⟨6, 0, 0, 4, 0, 0, 0⟩
  | 12, 4 => ⟨8, 0, 0, 5, 0, 0, 0⟩
  | _, _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- Witnesses `(k, m)`: the vertex `k` of the face is the base plus `m rᵢ` in the record
coordinates. -/
def faceWit : ℕ → ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | 0, 2 => ((0, 0), (0, 0))
  | 0, 3 => ((0, 0), (0, 0))
  | 0, 4 => ((0, 0), (0, 0))
  | 1, 2 => ((1, 0), (1, 0))
  | 1, 3 => ((1, 0), (1, 0))
  | 1, 4 => ((1, 0), (1, 0))
  | 2, 2 => ((2, 0), (2, 0))
  | 2, 3 => ((2, 0), (2, 0))
  | 2, 4 => ((2, 0), (2, 0))
  | 3, 2 => ((3, 0), (3, 0))
  | 3, 3 => ((3, 0), (3, 0))
  | 3, 4 => ((3, 0), (3, 0))
  | 4, 2 => ((4, 0), (4, 0))
  | 4, 3 => ((4, 0), (4, 0))
  | 4, 4 => ((4, 0), (4, 0))
  | 5, 2 => ((1, 3), (0, 0))
  | 5, 3 => ((1, 4), (0, 0))
  | 5, 4 => ((1, 5), (0, 0))
  | 6, 2 => ((4, 2), (0, 0))
  | 6, 3 => ((4, 3), (0, 0))
  | 6, 4 => ((4, 4), (0, 0))
  | 7, 2 => ((2, 1), (1, 0))
  | 7, 3 => ((2, 2), (1, 0))
  | 7, 4 => ((2, 3), (1, 0))
  | 8, 2 => ((3, 2), (2, 0))
  | 8, 3 => ((3, 2), (2, 0))
  | 8, 4 => ((3, 2), (2, 0))
  | 9, 2 => ((4, 1), (2, 0))
  | 9, 3 => ((4, 1), (2, 0))
  | 9, 4 => ((4, 1), (2, 0))
  | 10, 2 => ((4, 1), (3, 0))
  | 10, 3 => ((4, 1), (3, 0))
  | 10, 4 => ((4, 1), (3, 0))
  | 11, 2 => ((3, 2), (4, 1))
  | 11, 3 => ((3, 2), (4, 1))
  | 11, 4 => ((3, 2), (4, 1))
  | 12, 2 => ((1, 3), (4, 2))
  | 12, 3 => ((1, 4), (4, 3))
  | 12, 4 => ((1, 5), (4, 4))
  | _, _ => ((0, 0), (0, 0))

/-- The coordinates `(c₁, c₂)` of the records of the face, in the order of `bdFull j`. -/
def faceCo : ℕ → ℕ → List (ℕ × ℕ)
  | 0, 2 => [(0, 0)]
  | 0, 3 => [(0, 0)]
  | 0, 4 => [(0, 0)]
  | 1, 2 => [(0, 0)]
  | 1, 3 => [(0, 0)]
  | 1, 4 => [(0, 0)]
  | 2, 2 => [(0, 0)]
  | 2, 3 => [(0, 0)]
  | 2, 4 => [(0, 0)]
  | 3, 2 => [(0, 0)]
  | 3, 3 => [(0, 0)]
  | 3, 4 => [(0, 0)]
  | 4, 2 => [(0, 0)]
  | 4, 3 => [(0, 0)]
  | 4, 4 => [(0, 0)]
  | 5, 2 => [(3, 0), (2, 0), (1, 0), (0, 0)]
  | 5, 3 => [(4, 0), (3, 0), (2, 0), (1, 0), (0, 0)]
  | 5, 4 => [(5, 0), (4, 0), (3, 0), (2, 0), (1, 0), (0, 0)]
  | 6, 2 => [(2, 0), (1, 0), (0, 0)]
  | 6, 3 => [(3, 0), (2, 0), (1, 0), (0, 0)]
  | 6, 4 => [(4, 0), (3, 0), (2, 0), (1, 0), (0, 0)]
  | 7, 2 => [(1, 0), (0, 0)]
  | 7, 3 => [(2, 0), (1, 0), (0, 0)]
  | 7, 4 => [(3, 0), (2, 0), (1, 0), (0, 0)]
  | 8, 2 => [(0, 0), (1, 0), (2, 0)]
  | 8, 3 => [(0, 0), (1, 0), (2, 0)]
  | 8, 4 => [(0, 0), (1, 0), (2, 0)]
  | 9, 2 => [(1, 0), (0, 0)]
  | 9, 3 => [(1, 0), (0, 0)]
  | 9, 4 => [(1, 0), (0, 0)]
  | 10, 2 => [(1, 0), (0, 0)]
  | 10, 3 => [(1, 0), (0, 0)]
  | 10, 4 => [(1, 0), (0, 0)]
  | 11, 2 => [(0, 1), (0, 0), (1, 0), (2, 0)]
  | 11, 3 => [(0, 1), (0, 0), (1, 0), (2, 0)]
  | 11, 4 => [(0, 1), (0, 0), (1, 0), (2, 0)]
  | 12, 2 => [(0, 2), (2, 1), (1, 1), (3, 0), (0, 1), (2, 0), (1, 0), (0, 0)]
  | 12, 3 => [(0, 3), (2, 2), (1, 2), (3, 1), (0, 2), (2, 1), (4, 0), (1, 1), (3, 0), (0, 1), (2, 0), (1, 0), (0, 0)]
  | 12, 4 => [(0, 4), (2, 3), (1, 3), (3, 2), (0, 3), (2, 2), (4, 1), (1, 2), (3, 1), (5, 0), (0, 2), (2, 1), (4, 0), (1, 1), (3, 0), (0, 1), (2, 0), (1, 0), (0, 0)]
  | _, _ => []

/-- The certificate cofactors `(j, Aⱼ)`. -/
def certA : ℕ → List (ℕ × QPoly)
  | 0 => [(2, [([0, 0], 6)])]
  | 1 => [(2, [([0, 0], 6)])]
  | 2 => [(2, [([0, 0], 5)])]
  | 3 => [(2, [([0, 0], 1)])]
  | 4 => [(2, [([0, 0], 4)])]
  | 5 => [(2, [([1, 0], 3)]), (3, [([0, 0], 3)])]
  | 6 => [(2, [([2, 0], 5), ([1, 0], 6), ([0, 0], 4)]), (3, [([1, 0], 4), ([0, 0], 1)])]
  | 7 => [(2, [([0, 0], 2)]), (3, [([0, 0], 4)]), (4, [([0, 0], 5)])]
  | 8 => [(2, [([0, 0], 4)]), (3, [([0, 0], 4)])]
  | 9 => [(2, [([0, 0], 4)]), (3, [([0, 0], 6)])]
  | 10 => [(2, [([0, 0], 6)]), (3, [([0, 0], 2)])]
  | 11 => [(3, [([0, 0], 4)]), (4, [([0, 0], 4)])]
  | 12 => [(2, [([4, 1], 4), ([3, 2], 6), ([3, 1], 1), ([3, 0], 2), ([2, 3], 4), ([2, 2], 1), ([2, 1], 5), ([2, 0], 6), ([1, 4], 1), ([1, 3], 1), ([1, 2], 6), ([1, 1], 4), ([1, 0], 1), ([0, 5], 3), ([0, 4], 1), ([0, 3], 5), ([0, 2], 3), ([0, 1], 3), ([0, 0], 1)]), (3, [([2, 2], 4), ([2, 1], 5), ([2, 0], 2), ([1, 2], 3), ([1, 1], 5), ([1, 0], 4), ([0, 4], 2), ([0, 2], 2), ([0, 1], 4), ([0, 0], 5)]), (4, [([2, 1], 4), ([1, 2], 3), ([1, 1], 4), ([0, 3], 6), ([0, 2], 2), ([0, 1], 1), ([0, 0], 2)])]
  | _ => []

/-- The exponent `α` of the certificate. -/
def certAl : ℕ → Mon
  | 0 => [0, 0]
  | 1 => [0, 0]
  | 2 => [0, 0]
  | 3 => [0, 0]
  | 4 => [0, 0]
  | 5 => [0, 0]
  | 6 => [0, 0]
  | 7 => [3, 0]
  | 8 => [2, 0]
  | 9 => [0, 0]
  | 10 => [0, 0]
  | 11 => [0, 1]
  | 12 => [0, 0]
  | _ => [0, 0]

/-- The remainder `E` of the certificate. -/
def certE : ℕ → QPoly
  | 0 => [([0, 0], 1 / 8)]
  | 1 => []
  | 2 => [([0, 0], (-1 / 2))]
  | 3 => [([0, 0], (-1 / 6))]
  | 4 => []
  | 5 => [([4, 0], 1 / 8), ([3, 0], 1 / 2), ([2, 0], 15 / 16), ([1, 0], 15 / 16), ([0, 0], 103 / 384)]
  | 6 => [([4, 0], 1 / 12), ([3, 0], 11 / 24), ([2, 0], (-17 / 16)), ([1, 0], 55 / 288), ([0, 0], 199 / 1152)]
  | 7 => [([3, 0], (-1 / 2)), ([2, 0], 1), ([1, 0], (-7 / 8)), ([0, 0], 5 / 24)]
  | 8 => [([2, 0], (-1 / 6))]
  | 9 => []
  | 10 => [([1, 0], 1 / 6), ([0, 0], (-1 / 4))]
  | 11 => [([0, 1], (-1 / 6))]
  | 12 => [([7, 1], 1 / 6), ([6, 2], (-3 / 8)), ([6, 1], 25 / 24), ([6, 0], 1 / 12), ([5, 3], (-5 / 24)), ([5, 2], (-55 / 24)), ([5, 1], 7 / 2), ([5, 0], 7 / 12), ([4, 4], (-1 / 3)), ([4, 3], 11 / 12), ([4, 2], (-117 / 16)), ([4, 1], 343 / 48), ([4, 0], 11 / 6), ([3, 5], 1 / 2), ([3, 4], (-3 / 2)), ([3, 3], 181 / 48), ([3, 2], (-197 / 16)), ([3, 1], 281 / 32), ([3, 0], 11 / 3), ([2, 6], (-1 / 2)), ([2, 5], 17 / 6), ([2, 4], (-31 / 6)), ([2, 3], 65 / 12), ([2, 2], (-10787 / 1152)), ([2, 1], 5315 / 1152), ([2, 0], 2899 / 576), ([1, 6], (-13 / 8)), ([1, 5], 23 / 4), ([1, 4], (-95 / 12)), ([1, 3], 1367 / 384), ([1, 2], (-31 / 48)), ([1, 1], (-1073 / 576)), ([1, 0], 2585 / 576), ([0, 7], 1 / 6), ([0, 6], (-13 / 8)), ([0, 5], 75 / 16), ([0, 4], (-1597 / 288)), ([0, 3], 57 / 32), ([0, 2], 2189 / 1152), ([0, 1], (-2975 / 1152)), ([0, 0], 2129 / 1152)]
  | _ => []

/-- A boundary record lies on the face if every vertex of its certificate does. -/
def onFace (f : ℕ) (r : BdEnt) : Bool := r.2.2.2.2.all fun p => (faceV f).contains p.1

/-- The records of the face. -/
def faceRecs (f j : ℕ) : List BdEnt := (bdFull j).filter (onFace f)

/-- The face polynomial `Nⱼ` in the variables `x₀ = y₁`, `x₁ = y₂`. -/
def facePoly (f j : ℕ) : QPoly :=
  ((faceRecs f j).zip (faceCo f j)).map fun x => ([x.2.1, x.2.2], x.1.1)

/-- The first four coordinates of a vector. -/
def V7.rec4 (a : V7) : ℤ × ℤ × ℤ × ℤ := (a.f, a.d, a.z, a.p)

def recZ (e : Rec) : ℤ × ℤ × ℤ × ℤ := (e.1, e.2.1, e.2.2.1, e.2.2.2)

def wit4 (E0 r : V7) (m : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  (E0.f + m * r.f, E0.d + m * r.d, E0.z + m * r.z, E0.p + m * r.p)

/-- The checks of the face data for `Pⱼ`. -/
def faceOKj (f j : ℕ) : Bool :=
  let E0 := faceE0 f j
  let w := faceWit f j
  (faceRecs f j).length == (faceCo f j).length &&
    ((faceRecs f j).zip (faceCo f j)).all (fun x =>
      E7 x.1 == E0.add (((faceR1 f).smul x.2.1).add ((faceR2 f).smul x.2.2))) &&
    E0.rec4 == recZ ((vtxS j).getD (faceB f) (0, 0, 0, 0)) && (faceV f).contains (faceB f) &&
    (faceV f).contains w.1.1 && (faceV f).contains w.2.1 &&
    wit4 E0 (faceR1 f) w.1.2 == recZ ((vtxS j).getD w.1.1 (0, 0, 0, 0)) &&
    wit4 E0 (faceR2 f) w.2.2 == recZ ((vtxS j).getD w.2.1 (0, 0, 0, 0)) &&
    (decide (0 < w.1.2) || faceR1 f == ⟨0, 0, 0, 0, 0, 0, 0⟩) &&
    (decide (0 < w.2.2) || faceR2 f == ⟨0, 0, 0, 0, 0, 0, 0⟩) &&
    (faceV f).all fun i => decide (i < 5)

/-- The check of the certificate. -/
def certOK (f : ℕ) : Bool :=
  (certA f).all (fun x => intOK x.2 && [2, 3, 4].contains x.1) && intOK (certE f) &&
    (certAl f).length == 2 &&
    (normalize (sub (TData.bsum 30 ((certA f).map fun x => mul x.2 (facePoly f x.1)))
      (add [(certAl f, 1)] (smul 7 (certE f))))).isEmpty

/-- All checks for the face `f`. -/
def faceOK (f : ℕ) : Bool := faceOKj f 2 && faceOKj f 3 && faceOKj f 4 && certOK f

/-- The coefficients of the boundary records are `7`-integral. -/
def bdIntOK (j : ℕ) : Bool := (bdFull j).all fun r => !(7 ∣ r.1.den : Bool)

theorem faceOK_all : (List.range 13).all faceOK = true := by native_decide

theorem bdIntOK_all : [2, 3, 4].all bdIntOK = true := by native_decide

theorem faceOK_of (f : ℕ) (hf : f < 13) : faceOK f = true :=
  List.all_eq_true.mp faceOK_all f (List.mem_range.mpr hf)

/-! ## Values -/

section Val

variable (F D Z pz h V : C7)

/-- The monomial `F^{e_f} D^{e_d} Z^{e_z} π^{e_p} h^{e_h} (1 + h)^{e_g} V^{e_v}`. -/
def M7 (e : V7) : C7 :=
  F ^ e.f * D ^ e.d * Z ^ e.z * pz ^ e.p * h ^ e.h * (1 + h) ^ e.g * V ^ e.v

/-- The value of a boundary term `c Fⁿ h^α (1 + h)^β V^γ Dˡ Zⁱ πᵗ`. -/
def bdVal (r : BdEnt) : C7 :=
  (r.1 : C7) * F ^ r.2.1.1 * h ^ r.2.2.1.1 * (1 + h) ^ r.2.2.1.2.1 * V ^ r.2.2.1.2.2 *
    D ^ r.2.1.2.1 * Z ^ r.2.1.2.2.1 * pz ^ r.2.1.2.2.2

theorem bdVal_eq (r : BdEnt) : bdVal F D Z pz h V r = (r.1 : C7) * M7 F D Z pz h V (E7 r) := by
  simp only [bdVal, M7, E7, zpow_natCast]
  ring

end Val

theorem zpow_comb (x : C7) (e0 r1 r2 : ℤ) (c1 c2 : ℕ) (hx : x ≠ 0 ∨ (e0 = 0 ∧ r1 = 0 ∧ r2 = 0)) :
    x ^ (e0 + ((c1 : ℤ) * r1 + (c2 : ℤ) * r2)) = x ^ e0 * (x ^ r1) ^ c1 * (x ^ r2) ^ c2 := by
  rcases hx with hx | ⟨h0, h1, h2⟩
  · rw [← zpow_natCast (x ^ r1) c1, ← zpow_natCast (x ^ r2) c2, ← zpow_mul, ← zpow_mul,
      show e0 + ((c1 : ℤ) * r1 + (c2 : ℤ) * r2) = e0 + (r1 * c1 + r2 * c2) by ring,
      zpow_add₀ hx, zpow_add₀ hx, mul_assoc]
  · rw [h0, h1, h2]
    simp

theorem M7_comb {F D Z pz h V : C7} (E0 r1 r2 : V7) (c1 c2 : ℕ)
    (hF : F ≠ 0 ∨ (E0.f = 0 ∧ r1.f = 0 ∧ r2.f = 0)) (hD : D ≠ 0)
    (hZ : Z ≠ 0 ∨ (E0.z = 0 ∧ r1.z = 0 ∧ r2.z = 0)) (hp : pz ≠ 0) (hh : h ≠ 0)
    (hg : 1 + h ≠ 0) (hV : V ≠ 0) :
    M7 F D Z pz h V (E0.add ((r1.smul c1).add (r2.smul c2))) =
      M7 F D Z pz h V E0 * M7 F D Z pz h V r1 ^ c1 * M7 F D Z pz h V r2 ^ c2 := by
  simp only [M7, V7.add, V7.smul]
  rw [zpow_comb F _ _ _ c1 c2 hF, zpow_comb D _ _ _ c1 c2 (Or.inl hD),
    zpow_comb Z _ _ _ c1 c2 hZ, zpow_comb pz _ _ _ c1 c2 (Or.inl hp),
    zpow_comb h _ _ _ c1 c2 (Or.inl hh), zpow_comb (1 + h) _ _ _ c1 c2 (Or.inl hg),
    zpow_comb V _ _ _ c1 c2 (Or.inl hV)]
  ring

theorem norm_M7 {F D Z pz h V : C7} (e : V7) (hh : ‖h‖ = 1) (hg : ‖1 + h‖ = 1) (hV : ‖V‖ = 1) :
    ‖M7 F D Z pz h V e‖ = ‖F‖ ^ e.f * ‖D‖ ^ e.d * ‖Z‖ ^ e.z * ‖pz‖ ^ e.p := by
  simp only [M7, norm_mul, norm_zpow, hh, hg, hV, one_zpow, mul_one]

/-! ## Sizes in terms of weights -/

theorem exp_zpow (K : ℝ) (k : ℤ) : Real.exp (-K) ^ k = Real.exp (-(k * K)) := by
  rw [← Real.rpow_intCast, ← Real.exp_mul]
  congr 1
  ring

theorem exp_pow (K : ℝ) (k : ℕ) : Real.exp (-K) ^ k = Real.exp (-(k * K)) := by
  rw [← Real.rpow_natCast, ← Real.exp_mul]
  congr 1
  ring

/-- The context of the face argument: the sizes `e^{-K}, e^{-M}, e^{-S}, e^{-P}`. -/
structure WtCtx (F D Z pz h V : C7) (K M S P : ℝ) : Prop where
  hK : 0 < K
  hM : 0 < M
  hS : 0 < S
  hP : 0 < P
  nF : ‖F‖ ≤ Real.exp (-K)
  nD : ‖D‖ = Real.exp (-M)
  nZ : ‖Z‖ ≤ Real.exp (-S)
  np : ‖pz‖ = Real.exp (-P)
  nh : ‖h‖ = 1
  ng : ‖1 + h‖ = 1
  nV : ‖V‖ = 1

variable {F D Z pz h V : C7} {K M S P : ℝ}

theorem WtCtx.D0 (C : WtCtx F D Z pz h V K M S P) : D ≠ 0 := by
  intro h0
  have := C.nD
  rw [h0, norm_zero] at this
  exact (Real.exp_pos _).ne this

theorem WtCtx.p0 (C : WtCtx F D Z pz h V K M S P) : pz ≠ 0 := by
  intro h0
  have := C.np
  rw [h0, norm_zero] at this
  exact (Real.exp_pos _).ne this

theorem WtCtx.h0 (C : WtCtx F D Z pz h V K M S P) : h ≠ 0 := by
  intro h0
  have := C.nh
  rw [h0, norm_zero] at this
  exact zero_ne_one this

theorem WtCtx.g0 (C : WtCtx F D Z pz h V K M S P) : 1 + h ≠ 0 := by
  intro h0
  have := C.ng
  rw [h0, norm_zero] at this
  exact zero_ne_one this

theorem WtCtx.V0 (C : WtCtx F D Z pz h V K M S P) : V ≠ 0 := by
  intro h0
  have := C.nV
  rw [h0, norm_zero] at this
  exact zero_ne_one this

/-- **A boundary term is at most `e^{-weight}`.** -/
theorem norm_bdVal_le (C : WtCtx F D Z pz h V K M S P) (r : BdEnt) (hr : ¬ 7 ∣ r.1.den) :
    ‖bdVal F D Z pz h V r‖ ≤ Real.exp (-Wt K M S P r.2.1) := by
  have hc : ‖(r.1 : C7)‖ ≤ 1 := by
    rw [← Calc.algebraMap_F]
    exact UTop.norm_coeff_le hr
  have e : Real.exp (-Wt K M S P r.2.1) = Real.exp (-K) ^ r.2.1.1 * Real.exp (-M) ^ r.2.1.2.1 *
      Real.exp (-S) ^ r.2.1.2.2.1 * Real.exp (-P) ^ r.2.1.2.2.2 := by
    rw [exp_pow, exp_pow, exp_pow, exp_pow, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [Wt]
    ring
  rw [e]
  simp only [bdVal, norm_mul, norm_pow, C.nh, C.ng, C.nV, one_pow, mul_one, C.nD, C.np]
  have b1 := pow_le_pow_left₀ (norm_nonneg F) C.nF r.2.1.1
  have b3 := pow_le_pow_left₀ (norm_nonneg Z) C.nZ r.2.1.2.2.1
  have p1 : 0 ≤ Real.exp (-K) ^ r.2.1.1 := pow_nonneg (Real.exp_pos _).le _
  have p2 : 0 ≤ Real.exp (-M) ^ r.2.1.2.1 := pow_nonneg (Real.exp_pos _).le _
  have p3 : 0 ≤ Real.exp (-S) ^ r.2.1.2.2.1 := pow_nonneg (Real.exp_pos _).le _
  have p4 : 0 ≤ Real.exp (-P) ^ r.2.1.2.2.2 := pow_nonneg (Real.exp_pos _).le _
  have q1 : 0 ≤ ‖F‖ ^ r.2.1.1 := pow_nonneg (norm_nonneg _) _
  have q3 : 0 ≤ ‖Z‖ ^ r.2.1.2.2.1 := pow_nonneg (norm_nonneg _) _
  have nF := C.nF
  have nZ := C.nZ
  calc ‖(r.1 : C7)‖ * ‖F‖ ^ r.2.1.1 * Real.exp (-M) ^ r.2.1.2.1 * ‖Z‖ ^ r.2.1.2.2.1 *
        Real.exp (-P) ^ r.2.1.2.2.2
      ≤ 1 * Real.exp (-K) ^ r.2.1.1 * Real.exp (-M) ^ r.2.1.2.1 * Real.exp (-S) ^ r.2.1.2.2.1 *
          Real.exp (-P) ^ r.2.1.2.2.2 := by
        gcongr
    _ = _ := by ring

/-- The size of a monomial of the face. -/
theorem norm_M7_wt (C : WtCtx F D Z pz h V K M S P) (e : V7)
    (hF : ‖F‖ = Real.exp (-K) ∨ e.f = 0) (hZ : ‖Z‖ = Real.exp (-S) ∨ e.z = 0) :
    ‖M7 F D Z pz h V e‖ = Real.exp (-(e.f * K + e.d * M + e.z * S + e.p * P)) := by
  rw [norm_M7 e C.nh C.ng C.nV, C.nD, C.np]
  have eF : ‖F‖ ^ e.f = Real.exp (-K) ^ e.f := by
    rcases hF with h1 | h1
    · rw [h1]
    · rw [h1, zpow_zero, zpow_zero]
  have eZ : ‖Z‖ ^ e.z = Real.exp (-S) ^ e.z := by
    rcases hZ with h1 | h1
    · rw [h1]
    · rw [h1, zpow_zero, zpow_zero]
  rw [eF, eZ, exp_zpow, exp_zpow, exp_zpow, exp_zpow, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

/-! ## Sums over lists -/

theorem sum_filter_split {α : Type*} (g : α → C7) (p : α → Bool) :
    ∀ L : List α, (L.map g).sum = ((L.filter p).map g).sum + ((L.filter fun x => !p x).map g).sum
  | [] => by simp
  | x :: L => by
    have ih := sum_filter_split g p L
    by_cases hx : p x = true
    · have e1 : (x :: L).filter p = x :: L.filter p := List.filter_cons_of_pos hx
      have e2 : (x :: L).filter (fun x => !p x) = L.filter (fun x => !p x) :=
        List.filter_cons_of_neg (by simp [hx])
      rw [e1, e2, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
      ring
    · have e1 : (x :: L).filter p = L.filter p := List.filter_cons_of_neg hx
      have e2 : (x :: L).filter (fun x => !p x) = x :: L.filter (fun x => !p x) :=
        List.filter_cons_of_pos (by simpa using hx)
      rw [e1, e2, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
      ring

theorem norm_sum_lt {α : Type*} (g : α → C7) {c : ℝ} (hc : 0 < c) :
    ∀ L : List α, (∀ x ∈ L, ‖g x‖ < c) → ‖(L.map g).sum‖ < c
  | [], _ => by simpa using hc
  | x :: L, h => by
    rw [List.map_cons, List.sum_cons]
    exact FlatExtra.nlt_add (h x (List.mem_cons.mpr (Or.inl rfl)))
      (norm_sum_lt g hc L fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem sum_zip_fst {α β : Type*} (g : α → C7) :
    ∀ (L : List α) (M' : List β), L.length = M'.length →
      (L.map g).sum = ((L.zip M').map fun x => g x.1).sum
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | x :: L, _ :: M', h => by
    simp only [List.length_cons, add_left_inj] at h
    simp only [List.map_cons, List.sum_cons, List.zip_cons_cons]
    rw [sum_zip_fst g L M' h]

/-! ## The face polynomial -/

/-- The values of the ratios. -/
def yv (F D Z pz h V : C7) (f : ℕ) (i : ℕ) : C7 :=
  if i = 0 then M7 F D Z pz h V (faceR1 f) else if i = 1 then M7 F D Z pz h V (faceR2 f) else 0

theorem evalMon_two (v : ℕ → C7) (a b : ℕ) : evalMon v [a, b] = v 0 ^ a * v 1 ^ b := by
  simp [evalMon, evalMonAux]

theorem faceOKj_spec {f j : ℕ} (h : faceOKj f j = true) :
    (faceRecs f j).length = (faceCo f j).length ∧
    (∀ x ∈ (faceRecs f j).zip (faceCo f j),
      E7 x.1 = (faceE0 f j).add (((faceR1 f).smul x.2.1).add ((faceR2 f).smul x.2.2))) ∧
    (faceE0 f j).rec4 = recZ ((vtxS j).getD (faceB f) (0, 0, 0, 0)) ∧ faceB f ∈ faceV f ∧
    (faceWit f j).1.1 ∈ faceV f ∧ (faceWit f j).2.1 ∈ faceV f ∧
    wit4 (faceE0 f j) (faceR1 f) (faceWit f j).1.2 =
      recZ ((vtxS j).getD (faceWit f j).1.1 (0, 0, 0, 0)) ∧
    wit4 (faceE0 f j) (faceR2 f) (faceWit f j).2.2 =
      recZ ((vtxS j).getD (faceWit f j).2.1 (0, 0, 0, 0)) ∧
    (0 < (faceWit f j).1.2 ∨ faceR1 f = ⟨0, 0, 0, 0, 0, 0, 0⟩) ∧
    (0 < (faceWit f j).2.2 ∨ faceR2 f = ⟨0, 0, 0, 0, 0, 0, 0⟩) ∧ ∀ i ∈ faceV f, i < 5 := by
  simp only [faceOKj, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
    Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- **The face part is `M7 E₀ · Nⱼ(y)`.** -/
theorem lead_eq (C : WtCtx F D Z pz h V K M S P) {f j : ℕ} (hok : faceOKj f j = true)
    (hF : F ≠ 0 ∨ ((faceE0 f j).f = 0 ∧ (faceR1 f).f = 0 ∧ (faceR2 f).f = 0))
    (hZ : Z ≠ 0 ∨ ((faceE0 f j).z = 0 ∧ (faceR1 f).z = 0 ∧ (faceR2 f).z = 0)) :
    ((faceRecs f j).map (bdVal F D Z pz h V)).sum =
      M7 F D Z pz h V (faceE0 f j) * eval (yv F D Z pz h V f) (facePoly f j) := by
  obtain ⟨hlen, hco, -⟩ := faceOKj_spec hok
  rw [sum_zip_fst _ _ _ hlen, facePoly, eval_eq_sum, List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp_apply]
  rw [bdVal_eq, hco x hx, M7_comb _ _ _ _ _ hF C.D0 hZ C.p0 C.h0 C.g0 C.V0, evalMon_two,
    ← Calc.algebraMap_F]
  have y0 : yv F D Z pz h V f 0 = M7 F D Z pz h V (faceR1 f) := by simp [yv]
  have y1 : yv F D Z pz h V f 1 = M7 F D Z pz h V (faceR2 f) := by simp [yv]
  rw [y0, y1]
  ring

/-- The ratios are units. -/
theorem norm_ratio (C : WtCtx F D Z pz h V K M S P) {f j : ℕ} (hok : faceOKj f j = true)
    (hmin : ∀ i < 5, i ∈ faceV f →
      Wt K M S P ((vtxS j).getD i (0, 0, 0, 0)) = Wt K M S P ((vtxS j).getD (faceB f) (0, 0, 0, 0)))
    (r : V7) (k m : ℕ) (hk : k ∈ faceV f)
    (hw : wit4 (faceE0 f j) r m = recZ ((vtxS j).getD k (0, 0, 0, 0)))
    (hm : 0 < m ∨ r = ⟨0, 0, 0, 0, 0, 0, 0⟩)
    (hF : ‖F‖ = Real.exp (-K) ∨ r.f = 0) (hZ : ‖Z‖ = Real.exp (-S) ∨ r.z = 0) :
    ‖M7 F D Z pz h V r‖ = 1 := by
  obtain ⟨-, -, h3, h4, -, -, -, -, -, -, h11⟩ := faceOKj_spec hok
  rw [norm_M7_wt C r hF hZ, ← Real.exp_zero]
  congr 1
  rcases hm with hm | hm
  · have e1 := hmin k (h11 k hk) hk
    simp only [wit4, recZ, Prod.mk.injEq] at hw
    simp only [V7.rec4, recZ, Prod.mk.injEq] at h3
    obtain ⟨w1, w2, w3, w4⟩ := hw
    obtain ⟨b1, b2, b3, b4⟩ := h3
    simp only [Wt] at e1
    have c1 : (((vtxS j).getD k (0, 0, 0, 0)).1 : ℝ) = ((faceE0 f j).f : ℝ) + m * (r.f : ℝ) := by
      exact_mod_cast w1.symm
    have c2 : (((vtxS j).getD k (0, 0, 0, 0)).2.1 : ℝ) = ((faceE0 f j).d : ℝ) + m * (r.d : ℝ) := by
      exact_mod_cast w2.symm
    have c3 : (((vtxS j).getD k (0, 0, 0, 0)).2.2.1 : ℝ) =
        ((faceE0 f j).z : ℝ) + m * (r.z : ℝ) := by
      exact_mod_cast w3.symm
    have c4 : (((vtxS j).getD k (0, 0, 0, 0)).2.2.2 : ℝ) =
        ((faceE0 f j).p : ℝ) + m * (r.p : ℝ) := by
      exact_mod_cast w4.symm
    have d1 : (((vtxS j).getD (faceB f) (0, 0, 0, 0)).1 : ℝ) = ((faceE0 f j).f : ℝ) := by
      exact_mod_cast b1.symm
    have d2 : (((vtxS j).getD (faceB f) (0, 0, 0, 0)).2.1 : ℝ) = ((faceE0 f j).d : ℝ) := by
      exact_mod_cast b2.symm
    have d3 : (((vtxS j).getD (faceB f) (0, 0, 0, 0)).2.2.1 : ℝ) = ((faceE0 f j).z : ℝ) := by
      exact_mod_cast b3.symm
    have d4 : (((vtxS j).getD (faceB f) (0, 0, 0, 0)).2.2.2 : ℝ) = ((faceE0 f j).p : ℝ) := by
      exact_mod_cast b4.symm
    rw [c1, c2, c3, c4, d1, d2, d3, d4] at e1
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have e2 : (m : ℝ) * (r.f * K + r.d * M + r.z * S + r.p * P) = 0 := by linear_combination e1
    have e3 := (mul_eq_zero.mp e2).resolve_left hm'.ne'
    linarith
  · rw [hm]
    simp

/-! ## The certificate -/

theorem eq_nil_of_isEmpty {α : Type*} {l : List α} (h : l.isEmpty = true) : l = [] := by
  cases l with
  | nil => rfl
  | cons _ _ => simp at h

theorem two_of_length : ∀ l : List ℕ, l.length = 2 → ∃ a b, l = [a, b]
  | [], h => by simp at h
  | [_], h => by simp at h
  | [a, b], _ => ⟨a, b, rfl⟩
  | _ :: _ :: _ :: _, h => by simp at h

/-- **The certificate excludes the face**: if all face polynomials are small at units, the
identity `Σ Aⱼ Nⱼ = y^α + 7E` is impossible. -/
theorem cert_false {f : ℕ} (hok : certOK f = true) (y : ℕ → C7) (hy : ∀ i, ‖y i‖ ≤ 1)
    (hy0 : ‖y 0‖ = 1) (hy1 : ‖y 1‖ = 1)
    (hN : ∀ j ∈ (certA f).map Prod.fst, ‖eval y (facePoly f j)‖ < 1) : False := by
  simp only [certOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hA, hE⟩, hlen⟩, hid0⟩ := hok
  have hid := eq_nil_of_isEmpty hid0
  have he := congrArg (eval y) hid
  rw [eval_normalize, eval_sub, eval_add, eval_smul, TData.eval_bsum, List.map_map, eval_nil,
    sub_eq_zero] at he
  -- the left side is small
  have hL : ‖((certA f).map (eval y ∘ fun x => mul x.2 (facePoly f x.1))).sum‖ < 1 := by
    refine norm_sum_lt _ one_pos _ fun x hx => ?_
    simp only [Function.comp_apply, eval_mul, norm_mul]
    have hAx := (hA x hx).1
    have h1 : ‖eval y x.2‖ ≤ 1 := UFlat.norm_eval_le_one' hy x.2 fun t ht => intOK_mem hAx ht
    have h2 := hN x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)
    calc ‖eval y x.2‖ * ‖eval y (facePoly f x.1)‖ ≤ 1 * ‖eval y (facePoly f x.1)‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact h2
  -- the right side is a unit
  have hmon : ‖eval y [(certAl f, 1)]‖ = 1 := by
    obtain ⟨a, b, hab⟩ := two_of_length (certAl f) hlen
    rw [hab, eval_cons, eval_nil, add_zero, map_one, one_mul, evalMon_two, norm_mul, norm_pow,
      norm_pow, hy0, hy1, one_pow, one_pow, one_mul]
  have hE1 : ‖eval y (certE f)‖ ≤ 1 := UFlat.norm_eval_le_one' hy _ fun t ht => intOK_mem hE ht
  have h7 : ‖algebraMap ℚ C7 7 * eval y (certE f)‖ < 1 := by
    rw [norm_mul, map_ofNat, C7.norm_seven]
    calc 7⁻¹ * ‖eval y (certE f)‖ ≤ 7⁻¹ * 1 := by gcongr
      _ < 1 := by norm_num
  have hR : ‖eval y [(certAl f, 1)] + algebraMap ℚ C7 7 * eval y (certE f)‖ = 1 := by
    rw [← hmon]
    exact FlatExtra.nadd_of_lt (by rw [hmon]; exact h7)
  rw [he] at hL
  rw [hR] at hL
  exact lt_irrefl _ hL

/-! ## One face -/

theorem not_onFace {f : ℕ} {r : BdEnt} (h : onFace f r = false) :
    ∃ p ∈ r.2.2.2.2, p.1 ∉ faceV f := by
  by_contra hne
  push_neg at hne
  have h1 : onFace f r = true :=
    List.all_eq_true.mpr fun p hp => List.contains_iff_mem.mpr (hne p hp)
  rw [h] at h1
  exact Bool.false_ne_true h1

theorem cert_lt {j : ℕ} (hok : bdOK j = true) {r : BdEnt} (hr : r ∈ bdFull j) {p : ℕ × ℕ}
    (hp : p ∈ r.2.2.2.2) : p.1 < 5 := by
  simp only [bdOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  have h := hok.2 r hr
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact (h.2 p hp).1

/-- **The face part of one `Pⱼ` is small**: `‖Nⱼ(y)‖ < 1`. -/
theorem face_small (C : WtCtx F D Z pz h V K M S P) {f j : ℕ} (hokj : faceOKj f j = true)
    (hbd : bdOK j = true) (hint : bdIntOK j = true)
    (hF : ‖F‖ = Real.exp (-K) ∨ ((faceE0 f j).f = 0 ∧ (faceR1 f).f = 0 ∧ (faceR2 f).f = 0))
    (hZ : ‖Z‖ = Real.exp (-S) ∨ ((faceE0 f j).z = 0 ∧ (faceR1 f).z = 0 ∧ (faceR2 f).z = 0))
    (hmin : ∀ i < 5, (i ∈ faceV f → Wt K M S P ((vtxS j).getD i (0, 0, 0, 0)) =
        Wt K M S P ((vtxS j).getD (faceB f) (0, 0, 0, 0))) ∧
      (i ∉ faceV f → Wt K M S P ((vtxS j).getD (faceB f) (0, 0, 0, 0)) <
        Wt K M S P ((vtxS j).getD i (0, 0, 0, 0))))
    (hsum : ‖((bdFull j).map (bdVal F D Z pz h V)).sum‖ <
      Real.exp (-Wt K M S P ((vtxS j).getD (faceB f) (0, 0, 0, 0)))) :
    ‖eval (yv F D Z pz h V f) (facePoly f j)‖ < 1 := by
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 = Wt K M S P ((vtxS j).getD (faceB f) (0, 0, 0, 0)) := ⟨_, rfl⟩
  rw [← hw0] at hsum hmin
  have h0 : ∀ i < 5, w0 ≤ Wt K M S P ((vtxS j).getD i (0, 0, 0, 0)) := by
    intro i hi
    by_cases hm : i ∈ faceV f
    · exact ((hmin i hi).1 hm).symm.le
    · exact ((hmin i hi).2 hm).le
  have hpos : 0 < Real.exp (-w0) := Real.exp_pos _
  -- the records off the face
  have hrest : ‖(((bdFull j).filter fun r => !onFace f r).map (bdVal F D Z pz h V)).sum‖ <
      Real.exp (-w0) := by
    refine norm_sum_lt _ hpos _ fun r hr => ?_
    obtain ⟨hr1, hr2⟩ := List.mem_filter.mp hr
    have hof : onFace f r = false := by simpa using hr2
    obtain ⟨p, hp, hpn⟩ := not_onFace hof
    have hlt := (hmin p.1 (cert_lt hbd hr1 hp)).2 hpn
    have hw := bd_lt hbd h0 r hr1 ⟨p, hp, hlt⟩
    have hden : ¬ 7 ∣ r.1.den := by
      simp only [bdIntOK, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hint
      exact hint r hr1
    calc ‖bdVal F D Z pz h V r‖ ≤ Real.exp (-Wt K M S P r.2.1) := norm_bdVal_le C r hden
      _ < Real.exp (-w0) := Real.exp_lt_exp.mpr (by linarith)
  -- the face part
  have hsplit := sum_filter_split (bdVal F D Z pz h V) (onFace f) (bdFull j)
  have hlead : ‖((faceRecs f j).map (bdVal F D Z pz h V)).sum‖ < Real.exp (-w0) := by
    have e : ((faceRecs f j).map (bdVal F D Z pz h V)).sum =
        ((bdFull j).map (bdVal F D Z pz h V)).sum +
          -(((bdFull j).filter fun r => !onFace f r).map (bdVal F D Z pz h V)).sum := by
      rw [hsplit, faceRecs]
      ring
    rw [e]
    exact FlatExtra.nlt_add hsum (by rw [norm_neg]; exact hrest)
  have hFn : F ≠ 0 ∨ ((faceE0 f j).f = 0 ∧ (faceR1 f).f = 0 ∧ (faceR2 f).f = 0) := by
    rcases hF with h1 | h1
    · left
      intro h2
      rw [h2, norm_zero] at h1
      exact (Real.exp_pos _).ne h1
    · exact Or.inr h1
  have hZn : Z ≠ 0 ∨ ((faceE0 f j).z = 0 ∧ (faceR1 f).z = 0 ∧ (faceR2 f).z = 0) := by
    rcases hZ with h1 | h1
    · left
      intro h2
      rw [h2, norm_zero] at h1
      exact (Real.exp_pos _).ne h1
    · exact Or.inr h1
  rw [lead_eq C hokj hFn hZn, norm_mul] at hlead
  obtain ⟨-, -, h3, -⟩ := faceOKj_spec hokj
  have hM0 : ‖M7 F D Z pz h V (faceE0 f j)‖ = Real.exp (-w0) := by
    rw [norm_M7_wt C _ (hF.imp id fun h => h.1) (hZ.imp id fun h => h.1), hw0]
    congr 1
    simp only [V7.rec4, recZ, Prod.mk.injEq] at h3
    obtain ⟨b1, b2, b3, b4⟩ := h3
    simp only [Wt]
    rw [b1, b2, b3, b4]
    push_cast
    ring
  rw [hM0] at hlead
  by_contra hge
  have hge' : 1 ≤ ‖eval (yv F D Z pz h V f) (facePoly f j)‖ := not_lt.mp hge
  nlinarith

/-- **No face can be the leading face.** The hypotheses: the face is the set of lightest vertices
of `P₂, P₃, P₄` (`hmin`), the boundary parts of the `Pⱼ` are smaller than the lightest vertex
(`hsum`), and `F`, `Z` have their full sizes if the face involves them. -/
theorem face_false (C : WtCtx F D Z pz h V K M S P) {f : ℕ} (hok : faceOK f = true)
    (hbd : ∀ j ∈ [2, 3, 4], bdOK j = true ∧ bdIntOK j = true)
    (hF : ‖F‖ = Real.exp (-K) ∨
      ∀ j ∈ [2, 3, 4], (faceE0 f j).f = 0 ∧ (faceR1 f).f = 0 ∧ (faceR2 f).f = 0)
    (hZ : ‖Z‖ = Real.exp (-S) ∨
      ∀ j ∈ [2, 3, 4], (faceE0 f j).z = 0 ∧ (faceR1 f).z = 0 ∧ (faceR2 f).z = 0)
    (hmin : ∀ j ∈ [2, 3, 4], ∀ i < 5,
      (i ∈ faceV f → Wt K M S P ((vtxS j).getD i (0, 0, 0, 0)) =
        Wt K M S P ((vtxS j).getD (faceB f) (0, 0, 0, 0))) ∧
      (i ∉ faceV f → Wt K M S P ((vtxS j).getD (faceB f) (0, 0, 0, 0)) <
        Wt K M S P ((vtxS j).getD i (0, 0, 0, 0))))
    (hsum : ∀ j ∈ [2, 3, 4], ‖((bdFull j).map (bdVal F D Z pz h V)).sum‖ <
      Real.exp (-Wt K M S P ((vtxS j).getD (faceB f) (0, 0, 0, 0)))) : False := by
  simp only [faceOK, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨h2, h3⟩, h4⟩, hc⟩ := hok
  have hokj : ∀ j ∈ [2, 3, 4], faceOKj f j = true := by
    intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact h2
    · exact h3
    · exact h4
  have key : ∀ j ∈ [2, 3, 4], ‖eval (yv F D Z pz h V f) (facePoly f j)‖ < 1 := by
    intro j hj
    exact face_small C (hokj j hj) (hbd j hj).1 (hbd j hj).2
      (hF.imp id fun h => h j hj) (hZ.imp id fun h => h j hj) (hmin j hj) (hsum j hj)
  -- the ratios are units
  have h2s := faceOKj_spec h2
  obtain ⟨-, -, -, -, hk1, hk2, hw1, hw2, hm1, hm2, h11⟩ := h2s
  have hmin2 : ∀ i < 5, i ∈ faceV f → Wt K M S P ((vtxS 2).getD i (0, 0, 0, 0)) =
      Wt K M S P ((vtxS 2).getD (faceB f) (0, 0, 0, 0)) :=
    fun i hi hm => (hmin 2 (by simp) i hi).1 hm
  have hF2 := hF.imp id fun h => h 2 (by simp)
  have hZ2 := hZ.imp id fun h => h 2 (by simp)
  have hy0 : ‖yv F D Z pz h V f 0‖ = 1 := by
    have e : yv F D Z pz h V f 0 = M7 F D Z pz h V (faceR1 f) := by simp [yv]
    rw [e]
    exact norm_ratio C h2 hmin2 _ _ _ hk1 hw1 hm1 (hF2.imp id fun h => h.2.1)
      (hZ2.imp id fun h => h.2.1)
  have hy1 : ‖yv F D Z pz h V f 1‖ = 1 := by
    have e : yv F D Z pz h V f 1 = M7 F D Z pz h V (faceR2 f) := by simp [yv]
    rw [e]
    exact norm_ratio C h2 hmin2 _ _ _ hk2 hw2 hm2 (hF2.imp id fun h => h.2.2)
      (hZ2.imp id fun h => h.2.2)
  have hy : ∀ i, ‖yv F D Z pz h V f i‖ ≤ 1 := by
    intro i
    rcases Nat.lt_or_ge i 2 with hi | hi
    · interval_cases i
      · exact hy0.le
      · exact hy1.le
    · have e : yv F D Z pz h V f i = 0 := by
        simp [yv, show i ≠ 0 by omega, show i ≠ 1 by omega]
      rw [e, norm_zero]
      exact zero_le_one
  refine cert_false hc _ hy hy0 hy1 fun j hj => key j ?_
  simp only [certOK, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
  exact (hc.1.1.1 p hp).2

/-- `face_false` with the boundary bound stated for every lower bound of the vertex weights. -/
theorem face_close (C : WtCtx F D Z pz h V K M S P) {f : ℕ} (hok : faceOK f = true)
    (hbd : ∀ j ∈ [2, 3, 4], bdOK j = true ∧ bdIntOK j = true)
    (hF : ‖F‖ = Real.exp (-K) ∨
      ∀ j ∈ [2, 3, 4], (faceE0 f j).f = 0 ∧ (faceR1 f).f = 0 ∧ (faceR2 f).f = 0)
    (hZ : ‖Z‖ = Real.exp (-S) ∨
      ∀ j ∈ [2, 3, 4], (faceE0 f j).z = 0 ∧ (faceR1 f).z = 0 ∧ (faceR2 f).z = 0)
    (hmin : ∀ j ∈ [2, 3, 4], ∀ i < 5,
      (i ∈ faceV f → Wt K M S P ((vtxS j).getD i (0, 0, 0, 0)) =
        Wt K M S P ((vtxS j).getD (faceB f) (0, 0, 0, 0))) ∧
      (i ∉ faceV f → Wt K M S P ((vtxS j).getD (faceB f) (0, 0, 0, 0)) <
        Wt K M S P ((vtxS j).getD i (0, 0, 0, 0))))
    (hs : ∀ j ∈ [2, 3, 4], ∀ w0 : ℝ, (∀ i < 5, w0 ≤ Wt K M S P ((vtxS j).getD i (0, 0, 0, 0))) →
      ‖((bdFull j).map (bdVal F D Z pz h V)).sum‖ < Real.exp (-w0)) : False := by
  refine face_false C hok hbd hF hZ hmin fun j hj => hs j hj _ fun i hi => ?_
  by_cases hm : i ∈ faceV f
  · exact ((hmin j hj i hi).1 hm).symm.le
  · exact ((hmin j hj i hi).2 hm).le

end NahmDR.Soft24
