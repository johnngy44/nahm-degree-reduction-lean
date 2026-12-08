import NahmDR.DU14Defs

/-!
# Theorem 11.16: the first equation at the nine fibres with the curve `X + Y + 1 = 0`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.26: "In
every fibre the zero set of `F₀ = Ψ₁ - R D³` modulo `7` is the curve together with inadmissible
lines." At the inverse residue `(1, 0, 0)` and the fibres `(J̄, K̄, 3)` with `K̄ = J̄ + 4`, or
`(J̄, K̄) = (3, 1), (4, 0)`,

  `F₀ ≡ c · Y² (1 + X)² (X + Y + 1)` modulo `7`, with `c ≠ 0`

(`onCurveT`, checked for the nine fibres in `onT_all`).
-/

namespace NahmDR.TPoleCur

open FPoly BPoly Elim14 DU14

/-- The curve `X + Y + 1` over `𝔽₇`. -/
def gT : BP := badd (monXY 1 1 0) (badd (monXY 1 0 1) (monXY 1 0 0))

/-- `1 + X` over `𝔽₇`. -/
def oneX : BP := badd (monXY 1 0 0) (monXY 1 1 0)

/-- The inadmissible part `c Y² (1 + X)²`. -/
def uT (c : ZMod 7) : BP := bmul (monXY c 0 2) (bmul oneX oneX)

/-- `F₀ = c Y² (1 + X)² (X + Y + 1)` modulo `7` at `(1, 0, 0, B₀, C₀, 3)`. -/
def onCurveT (B0 C0 : ℕ) (c : ZMod 7) : Bool :=
  bzero (bsub (F1 (stage2 (B0 : ZMod 7) (C0 : ZMod 7)
    (stage1 ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) cR))
    (Dbp ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7)) ((3 : ℕ) : ZMod 7))
    (bmul (uT c) gT))

/-- The nine fibres `(J̄, K̄)` with the curve `X + Y + 1 = 0` (and `R̄ = 3`), with the constant
`c`: the line family `K̄ = J̄ + 4` and the two isolated fibres. -/
def fibs9 : List (ℕ × ℕ × ℕ) :=
  [(0, 4, 2), (1, 5, 6), (2, 6, 4), (3, 0, 3), (4, 1, 3), (5, 2, 4), (6, 3, 6), (3, 1, 3),
    (4, 0, 3)]

/-- **The first equation at the nine fibres.** -/
theorem onT_all :
    (fibs9.all fun e => onCurveT e.1 e.2.1 ((e.2.2 : ℕ) : ZMod 7)) = true := by
  native_decide

end NahmDR.TPoleCur
