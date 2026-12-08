import NahmDR.TPoleCurOn

/-!
# Theorem 11.16: the first equation at the six gamma fibres

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.26. At
the inverse residue `(1, 0, 0)` and the fibres `(J̄, K̄, R̄) = (0, 4, R̄)`,

  `F₀ ≡ 5 · Y² (1 + X)² (ᾱ XY + (ᾱ - 1) Y - X - 1)` modulo `7`,   `ᾱ = 2 - 24 R̄`,

and `ᾱ XY + (ᾱ - 1) Y - X - 1 = T Y - (X + 1)` with `T = ᾱ (X + 1) - 1` (`onCurveG`, checked for
the six fibres `R̄ ≠ 3` in `onG_all`).
-/

namespace NahmDR.TPoleCur

open FPoly BPoly Elim14 DU14

/-- The curve `ᾱ XY + (ᾱ - 1) Y - X - 1` over `𝔽₇`. -/
def gG (α : ZMod 7) : BP :=
  badd (monXY α 1 1) (badd (monXY (α - 1) 0 1) (badd (monXY (-1) 1 0) (monXY (-1) 0 0)))

/-- `F₀ = c Y² (1 + X)² (ᾱ XY + (ᾱ - 1) Y - X - 1)` modulo `7` at `(1, 0, 0, 0, 4, r₀)`. -/
def onCurveG (r0 αn : ℕ) (c : ZMod 7) : Bool :=
  bzero (bsub (F1 (stage2 ((0 : ℕ) : ZMod 7) ((4 : ℕ) : ZMod 7)
    (stage1 ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) cR))
    (Dbp ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7)) ((r0 : ℕ) : ZMod 7))
    (bmul (uT c) (gG ((αn : ℕ) : ZMod 7))))

/-- The six gamma fibres: the pairs `(R̄, ᾱ)` with `ᾱ = 2 - 24 R̄`. -/
def fibsG : List (ℕ × ℕ) := [(0, 2), (1, 6), (2, 3), (4, 4), (5, 1), (6, 5)]

/-- **The first equation at the six gamma fibres.** -/
theorem onG_all : (fibsG.all fun e => onCurveG e.1 e.2 ((5 : ℕ) : ZMod 7)) = true := by
  native_decide

end NahmDR.TPoleCur
