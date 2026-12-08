import NahmDR.DU14

/-!
# Section 16: the isolated points off the curve

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 16. At a
curve fibre the residue equations `F₁, F₂, F₃` of the determinant-unit census
(`DU14Defs.lean`) share the factor `G` (the curve). Off the curve (`G ≠ 0`) a residue point is
a common zero of the three quotients `Qₖ = Fₖ / G`, and the elimination of `Elim14.lean`
(saturated by `D G`) bounds the number of such points.

* `bdivLin`: the quotient by `G = g₁ Y + g₀` (not trusted), `divChk`: `F = G Q` exactly.
* `isoChk`: the three quotients and the bound `n` of their common zeros off `X(1 + X)Y(1 + Y)DG`.
* `iso_card`: a set of residue points off the curve has at most `n` elements.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.FPoly NahmDR.BPoly

namespace NahmDR.Sec16

/-! ## The quotient by a curve linear in `Y` -/

/-- The coefficients of the quotient from the top: `q_{k-1} = (a_k - g₀ q_k) / g₁`. -/
def bdivLinAux (g1 g0 : FP) : List FP → FP → List FP
  | [], _ => []
  | a :: as, q =>
    let q' := Elim14.fquo (fsub a (fmul g0 q)) g1
    q' :: bdivLinAux g1 g0 as q'

/-- The quotient of `A` by `G = g₁ Y + g₀` (exact when `G ∣ A`; not trusted). -/
def bdivLin (g1 g0 : FP) (A : BP) : BP :=
  match A.reverse with
  | [] => []
  | an :: rest =>
    let qtop := Elim14.fquo an g1
    (qtop :: bdivLinAux g1 g0 rest.dropLast qtop).reverse

/-- `F = G Q` over `𝔽₇`. -/
def divChk (F G Q : BP) : Bool := bzero (bsub F (bmul G Q))

/-- The three residue forms of the determinant-unit census at `(a₀, b₀, d₀, B₀, C₀, r₀)`, and
`D`. -/
def duF1 (a0 b0 d0 B0 C0 r0 : ℕ) : BP :=
  DU14.F1 (DU14.stage2 (B0 : ZMod 7) (C0 : ZMod 7)
      (DU14.stage1 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) DU14.cR))
    (DU14.Dbp (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) (r0 : ZMod 7)

def duF2 (a0 b0 d0 B0 C0 r0 : ℕ) : BP :=
  DU14.F2 (DU14.stage2 (B0 : ZMod 7) (C0 : ZMod 7)
      (DU14.stage1 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) DU14.cJ2))
    (DU14.stage2 (B0 : ZMod 7) (C0 : ZMod 7)
      (DU14.stage1 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) DU14.cAG))
    (DU14.Dbp (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) (r0 : ZMod 7)

def duF3 (a0 b0 d0 B0 C0 r0 : ℕ) : BP :=
  DU14.F3 (DU14.stage2 (B0 : ZMod 7) (C0 : ZMod 7)
      (DU14.stage1 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) DU14.cJ3))
    (DU14.stage2 (B0 : ZMod 7) (C0 : ZMod 7)
      (DU14.stage1 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) DU14.cVG))
    (DU14.stage2 (B0 : ZMod 7) (C0 : ZMod 7)
      (DU14.stage1 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) DU14.cAG))
    (DU14.Dbp (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) (r0 : ZMod 7)

/-- **The check of the isolated points**: `G` divides the three forms, and the common zeros of
the quotients off `X(1 + X)Y(1 + Y)DG` are at most `n`. -/
def isoChk (a0 b0 d0 B0 C0 r0 : ℕ) (g1 g0 : FP) (n : ℕ) : Bool :=
  let G : BP := [g0, g1]
  let F1 := duF1 a0 b0 d0 B0 C0 r0
  let F2 := duF2 a0 b0 d0 B0 C0 r0
  let F3 := duF3 a0 b0 d0 B0 C0 r0
  let Q1 := bdivLin g1 g0 F1
  let Q2 := bdivLin g1 g0 F2
  let Q3 := bdivLin g1 g0 F3
  divChk F1 G Q1 && divChk F2 G Q2 && divChk F3 G Q3 &&
    Elim14.boundOK n (Elim14.solve Q1 Q2 Q3 (bmul (DU14.Dbp (a0 : ZMod 7) (b0 : ZMod 7)
      (d0 : ZMod 7)) G))

/-! ## The count -/

section Count

variable {K : Type*} [Field K] (φ : ZMod 7 →+* K)

theorem ev2_of_divChk {F G Q : BP} (h : divChk F G Q = true) (x y : K) :
    ev2 φ x y F = ev2 φ x y G * ev2 φ x y Q := by
  have e := ev2_of_bzero φ x y h
  rw [ev2_bsub, ev2_bmul] at e
  exact sub_eq_zero.mp e

/-- **At most `n` residue points off the curve.** -/
theorem iso_card {a0 b0 d0 B0 C0 r0 : ℕ} {g1 g0 : FP} {n : ℕ}
    (h : isoChk a0 b0 d0 B0 C0 r0 g1 g0 n = true) (T : Finset (K × K))
    (hT : ∀ z ∈ T, ev2 φ z.1 z.2 (duF1 a0 b0 d0 B0 C0 r0) = 0 ∧
      ev2 φ z.1 z.2 (duF2 a0 b0 d0 B0 C0 r0) = 0 ∧ ev2 φ z.1 z.2 (duF3 a0 b0 d0 B0 C0 r0) = 0 ∧
      z.1 ≠ 0 ∧ 1 + z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ 1 + z.2 ≠ 0 ∧
      ev2 φ z.1 z.2 (DU14.Dbp (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) ≠ 0 ∧
      ev2 φ z.1 z.2 [g0, g1] ≠ 0) :
    T.card ≤ n := by
  unfold isoChk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, hb⟩ := h
  refine Elim14.card_le_of_boundOK φ hb T fun z hz => ?_
  obtain ⟨h1, h2, h3, hx, hx1, hy, hy1, hD, hG⟩ := hT z hz
  have q : ∀ {F Q : BP}, divChk F [g0, g1] Q = true → ev2 φ z.1 z.2 F = 0 →
      ev2 φ z.1 z.2 Q = 0 := by
    intro F Q hd hF
    rw [ev2_of_divChk φ hd] at hF
    exact (mul_eq_zero.mp hF).resolve_left hG
  refine Elim14.solve_sound φ (q d1 h1) (q d2 h2) (q d3 h3) hx hx1 hy hy1 ?_
  rw [ev2_bmul]
  exact mul_ne_zero hD hG

end Count

/-! ## The curve `XY = 1` -/

/-- `G = XY - 1`: `g₁ = X`, `g₀ = -1`. -/
def gX1 : FP := [0, 1]

def g01 : FP := [6]

theorem ev2_XY1 {K : Type*} [Field K] (φ : ZMod 7 →+* K) (x y : K) :
    ev2 φ x y [g01, gX1] = x * y - 1 := by
  rw [ev2_cons, ev2_cons, ev2_nil, g01, gX1, ev1_cons, ev1_nil, ev1_cons, ev1_cons, ev1_nil]
  have h6 : φ 6 = -1 := by
    have e : (6 : ZMod 7) = -1 := by decide
    rw [e, map_neg, map_one]
  rw [h6, map_zero, map_one]
  ring

end NahmDR.Sec16
