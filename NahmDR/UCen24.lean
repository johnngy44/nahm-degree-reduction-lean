import NahmDR.UCen24Data
import NahmDR.Con24CBase

/-!
# The determinant-unit census of the integral zero-cubic rows

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 17 and 20.2.
Let `(B̄, C̄, r̄) ∈ 𝔽₇³` and let `S ⊆ k₇²` be a finite set of residue points `(ξ, η)` of
determinant-unit places (`UEq`: `ξ, ξ + 1, η, η + 1, ξ + η + 1 ≠ 0` and the four residue
equations). Then `|S| ≤ 2` (`fib_card`), provided at the shifts `(0,0), (0,1), (1,0)` all points of
`S` also satisfy the two linear conditions of the rank test in one nonzero direction `e`
(`rankC`). The proof reads the census `UCen24Data.uCenOK_ok`: every point is either a root `ξ` of
the main certificate with `η = −f₁₀(ξ)/f₁₁(ξ)` or lies on the special line `ξ = x` with `η` a root
of the special certificate (`fib_point`), and the two certificates have at most two roots
together (resp. the certificates of the rank test, `fib_point_rank`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Calc NahmDR.QPoly NahmDR.FPoly NahmDR.Res22 Polynomial

namespace NahmDR.Con24.UC

/-! ## Values of level lists -/

/-- `Σₖ ηᵏ Pₖ(ξ)`. -/
def evL (ξ η : k7) : List FP → k7
  | [] => 0
  | P :: L => (toPoly P).eval₂ φ7 ξ + η * evL ξ η L

theorem ev_nil' (ξ : k7) : (toPoly ([] : FP)).eval₂ φ7 ξ = 0 := by
  rw [toPoly_nil, eval₂_zero]

theorem evL_nil (ξ η : k7) : evL ξ η [] = 0 := rfl

theorem evL_cons (ξ η : k7) (P : FP) (L : List FP) :
    evL ξ η (P :: L) = (toPoly P).eval₂ φ7 ξ + η * evL ξ η L := rfl

theorem ev_levD (ξ η : k7) (a b g B C : ZMod 7) : ∀ M : Nest2,
    evL ξ η (levD a b g B C M) = evN2 ξ η (φ7 a) (φ7 b) (φ7 g) (φ7 B) (φ7 C) (φ7 0) M
  | [] => rfl
  | N :: M => by
    have e : levD a b g B C (N :: M) = fpC B C 0 (dirC a b g N) :: levD a b g B C M := rfl
    rw [e, evL_cons, ev_fpC, ev_levD ξ η a b g B C M]
    rfl

theorem ev_subAt (ξ η : k7) (p : FP) : ∀ (L : List FP) (k : ℕ),
    evL ξ η (subAt L k p) = evL ξ η L - η ^ k * (toPoly p).eval₂ φ7 ξ
  | [], 0 => by
    have e : subAt [] 0 p = [fsub [] p] := rfl
    rw [e]
    simp only [evL_cons, evL_nil, ev_fsub, ev_nil']
    ring
  | [], k + 1 => by
    have e : subAt [] (k + 1) p = [] :: subAt [] k p := rfl
    rw [e, evL_cons, ev_subAt ξ η p [] k]
    simp only [evL_nil, ev_nil']
    ring
  | q :: L, 0 => by
    have e : subAt (q :: L) 0 p = fsub q p :: L := rfl
    rw [e]
    simp only [evL_cons, ev_fsub]
    ring
  | q :: L, k + 1 => by
    have e : subAt (q :: L) (k + 1) p = q :: subAt L k p := rfl
    rw [e, evL_cons, evL_cons, ev_subAt ξ η p L k]
    ring

theorem ev_dropZ (ξ η : k7) : ∀ L : List FP, evL ξ η L = η ^ (dropZ L).1 * evL ξ η (dropZ L).2
  | [] => by
    have e : dropZ [] = (0, []) := rfl
    rw [e]
    dsimp only
    rw [pow_zero, one_mul]
  | q :: L => by
    by_cases hq : fzero q = true
    · have e : dropZ (q :: L) = ((dropZ L).1 + 1, (dropZ L).2) := by simp [dropZ, hq]
      rw [e]
      dsimp only
      rw [evL_cons, toPoly_eq_zero_of_fzero q hq, eval₂_zero, zero_add, ev_dropZ ξ η L]
      ring
    · have e : dropZ (q :: L) = (0, q :: L) := by simp [dropZ, hq]
      rw [e]
      dsimp only
      rw [pow_zero, one_mul]

theorem ev_homU {ξ η : k7} {f0 f1 : FP}
    (hη : (toPoly f1).eval₂ φ7 ξ * η + (toPoly f0).eval₂ φ7 ξ = 0) : ∀ G : List FP,
    (toPoly (homU f0 f1 G)).eval₂ φ7 ξ = (toPoly f1).eval₂ φ7 ξ ^ (G.length - 1) * evL ξ η G
  | [] => by
    have e : homU f0 f1 [] = [] := rfl
    rw [e, ev_nil', evL_nil, mul_zero]
  | q :: L => by
    have e0 : (toPoly f0).eval₂ φ7 ξ = -((toPoly f1).eval₂ φ7 ξ * η) := by
      linear_combination hη
    have e : homU f0 f1 (q :: L) =
        fadd (fmul q (fpow f1 L.length)) (fmul (fsub [] f0) (homU f0 f1 L)) := rfl
    rw [e, ev_fadd, ev_fmul, ev_fmul, ev_fpow, ev_fsub, ev_nil', ev_homU hη L, e0, evL_cons,
      List.length_cons, Nat.add_sub_cancel]
    cases L with
    | nil =>
      rw [evL_nil]
      simp
    | cons q' L' =>
      rw [List.length_cons, Nat.add_sub_cancel]
      ring

theorem ev_fev (x : ZMod 7) : ∀ P : FP, φ7 (fev x P) = (toPoly P).eval₂ φ7 (φ7 x)
  | [] => by
    rw [ev_nil']
    exact map_zero φ7
  | c :: l => by
    have e : fev x (c :: l) = c + x * fev x l := rfl
    rw [e, map_add, map_mul, ev_fev x l, toPoly_cons, eval₂_add, eval₂_mul, eval₂_C, eval₂_X]

theorem ev_mapfev (x : ZMod 7) (η : k7) : ∀ G : List FP,
    (toPoly (G.map (fev x))).eval₂ φ7 η = evL (φ7 x) η G
  | [] => by
    rw [List.map_nil, ev_nil', evL_nil]
  | P :: G => by
    rw [List.map_cons, toPoly_cons, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, ev_mapfev x η G,
      evL_cons, ev_fev]

theorem ev_X3 (ξ : k7) (r : ZMod 7) : (toPoly [0, 0, 0, r]).eval₂ φ7 ξ = φ7 r * ξ ^ 3 := by
  simp only [toPoly_cons, toPoly_nil, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero,
    map_zero]
  ring

theorem ev_lin2 (η : k7) (c : ZMod 7) : (toPoly [c, 1]).eval₂ φ7 η = φ7 c + η := by
  simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero, eval₂_add, eval₂_C, eval₂_X, map_one,
    mul_one]

/-! ## Roots -/

open Classical in
theorem card_rootsF {g : FP} (hz : fzero g = false) :
    ((toPoly g).map φ7).roots.toFinset.card ≤ degB g := by
  calc ((toPoly g).map φ7).roots.toFinset.card ≤ ((toPoly g).map φ7).roots.card :=
        Multiset.toFinset_card_le _
    _ ≤ ((toPoly g).map φ7).natDegree := Polynomial.card_roots' _
    _ ≤ (toPoly g).natDegree := by apply Polynomial.natDegree_map_le
    _ ≤ g.length - 1 := natDegree_toPoly_le _

open Classical in
theorem mem_rootsF {g : FP} (hz : fzero g = false) {ξ : k7}
    (h0 : (toPoly g).eval₂ φ7 ξ = 0) : ξ ∈ ((toPoly g).map φ7).roots.toFinset := by
  have hne : (toPoly g).map φ7 ≠ 0 :=
    (Polynomial.map_ne_zero_iff φ7_injective).mpr (toPoly_ne_zero hz)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
    Polynomial.eval_map]
  exact h0

theorem fzero_one : fzero ([1] : FP) = false := by decide

/-! ## The data of a fibre -/

/-- `f₁₀`. -/
def fF0 (B C r : ZMod 7) : FP := ((uLevs B C r).getD 0 []).getD 0 []

/-- `f₁₁`. -/
def fF1 (B C r : ZMod 7) : FP := ((uLevs B C r).getD 0 []).getD 1 []

/-- The main certificate. -/
def fKm (B C r : ZMod 7) : Cert :=
  mkCertC (mainPs (fF0 B C r) (fF1 B C r) (uLevs B C r)) (mainHL (fF0 B C r) (fF1 B C r))

/-- `f₁₁ = hᵃ M`. -/
def fSx (B C r : ZMod 7) : ℕ × FP := stripX0 ((fF1 B C r).length + 1) (fF1 B C r)

/-- The root of `M` (if `M` is linear). -/
def fX (B C r : ZMod 7) : ZMod 7 := -((fSx B C r).2.getD 0 0 * finv ((fSx B C r).2.getD 1 0))

/-- The special certificate. -/
def fKs (B C r : ZMod 7) : Cert := mkCertC (specPs (uLevs B C r) (fX B C r)) [1 + fX B C r, 1]

/-- Its `gp` (or `1` without a special line). -/
def fGs (B C r : ZMod 7) : FP := if (fSx B C r).2.length = 2 then (fKs B C r).gp else [1]

theorem fib_facts {B C r : ZMod 7} (h : fibOK B C r = true) :
    ((uLevs B C r).getD 0 []).length = 2 ∧
    feq (fmul (fpow [0, 1] (fSx B C r).1) (fSx B C r).2) (fF1 B C r) = true ∧
    certChk (mainPs (fF0 B C r) (fF1 B C r) (uLevs B C r)) (mainHL (fF0 B C r) (fF1 B C r)) 12
      (fKm B C r) = true ∧
    (((fSx B C r).2.length = 1 ∧ (fSx B C r).2.getD 0 0 ≠ 0) ∨
      ((fSx B C r).2.length = 2 ∧ (fSx B C r).2.getD 1 0 ≠ 0 ∧
        (fSx B C r).2.getD 0 0 + (fSx B C r).2.getD 1 0 * fX B C r = 0 ∧
        certChk (specPs (uLevs B C r) (fX B C r)) [1 + fX B C r, 1] 12 (fKs B C r) = true)) ∧
    (degB (fKm B C r).gp + degB (fGs B C r) ≤ 2 ∨
      (excOK B C = true ∧ rankAll (fF0 B C r) (fF1 B C r) (fKm B C r).gp (fGs B C r) (fX B C r)
        (parseN2 (excS B C).1) (parseN2 (excS B C).2) = true)) := by
  unfold fibOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h

theorem fGs_ne {B C r : ZMod 7} (h : fibOK B C r = true) : fzero (fGs B C r) = false := by
  obtain ⟨-, -, -, hs, -⟩ := fib_facts h
  unfold fGs
  rcases hs with ⟨h1, -⟩ | ⟨h2, -, -, hc⟩
  · rw [if_neg (show ¬ (fSx B C r).2.length = 2 by omega)]
    exact fzero_one
  · rw [if_pos h2]
    exact (cert_ne hc).1

/-! ## Points -/

/-- **The residue equations** of a determinant-unit point `(ξ, η) = (h̄, D̄)`. -/
structure UEq (B C r : ZMod 7) (ξ η : k7) : Prop where
  hξ : ξ ≠ 0
  hξ1 : ξ + 1 ≠ 0
  hη : η ≠ 0
  hη1 : η + 1 ≠ 0
  hξη : ξ + η + 1 ≠ 0
  e1 : evN2 ξ η 0 0 0 (φ7 B) (φ7 C) 0 (parseN2 sU1) = φ7 r * ξ ^ 3 * η ^ 3
  e2 : evN2 ξ η 0 0 0 (φ7 B) (φ7 C) 0 (parseN2 sU2) = 0
  e3 : evN2 ξ η 0 0 0 (φ7 B) (φ7 C) 0 (parseN2 sU3) = 0
  e4 : evN2 ξ η 0 0 0 (φ7 B) (φ7 C) 0 (parseN2 sU4) = 0

theorem ev_dropZ_zero {ξ η : k7} (hη : η ≠ 0) {L : List FP} (h : evL ξ η L = 0) :
    evL ξ η (dropZ L).2 = 0 := by
  rw [ev_dropZ ξ η L] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hη)

theorem UEq.levs {B C r : ZMod 7} {ξ η : k7} (U : UEq B C r ξ η) :
    evL ξ η ((uLevs B C r).getD 0 []) = 0 ∧ evL ξ η ((uLevs B C r).getD 1 []) = 0 ∧
      evL ξ η ((uLevs B C r).getD 2 []) = 0 ∧ evL ξ η ((uLevs B C r).getD 3 []) = 0 := by
  have g0 : (uLevs B C r).getD 0 [] =
      (dropZ (subAt (levD 0 0 0 B C (parseN2 sU1)) 3 [0, 0, 0, r])).2 := rfl
  have g1 : (uLevs B C r).getD 1 [] = (dropZ (levD 0 0 0 B C (parseN2 sU2))).2 := rfl
  have g2 : (uLevs B C r).getD 2 [] = (dropZ (levD 0 0 0 B C (parseN2 sU3))).2 := rfl
  have g3 : (uLevs B C r).getD 3 [] = (dropZ (levD 0 0 0 B C (parseN2 sU4))).2 := rfl
  rw [g0, g1, g2, g3]
  refine ⟨ev_dropZ_zero U.hη ?_, ev_dropZ_zero U.hη ?_, ev_dropZ_zero U.hη ?_,
    ev_dropZ_zero U.hη ?_⟩
  · rw [ev_subAt, ev_levD, map_zero φ7, U.e1, ev_X3]
    ring
  · rw [ev_levD, map_zero φ7, U.e2]
  · rw [ev_levD, map_zero φ7, U.e3]
  · rw [ev_levD, map_zero φ7, U.e4]

/-- The first equation is `f₁₀(ξ) + η f₁₁(ξ) = 0`. -/
theorem UEq.lin {B C r : ZMod 7} (hfib : fibOK B C r = true) {ξ η : k7} (U : UEq B C r ξ η) :
    (toPoly (fF1 B C r)).eval₂ φ7 ξ * η + (toPoly (fF0 B C r)).eval₂ φ7 ξ = 0 := by
  obtain ⟨hl, -⟩ := fib_facts hfib
  obtain ⟨l0, -⟩ := U.levs
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hl
  have h0 : fF0 B C r = a := by
    unfold fF0
    rw [hab]
    rfl
  have h1 : fF1 B C r = b := by
    unfold fF1
    rw [hab]
    rfl
  rw [hab, evL_cons, evL_cons, evL_nil] at l0
  rw [h0, h1]
  linear_combination l0

/-- A root of a linear polynomial `M = [m₀, m₁]` with `m₀ + m₁ x = 0` is `x`. -/
theorem lin_root {M : FP} {x : ZMod 7} {ξ : k7} (h2 : M.length = 2) (hm1 : M.getD 1 0 ≠ 0)
    (hmx : M.getD 0 0 + M.getD 1 0 * x = 0) (hM : (toPoly M).eval₂ φ7 ξ = 0) : ξ = φ7 x := by
  obtain ⟨m0, m1, rfl⟩ := List.length_eq_two.mp h2
  have hm1' : m1 ≠ 0 := hm1
  have hmx' : m0 + m1 * x = 0 := hmx
  simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero, eval₂_add, eval₂_mul, eval₂_C,
    eval₂_X] at hM
  have e1 : φ7 m0 + φ7 m1 * φ7 x = 0 := by
    rw [← map_mul φ7, ← map_add φ7, hmx', map_zero φ7]
  have hφ : φ7 m1 ≠ 0 := fun h => hm1' (φ7_injective (h.trans (map_zero φ7).symm))
  have e2 : φ7 m1 * (ξ - φ7 x) = 0 := by linear_combination hM - e1
  exact sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left hφ)

theorem fGs_pos {B C r : ZMod 7} (h2 : (fSx B C r).2.length = 2) : fGs B C r = (fKs B C r).gp := by
  unfold fGs
  rw [if_pos h2]

set_option maxHeartbeats 1000000 in
/-- **The special line**: a point with `f₁₁(ξ) = 0` has `ξ = x` and `η` a root of the special
certificate. -/
theorem fib_special {B C r : ZMod 7} (hfib : fibOK B C r = true) {ξ η : k7}
    (U : UEq B C r ξ η) (hf1 : (toPoly (fF1 B C r)).eval₂ φ7 ξ = 0) :
    (fSx B C r).2.length = 2 ∧ ξ = φ7 (fX B C r) ∧ (toPoly (fGs B C r)).eval₂ φ7 η = 0 := by
  obtain ⟨-, hfeq, -, hs, -⟩ := fib_facts hfib
  obtain ⟨l0, l1, l2, l3⟩ := U.levs
  have hM : (toPoly (fSx B C r).2).eval₂ φ7 ξ = 0 := by
    have e := ev_feq ξ hfeq
    rw [ev_fmul, ev_fpow, toPoly_X, eval₂_X, hf1] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ U.hξ)
  rcases hs with ⟨h1, hc0⟩ | ⟨h2, hm1, hmx, hcs⟩
  · exfalso
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp h1
    rw [hc, ev_const] at hM
    have hc' : c ≠ 0 := by
      rw [hc] at hc0
      exact hc0
    exact hc' (φ7_injective (hM.trans (map_zero φ7).symm))
  · have hξx : ξ = φ7 (fX B C r) := lin_root h2 hm1 hmx hM
    refine ⟨h2, hξx, ?_⟩
    rw [fGs_pos h2]
    refine cert_root hcs ?_ U.hη U.hη1 ?_
    · intro P hP
      simp only [specPs, List.mem_cons, List.mem_nil_iff, or_false] at hP
      rcases hP with hP | hP | hP | hP <;> rw [hP, ev_mapfev, ← hξx]
      · exact l0
      · exact l1
      · exact l2
      · exact l3
    · rw [ev_lin2, map_add, map_one, ← hξx]
      intro h
      apply U.hξη
      linear_combination h

set_option maxHeartbeats 1000000 in
/-- **The main branch**: a point with `f₁₁(ξ) ≠ 0` has `ξ` a root of the main certificate. -/
theorem fib_main {B C r : ZMod 7} (hfib : fibOK B C r = true) {ξ η : k7} (U : UEq B C r ξ η)
    (hf1 : (toPoly (fF1 B C r)).eval₂ φ7 ξ ≠ 0) : (toPoly (fKm B C r).gp).eval₂ φ7 ξ = 0 := by
  obtain ⟨-, -, hcm, -, -⟩ := fib_facts hfib
  obtain ⟨-, l1, l2, l3⟩ := U.levs
  have hlin := U.lin hfib
  have e0 : (toPoly (fF0 B C r)).eval₂ φ7 ξ = -((toPoly (fF1 B C r)).eval₂ φ7 ξ * η) := by
    linear_combination hlin
  refine cert_root hcm ?_ U.hξ U.hξ1 ?_
  · intro P hP
    simp only [mainPs, List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with hP | hP | hP | hP <;> rw [hP, ev_homU hlin]
    · rw [l1, mul_zero]
    · rw [l2, mul_zero]
    · rw [l3, mul_zero]
    · rw [l3, mul_zero]
  · unfold mainHL
    rw [ev_fmul, ev_fmul, ev_fmul, ev_fsub, ev_fsub, ev_fmul, e0]
    have hX1 : (toPoly ([1, 1] : FP)).eval₂ φ7 ξ = 1 + ξ := by
      rw [toPoly_X_add_one, eval₂_add, eval₂_X, eval₂_one]
      ring
    rw [hX1]
    have a1 : -((toPoly (fF1 B C r)).eval₂ φ7 ξ * η) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hf1 U.hη)
    have a2 : (toPoly (fF1 B C r)).eval₂ φ7 ξ - -((toPoly (fF1 B C r)).eval₂ φ7 ξ * η) ≠ 0 := by
      have e : (toPoly (fF1 B C r)).eval₂ φ7 ξ - -((toPoly (fF1 B C r)).eval₂ φ7 ξ * η) =
          (toPoly (fF1 B C r)).eval₂ φ7 ξ * (η + 1) := by ring
      rw [e]
      exact mul_ne_zero hf1 U.hη1
    have a3 : (1 + ξ) * (toPoly (fF1 B C r)).eval₂ φ7 ξ -
        -((toPoly (fF1 B C r)).eval₂ φ7 ξ * η) ≠ 0 := by
      have e : (1 + ξ) * (toPoly (fF1 B C r)).eval₂ φ7 ξ -
          -((toPoly (fF1 B C r)).eval₂ φ7 ξ * η) =
          (toPoly (fF1 B C r)).eval₂ φ7 ξ * (ξ + η + 1) := by ring
      rw [e]
      exact mul_ne_zero hf1 U.hξη
    exact mul_ne_zero (mul_ne_zero hf1 a1) (mul_ne_zero a2 a3)

/-- **A residue point** lies on the main branch (`ξ` a root of the main `gp`) or on the special
line. -/
theorem fib_point {B C r : ZMod 7} (hfib : fibOK B C r = true) {ξ η : k7} (U : UEq B C r ξ η) :
    ((toPoly (fF1 B C r)).eval₂ φ7 ξ ≠ 0 ∧ (toPoly (fKm B C r).gp).eval₂ φ7 ξ = 0) ∨
    ((fSx B C r).2.length = 2 ∧ ξ = φ7 (fX B C r) ∧ (toPoly (fGs B C r)).eval₂ φ7 η = 0) := by
  by_cases hf1 : (toPoly (fF1 B C r)).eval₂ φ7 ξ = 0
  · exact Or.inr (fib_special hfib U hf1)
  · exact Or.inl ⟨hf1, fib_main hfib U hf1⟩

/-! ## The rank test -/

/-- **The linear conditions** of the rank test in the direction `e` with the literal `s`. -/
def rankC (e : List (ZMod 7)) (s : String) (ξ η : k7) : Prop :=
  evN2 ξ η (φ7 (e.getD 0 0)) (φ7 (e.getD 1 0)) (φ7 (e.getD 2 0)) (φ7 (e.getD 3 0))
    (φ7 (e.getD 4 0)) 0 (parseN2 s) = 0

theorem mem_allV' : ∀ v : List (ZMod 7), v ∈ allV v.length
  | [] => by simp [allV]
  | x :: v => by
    rw [List.length_cons, allV, List.mem_flatMap]
    refine ⟨x, ?_, ?_⟩
    · revert x
      decide
    · rw [List.mem_map]
      exact ⟨v, mem_allV' v, rfl⟩

/-- The certificates of the rank test in the direction `e`. -/
def rkM (f0 f1 gm : FP) (N2 N4 : Nest2) (e : List (ZMod 7)) : Cert :=
  mkCertC [gm, homU f0 f1 (levD (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) (e.getD 4 0) N2),
    homU f0 f1 (levD (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) (e.getD 4 0) N4),
    homU f0 f1 (levD (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) (e.getD 4 0) N4)] [1]

/-- The special certificate of the rank test. -/
def rkS (gs : FP) (x : ZMod 7) (N2 N4 : Nest2) (e : List (ZMod 7)) : Cert :=
  mkCertC [gs, (levD (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) (e.getD 4 0) N2).map
    (fev x), (levD (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) (e.getD 4 0) N4).map (fev x),
    (levD (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) (e.getD 4 0) N4).map (fev x)]
    [1 + x, 1]

theorem rankE_facts {f0 f1 gm gs : FP} {x : ZMod 7} {N2 N4 : Nest2} {e : List (ZMod 7)}
    (h : rankE f0 f1 gm gs x N2 N4 e = true) :
    certChk [gm, homU f0 f1 (levD (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0)
        (e.getD 4 0) N2),
      homU f0 f1 (levD (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) (e.getD 4 0) N4),
      homU f0 f1 (levD (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) (e.getD 4 0) N4)]
      [1] 12 (rkM f0 f1 gm N2 N4 e) = true ∧
    certChk [gs, (levD (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) (e.getD 4 0) N2).map
        (fev x),
      (levD (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) (e.getD 4 0) N4).map (fev x),
      (levD (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) (e.getD 4 0) N4).map (fev x)]
      [1 + x, 1] 12 (rkS gs x N2 N4 e) = true ∧
    degB (rkM f0 f1 gm N2 N4 e).gp + degB (rkS gs x N2 N4 e).gp ≤ 2 := by
  unfold rankE at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- **A residue point satisfying the rank conditions** lies over a root of the rank
certificates. -/
theorem fib_point_rank {B C r : ZMod 7} (hfib : fibOK B C r = true) {ξ η : k7}
    (U : UEq B C r ξ η) {e : List (ZMod 7)} {s2 s4 : String}
    (hr2 : rankC e s2 ξ η) (hr4 : rankC e s4 ξ η)
    (hrk : rankE (fF0 B C r) (fF1 B C r) (fKm B C r).gp (fGs B C r) (fX B C r) (parseN2 s2)
      (parseN2 s4) e = true) :
    ((toPoly (fF1 B C r)).eval₂ φ7 ξ ≠ 0 ∧
      (toPoly (rkM (fF0 B C r) (fF1 B C r) (fKm B C r).gp (parseN2 s2) (parseN2 s4) e).gp).eval₂
        φ7 ξ = 0) ∨
    ((fSx B C r).2.length = 2 ∧ ξ = φ7 (fX B C r) ∧
      (toPoly (rkS (fGs B C r) (fX B C r) (parseN2 s2) (parseN2 s4) e).gp).eval₂ φ7 η = 0) := by
  obtain ⟨hm, hs, -⟩ := rankE_facts hrk
  have l2 : evL ξ η (levD (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) (e.getD 4 0)
      (parseN2 s2)) = 0 := by
    rw [ev_levD, map_zero φ7]
    exact hr2
  have l4 : evL ξ η (levD (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) (e.getD 4 0)
      (parseN2 s4)) = 0 := by
    rw [ev_levD, map_zero φ7]
    exact hr4
  rcases fib_point hfib U with ⟨hf1, hg⟩ | ⟨h2, hξx, hg⟩
  · left
    refine ⟨hf1, cert_root hm ?_ U.hξ U.hξ1 ?_⟩
    · intro P hP
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
      have hlin := U.lin hfib
      rcases hP with hP | hP | hP | hP
      · rw [hP]
        exact hg
      · rw [hP, ev_homU hlin, l2, mul_zero]
      · rw [hP, ev_homU hlin, l4, mul_zero]
      · rw [hP, ev_homU hlin, l4, mul_zero]
    · rw [ev_const, map_one]
      exact one_ne_zero
  · right
    refine ⟨h2, hξx, cert_root hs ?_ U.hη U.hη1 ?_⟩
    · intro P hP
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
      rcases hP with hP | hP | hP | hP
      · rw [hP]
        exact hg
      · rw [hP, ev_mapfev, ← hξx]
        exact l2
      · rw [hP, ev_mapfev, ← hξx]
        exact l4
      · rw [hP, ev_mapfev, ← hξx]
        exact l4
    · rw [ev_lin2, map_add, map_one, ← hξx]
      intro h
      apply U.hξη
      linear_combination h

/-! ## The count -/

open Classical in
/-- The solution `η` of `a η + b = 0` (`0` if there is none). -/
def linSol (a b : k7) : k7 := if h : ∃ η : k7, a * η + b = 0 then Classical.choose h else 0

open Classical in
theorem linSol_eq {a b η : k7} (ha : a ≠ 0) (h : a * η + b = 0) : η = linSol a b := by
  have hex : ∃ η : k7, a * η + b = 0 := ⟨η, h⟩
  have hc : a * Classical.choose hex + b = 0 := Classical.choose_spec hex
  unfold linSol
  rw [dif_pos hex]
  have e : a * (η - Classical.choose hex) = 0 := by linear_combination h - hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ha)

open Classical in
/-- The finite set of candidates of two certificates. -/
def candT (f0 f1 gm gs : FP) (x : ZMod 7) : Finset (k7 × k7) :=
  (((toPoly gm).map φ7).roots.toFinset.image fun ξ =>
      (ξ, linSol ((toPoly f1).eval₂ φ7 ξ) ((toPoly f0).eval₂ φ7 ξ))) ∪
    (((toPoly gs).map φ7).roots.toFinset.image fun η => (φ7 x, η))

open Classical in
theorem candT_card {f0 f1 gm gs : FP} (x : ZMod 7) (hm : fzero gm = false)
    (hs : fzero gs = false) : (candT f0 f1 gm gs x).card ≤ degB gm + degB gs := by
  unfold candT
  calc _ ≤ _ := Finset.card_union_le _ _
    _ ≤ ((toPoly gm).map φ7).roots.toFinset.card + ((toPoly gs).map φ7).roots.toFinset.card :=
        add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ degB gm + degB gs := add_le_add (card_rootsF hm) (card_rootsF hs)

open Classical in
theorem mem_candT_main {f0 f1 gm gs : FP} {x : ZMod 7} (hm : fzero gm = false) {ξ η : k7}
    (hf1 : (toPoly f1).eval₂ φ7 ξ ≠ 0)
    (hlin : (toPoly f1).eval₂ φ7 ξ * η + (toPoly f0).eval₂ φ7 ξ = 0)
    (hg : (toPoly gm).eval₂ φ7 ξ = 0) : (ξ, η) ∈ candT f0 f1 gm gs x := by
  unfold candT
  refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ξ, mem_rootsF hm hg, ?_⟩)
  rw [linSol_eq hf1 hlin]

open Classical in
theorem mem_candT_spec {f0 f1 gm gs : FP} {x : ZMod 7} (hs : fzero gs = false) {ξ η : k7}
    (hξ : ξ = φ7 x) (hg : (toPoly gs).eval₂ φ7 η = 0) : (ξ, η) ∈ candT f0 f1 gm gs x := by
  unfold candT
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨η, mem_rootsF hs hg, ?_⟩)
  rw [hξ]

/-- **At most two determinant-unit residue points in a fibre.** At the exceptional shifts, the
points must also satisfy the rank conditions in a common nonzero direction `e`. -/
theorem fib_card {B C r : ZMod 7} (S : Finset (k7 × k7)) (hU : ∀ p ∈ S, UEq B C r p.1 p.2)
    {e : List (ZMod 7)} (he5 : e.length = 5) (hne : ∃ c ∈ e, c ≠ 0)
    (hR : excOK B C = true → ∀ p ∈ S, rankC e (excS B C).1 p.1 p.2 ∧ rankC e (excS B C).2 p.1 p.2) :
    S.card ≤ 2 := by
  have hfib : fibOK B C r = true := by
    have h := uCenOK_ok
    unfold uCenOK at h
    have hb := List.all_eq_true.mp h B.val (List.mem_range.mpr (ZMod.val_lt B))
    have hc := List.all_eq_true.mp hb C.val (List.mem_range.mpr (ZMod.val_lt C))
    have hr := List.all_eq_true.mp hc r.val (List.mem_range.mpr (ZMod.val_lt r))
    rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hr
  obtain ⟨-, -, hcm, -, hdeg⟩ := fib_facts hfib
  have hgm : fzero (fKm B C r).gp = false := (cert_ne hcm).1
  have hgs : fzero (fGs B C r) = false := fGs_ne hfib
  rcases hdeg with hdeg | ⟨hex, hrk⟩
  · -- the degrees add up to at most two
    refine le_trans (Finset.card_le_card fun p hp => ?_)
      ((candT_card (f0 := fF0 B C r) (f1 := fF1 B C r) (fX B C r) hgm hgs).trans hdeg)
    have U := hU p hp
    rcases fib_point hfib U with ⟨hf1, hg⟩ | ⟨-, hξx, hg⟩
    · exact mem_candT_main hgm hf1 (U.lin hfib) hg
    · exact mem_candT_spec hgs hξx hg
  · -- the rank test
    have hrkE : rankE (fF0 B C r) (fF1 B C r) (fKm B C r).gp (fGs B C r) (fX B C r)
        (parseN2 (excS B C).1) (parseN2 (excS B C).2) e = true := by
      have h1 := List.all_eq_true.mp hrk e (by rw [← he5]; exact mem_allV' e)
      simp only [Bool.or_eq_true] at h1
      rcases h1 with h0 | h0
      · exfalso
        obtain ⟨c, hc, hc0⟩ := hne
        exact hc0 (of_decide_eq_true (List.all_eq_true.mp h0 c hc))
      · exact h0
    obtain ⟨hm', hs', hd'⟩ := rankE_facts hrkE
    have hgm' := (cert_ne hm').1
    have hgs' := (cert_ne hs').1
    refine le_trans (Finset.card_le_card fun p hp => ?_)
      ((candT_card (f0 := fF0 B C r) (f1 := fF1 B C r) (fX B C r) hgm' hgs').trans hd')
    have U := hU p hp
    obtain ⟨r2, r4⟩ := hR hex p hp
    rcases fib_point_rank hfib U r2 r4 hrkE with ⟨hf1, hg⟩ | ⟨-, hξx, hg⟩
    · exact mem_candT_main hgm' hf1 (U.lin hfib) hg
    · exact mem_candT_spec hgs' hξx hg

end NahmDR.Con24.UC
