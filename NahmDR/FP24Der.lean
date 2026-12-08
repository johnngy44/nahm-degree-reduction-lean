import NahmDR.BP24Der
import NahmDR.FP24Red

/-!
# The five flat pairs: the derivative of the census

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 24.13 and
24.14 (as `BP24Der.lean` for the boundary pairs): "at each common root, a unit normal derivative
and the squarefree wedge gcd give a nonzero two-equation Jacobian". This file is the algebra over
a domain of characteristic `7`, with no analysis:

* `simpleChkF_ok` (compiled, one evaluation of the census): every support `S_η` is a nonzero
  constant, linear, or quadratic with nonzero discriminant;
* `simple_root`: a root of `S_η` is simple;
* `census_deriv`: where all the wedges and their derivatives vanish at `x ≠ 0, −1, c`, `S_η'`
  vanishes;
* `jac_zero`: the reduced rows and the vanishing of the `2 × 2` Jacobians `n̄₀ jₖ − n̄ₖ j₀` are
  contradictory.

The second part is generated from `BP24Der.lean` by `tools/fp24/gender.py`.
-/

namespace NahmDR

namespace FP

open BP

/-- Every support is a nonzero constant, linear, or quadratic with nonzero discriminant. -/
def simpleChkF : Bool :=
  [1, 2, 3, 4, 5].all fun c => dirsB.all fun η =>
    let S := (suppOfF c η).1.2.2.2
    (S == [S.getD 0 0] && S.getD 0 0 % 7 != 0) ||
      (S == [S.getD 0 0, S.getD 1 0] && S.getD 1 0 % 7 != 0) ||
      (S == [S.getD 0 0, S.getD 1 0, S.getD 2 0] &&
        (S.getD 1 0 * S.getD 1 0 + 3 * (S.getD 0 0 * S.getD 2 0)) % 7 != 0)

theorem simpleChkF_ok : simpleChkF = true := by
  native_decide

end FP

end NahmDR

noncomputable section

namespace NahmDR.FP

open NahmDR.BP

section Fdev

variable {R : Type*} [CommRing R] [CharP R 7]

theorem fdev_rowL (z i η0 η1 η2 η3 : ℕ) (x : R) :
    fdev (rowLF z i [η0, η1, η2, η3]) x =
      (η0 : R) * fdev (toF (shiftF z) (fLa z i)) x +
        (η1 : R) * fdev (toF (shiftF z) (fLb z i)) x +
        ((η2 : R) * fdev (toF (shiftF z) (fLR z i)) x +
          (η3 : R) * fdev (toF (shiftF z) (fK z i)) x) := by
  show fdev (fadd (fadd (fscale η0 (toF (shiftF z) (fLa z i)))
      (fscale η1 (toF (shiftF z) (fLb z i))))
    (fadd (fscale η2 (toF (shiftF z) (fLR z i))) (fscale η3 (toF (shiftF z) (fK z i))))) x = _
  rw [fdev_fadd, fdev_fadd, fdev_fadd, fdev_fscale, fdev_fscale, fdev_fscale, fdev_fscale]

end Fdev

/-! ## Simple roots, and the Jacobian -/

section Jac

variable {R : Type*} [CommRing R] [IsDomain R] [CharP R 7]

/-- **A root of a support is simple.** -/
theorem simple_root {z : ℕ} (hz : z ∈ [1, 2, 3, 4, 5]) {η : List ℕ} (hη : η ∈ dirsB) {x : R}
    (hS : fev (suppOfF z η).1.2.2.2 x = 0) : fdev (suppOfF z η).1.2.2.2 x ≠ 0 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp simpleChkF_ok z hz) η hη
  dsimp only at h
  generalize (suppOfF z η).1.2.2.2 = S at h hS ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  have h7 : (7 : R) = 0 := seven_eq_zero
  rcases h with (⟨e, h0⟩ | ⟨e, h1⟩) | ⟨e, hd⟩
  · -- a nonzero constant has no root
    exfalso
    generalize S.getD 0 0 = s0 at e h0
    subst e
    rw [fev_cons, fev_nil, mul_zero, add_zero] at hS
    exact cast_ne_zero_of h0 hS
  · -- linear
    generalize S.getD 0 0 = s0 at e
    generalize S.getD 1 0 = s1 at e h1
    subst e
    have e2 : fdev [s0, s1] x = (s1 : R) := by
      rw [fdev_cons, fev_cons, fev_nil, fdev_cons, fev_nil, fdev_nil]
      ring
    rw [e2]
    exact cast_ne_zero_of h1
  · -- quadratic with nonzero discriminant
    generalize S.getD 0 0 = s0 at e hd
    generalize S.getD 1 0 = s1 at e hd
    generalize S.getD 2 0 = s2 at e hd
    subst e
    intro hd0
    have eF : fev [s0, s1, s2] x = (s0 : R) + x * ((s1 : R) + x * (s2 : R)) := by
      rw [fev_cons, fev_cons, fev_cons, fev_nil]
      ring
    have eD : fdev [s0, s1, s2] x = (s1 : R) + 2 * (s2 : R) * x := by
      rw [fdev_cons, fev_cons, fev_cons, fev_nil, fdev_cons, fev_cons, fev_nil, fdev_cons,
        fev_nil, fdev_nil]
      ring
    rw [eF] at hS
    rw [eD] at hd0
    refine cast_ne_zero_of (R := R) hd ?_
    push_cast
    linear_combination ((s1 : R) + 2 * (s2 : R) * x) * hd0 - 4 * (s2 : R) * hS +
      (s0 : R) * (s2 : R) * h7

/-- **Where all the wedges and their derivatives vanish, the derivative of the support
vanishes.** -/
theorem census_deriv {z : ℕ} (hz : z ∈ [1, 2, 3, 4, 5]) {η : List ℕ} (hη : η ∈ dirsB) {x : R}
    (hx0 : x ≠ 0) (hx1 : 1 + x ≠ 0) (hxz : x - (z : R) ≠ 0)
    (hW : ∀ W ∈ wedgesF z η, fev W x = 0 ∧ fdev W x = 0) :
    fdev (suppOfF z η).1.2.2.2 x = 0 := by
  have hc := censusChkF_ok
  unfold censusChkF at hc
  have hz' := List.all_eq_true.mp hc z hz
  simp only [Bool.and_eq_true] at hz'
  have hok := List.all_eq_true.mp hz'.1.2 η hη
  unfold suppOfF at hok ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  dsimp only
  obtain ⟨⟨⟨h1, -⟩, h3⟩, -⟩ := hok
  -- the support vanishes at `x` (as in `census_root`)
  have f1 := congrArg (fun p => fev p x) h1
  have f3 := congrArg (fun p => fev p x) h3
  simp only [fev_fnorm, fev_fmul, fev_xpow, fev_fpowX1, fev_fpowXc] at f1 f3
  rw [fev_combo_zero x _ _ fun W hWm => (hW W hWm).1] at f1
  rw [← f1] at f3
  have hS := (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp f3).resolve_left
    fun h => hx0 (pow_eq_zero_iff'.mp h).1)).resolve_left
    fun h => hx1 (pow_eq_zero_iff'.mp h).1)).resolve_left fun h => hxz (pow_eq_zero_iff'.mp h).1
  -- and so does its derivative
  have e1 := congrArg (fun p => fdev p x) h1
  have e3 := congrArg (fun p => fdev p x) h3
  simp only [fdev_fnorm, fdev_fmul, fev_fmul, fev_xpow, fev_fpowX1, fev_fpowXc] at e1 e3
  rw [fdev_combo_zero x _ _ hW] at e1
  rw [← e1, hS] at e3
  simp only [mul_zero, zero_add, add_zero, zero_mul] at e3
  rcases mul_eq_zero.mp e3 with h | h
  · exact absurd (pow_eq_zero_iff'.mp h).1 hx0
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd (pow_eq_zero_iff'.mp h').1 hx1
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd (pow_eq_zero_iff'.mp h'').1 hxz
      · exact h''

/-- **The Jacobian.** The reduced rows `n̄ᵢ w + L̄ᵢ = 0` and the relations
`n̄₀ jₖ = n̄ₖ j₀`, `jᵢ = w n̄ᵢ' + L̄ᵢ'`, are contradictory at `x ≠ 0, −1, c`: they would make all
the wedges vanish to second order at `x`, a simple root of the support. -/
theorem jac_zero {z : ℕ} (hz : z ∈ [1, 2, 3, 4, 5]) {η : List ℕ} (hη : η ∈ dirsB) {x w : R}
    (hx0 : x ≠ 0) (hx1 : 1 + x ≠ 0) (hxz : x - (z : R) ≠ 0)
    (hrow : ∀ i, i < 4 → fev (colNF z i) x * w + fev (rowLF z i η) x = 0)
    (hjac : ∀ k, k < 4 → fev (colNF z 0) x * (w * fdev (colNF z k) x + fdev (rowLF z k η) x) =
      fev (colNF z k) x * (w * fdev (colNF z 0) x + fdev (rowLF z 0 η) x)) : False := by
  have hn0 := colN0_ne hz hx0 hxz
  have hWz := wedges_zero hrow
  have hS := census_root hz hη hx0 hx1 hxz hWz
  refine simple_root hz hη hS (census_deriv hz hη hx0 hx1 hxz fun W hW => ⟨hWz W hW, ?_⟩)
  unfold wedgesF at hW
  obtain ⟨ij, hij, rfl⟩ := List.mem_map.mp hW
  have hp : ∀ ij ∈ pairsB, ij.1 < 4 ∧ ij.2 < 4 := by decide
  obtain ⟨hi, hk⟩ := hp ij hij
  show fdev (fsub (fmul (colNF z ij.1) (rowLF z ij.2 η))
    (fmul (colNF z ij.2) (rowLF z ij.1 η))) x = 0
  rw [fdev_fsub, fdev_fmul, fdev_fmul]
  have key : fev (colNF z 0) x * (fdev (colNF z ij.1) x * fev (rowLF z ij.2 η) x +
      fev (colNF z ij.1) x * fdev (rowLF z ij.2 η) x -
      (fdev (colNF z ij.2) x * fev (rowLF z ij.1 η) x +
        fev (colNF z ij.2) x * fdev (rowLF z ij.1 η) x)) = 0 := by
    linear_combination (fev (colNF z 0) x * fdev (colNF z ij.1) x) * hrow ij.2 hk -
      (fev (colNF z 0) x * fdev (colNF z ij.2) x) * hrow ij.1 hi +
      fev (colNF z ij.1) x * hjac ij.2 hk - fev (colNF z ij.2) x * hjac ij.1 hi
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hn0
  · exact h

end Jac

end NahmDR.FP
