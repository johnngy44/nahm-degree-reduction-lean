import NahmDR.BP24Red

/-!
# The boundary pairs: the derivative of the census

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.18, the
uniqueness of the lift (Lemma 24.7): "at each common root, a unit normal derivative and the
squarefree wedge gcd give a nonzero two-equation Jacobian". This file is the algebra over a
domain of characteristic `7` (the residue ring `k7` is one), with no analysis:

* `fdev p x`: the derivative of the list `p` of coefficients modulo `7`, evaluated at `x`, with
  the rules for the list operations (`fdev_fadd`, `fdev_fmul`, …);
* `simpleChk_ok` (compiled, as long as the census): every support `S_η` is a nonzero constant,
  linear, or quadratic with nonzero discriminant (and, for the whole-field step, the two roots of
  a quadratic support do not have both `r r' = ±1` and `(r + 1)(r' + 1) = ±1`);
* `simple_root`: a root of `S_η` is simple;
* `census_deriv`: where all the wedges and their derivatives vanish, `S_η'` vanishes;
* `jac_zero`: the reduced rows and the vanishing of the `2 × 2` Jacobians `n̄₀ jₖ − n̄ₖ j₀` are
  contradictory.
-/

namespace NahmDR

namespace BP

/-- A quadratic support `s₀ + s₁ x + s₂ x²` whose roots `r, r'` do not have both `r r' = ±1` and
`(r + 1)(r' + 1) = ±1` (modulo `7`). -/
def quadOK (s0 s1 s2 : ℕ) : Bool :=
  !(((s0 + 6 * s2) % 7 == 0 || (s0 + s2) % 7 == 0) &&
    ((s0 + 6 * s1) % 7 == 0 || (s0 + 6 * s1 + 2 * s2) % 7 == 0))

/-- Every support is a nonzero constant, linear, or quadratic with nonzero discriminant and the
norm obstruction. -/
def simpleChk : Bool :=
  [0, 1].all fun z => dirsB.all fun η =>
    let S := (suppOf z η).1.2.2
    (S == [S.getD 0 0] && S.getD 0 0 % 7 != 0) ||
      (S == [S.getD 0 0, S.getD 1 0] && S.getD 1 0 % 7 != 0) ||
      (S == [S.getD 0 0, S.getD 1 0, S.getD 2 0] &&
        (S.getD 1 0 * S.getD 1 0 + 3 * (S.getD 0 0 * S.getD 2 0)) % 7 != 0 &&
        quadOK (S.getD 0 0) (S.getD 1 0) (S.getD 2 0))

theorem simpleChk_ok : simpleChk = true := by
  native_decide

end BP

end NahmDR

noncomputable section

namespace NahmDR.BP

section Fdev

variable {R : Type*} [CommRing R] [CharP R 7]

/-- The derivative of a list of coefficients modulo `7`, evaluated at `x`. -/
def fdev : List ℕ → R → R
  | [], _ => 0
  | _ :: p, x => fev p x + x * fdev p x

theorem fdev_nil (x : R) : fdev [] x = 0 := rfl

theorem fdev_cons (a : ℕ) (p : List ℕ) (x : R) : fdev (a :: p) x = fev p x + x * fdev p x := rfl

theorem fdev_replicate0 (x : R) : ∀ k : ℕ, fdev (List.replicate k 0) x = 0
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, fdev_cons, fev_replicate0, fdev_replicate0 x k]
    ring

theorem fdev_append0 (x : R) (k : ℕ) :
    ∀ A : List ℕ, fdev (A ++ List.replicate k 0) x = fdev A x
  | [] => by
    show fdev (List.replicate k 0) x = fdev [] x
    rw [fdev_replicate0, fdev_nil]
  | a :: A => by
    rw [List.cons_append, fdev_cons, fdev_cons, fdev_append0 x k A, fev_append, fev_replicate0,
      mul_zero, add_zero]

theorem fdev_fnorm (p : List ℕ) (x : R) : fdev (fnorm p) x = fdev p x := by
  obtain ⟨k, hk⟩ := fnorm_spec p
  calc fdev (fnorm p) x = fdev (fnorm p ++ List.replicate k 0) x := (fdev_append0 x k _).symm
    _ = fdev p x := by rw [← hk]

theorem fdev_faddAux (x : R) : ∀ p q : List ℕ, fdev (faddAux p q) x = fdev p x + fdev q x
  | [], q => by
    cases q <;> simp [faddAux, fdev_nil]
  | a :: p, [] => by
    show fdev (a :: p) x = fdev (a :: p) x + fdev [] x
    rw [fdev_nil, add_zero]
  | a :: p, b :: q => by
    show fdev (((a + b) % 7) :: faddAux p q) x = _
    rw [fdev_cons, fdev_cons, fdev_cons, fev_faddAux, fdev_faddAux x p q]
    ring

theorem fdev_fadd (p q : List ℕ) (x : R) : fdev (fadd p q) x = fdev p x + fdev q x := by
  rw [fadd, fdev_fnorm, fdev_faddAux]

theorem fdev_map_scale (c : ℕ) (x : R) :
    ∀ p : List ℕ, fdev (p.map fun a => (c * a) % 7) x = (c : R) * fdev p x
  | [] => by
    show fdev [] x = (c : R) * fdev [] x
    rw [fdev_nil, mul_zero]
  | a :: p => by
    rw [List.map_cons, fdev_cons, fdev_cons, fev_map_scale, fdev_map_scale c x p]
    ring

theorem fdev_fscale (c : ℕ) (p : List ℕ) (x : R) : fdev (fscale c p) x = (c : R) * fdev p x := by
  rw [fscale, fdev_fnorm, fdev_map_scale]

theorem fdev_fneg (x : R) : ∀ p : List ℕ, fdev (fneg p) x = -fdev p x
  | [] => by
    show fdev [] x = -fdev [] x
    rw [fdev_nil, neg_zero]
  | a :: p => by
    have ih := fdev_fneg x p
    have e := fev_fneg x p
    unfold fneg at ih e ⊢
    rw [List.map_cons, fdev_cons, fdev_cons, ih, e]
    ring

theorem fdev_fsub (p q : List ℕ) (x : R) : fdev (fsub p q) x = fdev p x - fdev q x := by
  rw [fsub, fdev_fadd, fdev_fneg]
  ring

/-- The product rule. -/
theorem fdev_fmul (x : R) :
    ∀ p q : List ℕ, fdev (fmul p q) x = fdev p x * fev q x + fev p x * fdev q x
  | [], q => by
    show fdev [] x = fdev [] x * fev q x + fev [] x * fdev q x
    rw [fdev_nil, fev_nil]
    ring
  | a :: p, q => by
    show fdev (fadd (fscale a q) (fnorm (0 :: fmul p q))) x = _
    rw [fdev_fadd, fdev_fscale, fdev_fnorm, fdev_cons, fev_fmul, fdev_fmul x p q, fdev_cons,
      fev_cons]
    ring

theorem fdev_combo_zero (x : R) : ∀ (c W : List (List ℕ)),
    (∀ w ∈ W, fev w x = 0 ∧ fdev w x = 0) → fdev (combo c W) x = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => by unfold combo; simp [fdev_nil]
  | a :: c, w :: W, h => by
    have ih := fdev_combo_zero x c W fun v hv => h v (List.mem_cons_of_mem _ hv)
    unfold combo at ih ⊢
    rw [List.zipWith_cons_cons, List.foldr_cons, fdev_fadd, fdev_fmul, ih, (h w (by simp)).1,
      (h w (by simp)).2]
    ring

/-! ### Multiplication by a power of `x` -/

/-- The coefficient of `P(x)` in the derivative of `xᵉ P(x)`. -/
def cE (x : R) : ℕ → R
  | 0 => 0
  | e + 1 => x ^ e + x * cE x e

theorem fev_sh (x : R) (e : ℕ) (P : List ℕ) :
    fev (List.replicate e 0 ++ P) x = x ^ e * fev P x := by
  rw [fev_append, fev_replicate0, List.length_replicate, zero_add]

theorem fdev_sh (x : R) (P : List ℕ) :
    ∀ e : ℕ, fdev (List.replicate e 0 ++ P) x = cE x e * fev P x + x ^ e * fdev P x
  | 0 => by
    show fdev P x = (0 : R) * fev P x + x ^ 0 * fdev P x
    ring
  | e + 1 => by
    rw [List.replicate_succ, List.cons_append, fdev_cons, fev_sh, fdev_sh x P e]
    show _ = (x ^ e + x * cE x e) * fev P x + x ^ (e + 1) * fdev P x
    ring

theorem fdev_rowL (z i η0 η1 η2 η3 : ℕ) (x : R) :
    fdev (rowL z i [η0, η1, η2, η3]) x =
      (η0 : R) * fdev (toF (shiftZ z) (litLa z i)) x +
        (η1 : R) * fdev (toF (shiftZ z) (litLb z i)) x +
        ((η2 : R) * fdev (toF (shiftZ z) (litLR z i)) x +
          (η3 : R) * fdev (toF (shiftZ z) (litK z i)) x) := by
  show fdev (fadd (fadd (fscale η0 (toF (shiftZ z) (litLa z i)))
      (fscale η1 (toF (shiftZ z) (litLb z i))))
    (fadd (fscale η2 (toF (shiftZ z) (litLR z i))) (fscale η3 (toF (shiftZ z) (litK z i))))) x = _
  rw [fdev_fadd, fdev_fadd, fdev_fadd, fdev_fscale, fdev_fscale, fdev_fscale, fdev_fscale]

end Fdev

/-! ## Simple roots, and the Jacobian -/

section Jac

variable {R : Type*} [CommRing R] [IsDomain R] [CharP R 7]

theorem cast_ne_zero_of {n : ℕ} (h : ¬ n % 7 = 0) : (n : R) ≠ 0 := by
  intro h0
  rw [CharP.cast_eq_zero_iff R 7] at h0
  exact h (Nat.mod_eq_zero_of_dvd h0)

/-- **A root of a support is simple.** -/
theorem simple_root {z : ℕ} (hz : z = 0 ∨ z = 1) {η : List ℕ} (hη : η ∈ dirsB) {x : R}
    (hS : fev (suppOf z η).1.2.2 x = 0) : fdev (suppOf z η).1.2.2 x ≠ 0 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp simpleChk_ok z
    (by rcases hz with rfl | rfl <;> simp)) η hη
  dsimp only at h
  generalize (suppOf z η).1.2.2 = S at h hS ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  have h7 : (7 : R) = 0 := seven_eq_zero
  rcases h with (⟨e, h0⟩ | ⟨e, h1⟩) | ⟨⟨e, hd⟩, -⟩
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
theorem census_deriv {z : ℕ} (hz : z = 0 ∨ z = 1) {η : List ℕ} (hη : η ∈ dirsB) {x : R}
    (hx0 : x ≠ 0) (hx1 : 1 + x ≠ 0) (hW : ∀ W ∈ wedges z η, fev W x = 0 ∧ fdev W x = 0) :
    fdev (suppOf z η).1.2.2 x = 0 := by
  have hc := censusChk_ok
  unfold censusChk at hc
  simp only [Bool.and_eq_true] at hc
  have hz' := List.all_eq_true.mp hc.2 z (by rcases hz with rfl | rfl <;> simp)
  simp only [Bool.and_eq_true] at hz'
  have hok := List.all_eq_true.mp hz'.1.2 η hη
  unfold suppOf at hok ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  dsimp only
  obtain ⟨⟨⟨h1, -⟩, h3⟩, -⟩ := hok
  -- the support vanishes at `x` (as in `census_root`)
  have f1 := congrArg (fun p => fev p x) h1
  have f3 := congrArg (fun p => fev p x) h3
  simp only [fev_fnorm, fev_fmul, fev_xpow, fev_fpowX1] at f1 f3
  rw [fev_combo_zero x _ _ fun W hWm => (hW W hWm).1] at f1
  rw [← f1] at f3
  have hS := (mul_eq_zero.mp ((mul_eq_zero.mp f3).resolve_left
    fun h => hx0 (pow_eq_zero_iff'.mp h).1)).resolve_left fun h => hx1 (pow_eq_zero_iff'.mp h).1
  -- and so does its derivative
  have e1 := congrArg (fun p => fdev p x) h1
  have e3 := congrArg (fun p => fdev p x) h3
  simp only [fdev_fnorm, fdev_fmul, fev_fmul, fev_xpow, fev_fpowX1] at e1 e3
  rw [fdev_combo_zero x _ _ hW] at e1
  rw [← e1, hS] at e3
  simp only [mul_zero, zero_add, add_zero, zero_mul] at e3
  rcases mul_eq_zero.mp e3 with h | h
  · exact absurd (pow_eq_zero_iff'.mp h).1 hx0
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd (pow_eq_zero_iff'.mp h').1 hx1
    · exact h'

/-- **The Jacobian.** The reduced rows `n̄ᵢ w + L̄ᵢ = 0` and the relations
`n̄₀ jₖ = n̄ₖ j₀`, `jᵢ = w n̄ᵢ' + L̄ᵢ'`, are contradictory at `x ≠ 0, −1`: they would make all the
wedges vanish to second order at `x`, a simple root of the support. -/
theorem jac_zero {z : ℕ} (hz : z = 0 ∨ z = 1) {η : List ℕ} (hη : η ∈ dirsB) {x w : R}
    (hx0 : x ≠ 0) (hx1 : 1 + x ≠ 0)
    (hrow : ∀ i, i < 4 → fev (colN z i) x * w + fev (rowL z i η) x = 0)
    (hjac : ∀ k, k < 4 → fev (colN z 0) x * (w * fdev (colN z k) x + fdev (rowL z k η) x) =
      fev (colN z k) x * (w * fdev (colN z 0) x + fdev (rowL z 0 η) x)) : False := by
  have hn0 := colN0_ne hz hx0 hx1
  have hWz := wedges_zero hrow
  have hS := census_root hz hη hx0 hx1 hWz
  refine simple_root hz hη hS (census_deriv hz hη hx0 hx1 fun W hW => ⟨hWz W hW, ?_⟩)
  unfold wedges at hW
  obtain ⟨ij, hij, rfl⟩ := List.mem_map.mp hW
  have hp : ∀ ij ∈ pairsB, ij.1 < 4 ∧ ij.2 < 4 := by decide
  obtain ⟨hi, hk⟩ := hp ij hij
  show fdev (fsub (fmul (colN z ij.1) (rowL z ij.2 η)) (fmul (colN z ij.2) (rowL z ij.1 η))) x = 0
  rw [fdev_fsub, fdev_fmul, fdev_fmul]
  have key : fev (colN z 0) x * (fdev (colN z ij.1) x * fev (rowL z ij.2 η) x +
      fev (colN z ij.1) x * fdev (rowL z ij.2 η) x -
      (fdev (colN z ij.2) x * fev (rowL z ij.1 η) x +
        fev (colN z ij.2) x * fdev (rowL z ij.1 η) x)) = 0 := by
    linear_combination (fev (colN z 0) x * fdev (colN z ij.1) x) * hrow ij.2 hk -
      (fev (colN z 0) x * fdev (colN z ij.2) x) * hrow ij.1 hi +
      fev (colN z ij.1) x * hjac ij.2 hk - fev (colN z ij.2) x * hjac ij.1 hi
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hn0
  · exact h

end Jac

end NahmDR.BP
