import NahmDR.Div14
import NahmDR.D24Field

/-!
# `D`, `Ψ₁`, `Ψ₂` as polynomials in `ℚ[X, Y]`, and Lemma 4.23 for `j = 2`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4. For rational `a, b, d, B, C` the numerators `Ψⱼ = D^{3j} λⱼ` are polynomials in `X, Y`
with rational coefficients. `Div14.lean` computes `D`, `R₁ = Ψ₁`, `Ψ₂` and the cofactors
`A_G, J₂` of Lemma 4.23 for `j = 2` as polynomials in seven variables (numbered `30, …, 36` for
`a, b, d, B, C, X, Y`), and checks the identity `Ψ₂ = 36/5 R₁² + D R₁ A_G + D² J₂` in one compiled
run. This file evaluates them at `a, b, d, B, C ∈ ℚ`, `X ↦ X 0`, `Y ↦ X 1`:

* `Dxy`, `R1xy`, `Psi2xy`, `AGxy`, `J2xy ∈ ℚ[X, Y]`;
* at a real point `(X₀, Y₀)` they take the values `D`, `Ψ₁`, `Ψ₂` of the frozen definitions
  (`aeval_Dxy`, `aeval_R1xy`, `aeval_Psi2xy`);
* `Psi2xy = C (36/5) R1xy² + Dxy R1xy AGxy + Dxy² J2xy` in `ℚ[X, Y]` (`Psi2xy_div`, Lemma 4.23
  for `j = 2`);
* degree bounds in `X` and in `Y`: `1` for `Dxy`, `3` for `R1xy`, `2` for `AGxy`, `4` for `J2xy`
  (`deg_Dxy`, …), read off from the exponents of the seven-variable polynomials (`wdeg`, one
  compiled check for each polynomial).
-/

noncomputable section

namespace NahmDR.D24

open MvPolynomial

/-! ## Evaluation commutes with algebra maps -/

section General

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

theorem evalMonAux_algHom (φ : R →ₐ[ℚ] S) (v : ℕ → R) (i : ℕ) (m : Mon) :
    φ (QPoly.evalMonAux v i m) = QPoly.evalMonAux (φ ∘ v) i m := by
  induction m generalizing i with
  | nil => simp only [QPoly.evalMonAux, map_one]
  | cons e m ih => simp only [QPoly.evalMonAux, map_mul, map_pow, ih, Function.comp_apply]

theorem eval_algHom (φ : R →ₐ[ℚ] S) (v : ℕ → R) (p : QPoly) :
    φ (QPoly.eval v p) = QPoly.eval (φ ∘ v) p := by
  induction p with
  | nil => simp only [QPoly.eval_nil, map_zero]
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    simp only [QPoly.eval_cons, map_add, map_mul, AlgHom.commutes, ih, QPoly.evalMon,
      evalMonAux_algHom]

end General

/-! ## Degrees of an evaluation in `ℚ[X, Y]` -/

/-- The weighted degree `∑ eᵢ wᵢ` of a monomial whose first exponent belongs to variable `i`. -/
def wmonAux (w : ℕ → ℕ) : ℕ → Mon → ℕ
  | _, [] => 0
  | i, e :: m => e * w i + wmonAux w (i + 1) m

/-- The largest weighted degree of a term. -/
def wdeg (w : ℕ → ℕ) (q : QPoly) : ℕ := q.foldr (fun t a => max (wmonAux w 0 t.1) a) 0

theorem degreeOf_evalMonAux_le (j : Fin 2) (v : ℕ → MvPolynomial (Fin 2) ℚ) (w : ℕ → ℕ)
    (hv : ∀ i, degreeOf j (v i) ≤ w i) (i : ℕ) (m : Mon) :
    degreeOf j (QPoly.evalMonAux v i m) ≤ wmonAux w i m := by
  induction m generalizing i with
  | nil =>
    have h1 : degreeOf j (1 : MvPolynomial (Fin 2) ℚ) = 0 := by rw [← C_1, degreeOf_C]
    simp only [QPoly.evalMonAux, wmonAux, h1, le_refl]
  | cons e m ih =>
    simp only [QPoly.evalMonAux, wmonAux]
    exact le_trans (degreeOf_mul_le j _ _)
      (Nat.add_le_add (le_trans (degreeOf_pow_le j _ e) (Nat.mul_le_mul le_rfl (hv i)))
        (ih (i + 1)))

theorem degreeOf_eval_le (j : Fin 2) (v : ℕ → MvPolynomial (Fin 2) ℚ) (w : ℕ → ℕ)
    (hv : ∀ i, degreeOf j (v i) ≤ w i) (q : QPoly) :
    degreeOf j (QPoly.eval v q) ≤ wdeg w q := by
  induction q with
  | nil => simp only [QPoly.eval_nil, degreeOf_zero, Nat.zero_le]
  | cons t q ih =>
    obtain ⟨m, c⟩ := t
    have e : wdeg w ((m, c) :: q) = max (wmonAux w 0 m) (wdeg w q) := rfl
    rw [QPoly.eval_cons, e, MvPolynomial.algebraMap_eq]
    refine le_trans (degreeOf_add_le j _ _) (max_le_max ?_ ih)
    exact le_trans (degreeOf_C_mul_le _ j c) (degreeOf_evalMonAux_le j v w hv 0 m)

/-! ## The point -/

/-- The variables `30, …, 36` of `Div14` take the values `a, b, d, B, C ∈ ℚ` (constants), `X 0`
and `X 1`; the other variables take the value `0`. -/
def vXY (a b d B C : ℚ) (i : ℕ) : MvPolynomial (Fin 2) ℚ :=
  if i = 30 then MvPolynomial.C a else if i = 31 then MvPolynomial.C b else
    if i = 32 then MvPolynomial.C d else if i = 33 then MvPolynomial.C B else
      if i = 34 then MvPolynomial.C C else if i = 35 then X 0 else if i = 36 then X 1 else 0

theorem aeval_comp_vXY (a b d B C : ℚ) (X₀ Y₀ : ℝ) :
    (aeval ![X₀, Y₀] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℝ) ∘ vXY a b d B C =
      Div14.pt (a : ℝ) b d B C X₀ Y₀ := by
  funext i
  simp only [Function.comp_apply, vXY, Div14.pt]
  split_ifs <;> simp

theorem aeval_eval_vXY (a b d B C : ℚ) (X₀ Y₀ : ℝ) (q : QPoly) :
    aeval ![X₀, Y₀] (QPoly.eval (vXY a b d B C) q) =
      QPoly.eval (Div14.pt (a : ℝ) b d B C X₀ Y₀) q := by
  rw [eval_algHom, aeval_comp_vXY]

/-! ## `D`, `Ψ₁`, `Ψ₂`, `A_G`, `J₂` in `ℚ[X, Y]` -/

/-- `D = (a + X)(d + Y) - b²`. -/
def Dxy (a b d B C : ℚ) : MvPolynomial (Fin 2) ℚ := QPoly.eval (vXY a b d B C) Div14.Dq

/-- `R₁ = Ψ₁`. -/
def R1xy (a b d B C : ℚ) : MvPolynomial (Fin 2) ℚ := QPoly.eval (vXY a b d B C) Div14.R1

/-- `Ψ₂`. -/
def Psi2xy (a b d B C : ℚ) : MvPolynomial (Fin 2) ℚ := QPoly.eval (vXY a b d B C) Div14.S2

/-- `A_G = c_{2,1}`. -/
def AGxy (a b d B C : ℚ) : MvPolynomial (Fin 2) ℚ := QPoly.eval (vXY a b d B C) Div14.AG

/-- `J₂ = c_{2,0}`. -/
def J2xy (a b d B C : ℚ) : MvPolynomial (Fin 2) ℚ := QPoly.eval (vXY a b d B C) Div14.J2

variable (a b d B C : ℚ) (X₀ Y₀ : ℝ)

theorem aeval_Dxy : aeval ![X₀, Y₀] (Dxy a b d B C) = hessDet (a : ℝ) b d X₀ Y₀ := by
  rw [Dxy, aeval_eval_vXY]
  exact Div14.eval_Dq _ _ _ _ _ _ _

theorem aeval_R1xy (hD : hessDet (a : ℝ) b d X₀ Y₀ ≠ 0) :
    aeval ![X₀, Y₀] (R1xy a b d B C) = Psi (a : ℝ) b d B C X₀ Y₀ 1 := by
  rw [R1xy, aeval_eval_vXY]
  exact (Div14.psi_one _ _ _ _ _ _ _ hD).symm

theorem aeval_Psi2xy (hD : hessDet (a : ℝ) b d X₀ Y₀ ≠ 0) :
    aeval ![X₀, Y₀] (Psi2xy a b d B C) = Psi (a : ℝ) b d B C X₀ Y₀ 2 := by
  rw [Psi2xy, aeval_eval_vXY]
  exact (Div14.psi_two _ _ _ _ _ _ _ hD).symm

/-- **Lemma 4.23 for `j = 2`**, as an identity in `ℚ[X, Y]`. -/
theorem Psi2xy_div : Psi2xy a b d B C = MvPolynomial.C (36 / 5 : ℚ) * R1xy a b d B C ^ 2 +
    Dxy a b d B C * R1xy a b d B C * AGxy a b d B C + Dxy a b d B C ^ 2 * J2xy a b d B C := by
  have h0 : Univ.normalize (Div14.padM 37 (QPoly.sub Div14.S2 Div14.rhs2)) = [] :=
    List.isEmpty_iff.mp Div14.divChk_ok
  have e := Univ.eval_normalize (vXY a b d B C) (Div14.padM 37 (QPoly.sub Div14.S2 Div14.rhs2))
  rw [h0, QPoly.eval_nil, Div14.eval_padM, QPoly.eval_sub] at e
  have e36 : algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (36 / 5) = MvPolynomial.C (36 / 5 : ℚ) := by
    rw [MvPolynomial.algebraMap_eq]
  simp only [Div14.rhs2, QPoly.eval_add, QPoly.eval_smul, QPoly.eval_mul, e36] at e
  rw [Psi2xy, R1xy, Dxy, AGxy, J2xy]
  linear_combination -e

/-! ## Degree bounds -/

/-- Weight for the degree in `X` (variable `35`). -/
def wtX (i : ℕ) : ℕ := if i = 35 then 1 else 0

/-- Weight for the degree in `Y` (variable `36`). -/
def wtY (i : ℕ) : ℕ := if i = 36 then 1 else 0

theorem degX_vXY (i : ℕ) : degreeOf 0 (vXY a b d B C i) ≤ wtX i := by
  have h0 : degreeOf (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℚ) = 1 := by
    rw [degreeOf_X, if_pos rfl]
  have h1 : degreeOf (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
    rw [degreeOf_X, if_neg (show (0 : Fin 2) ≠ 1 by decide)]
  unfold vXY wtX
  split_ifs <;> simp only [degreeOf_C, degreeOf_zero, h0, h1, le_refl, Nat.zero_le]

theorem degY_vXY (i : ℕ) : degreeOf 1 (vXY a b d B C i) ≤ wtY i := by
  have h0 : degreeOf (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℚ) = 0 := by
    rw [degreeOf_X, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  have h1 : degreeOf (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) ℚ) = 1 := by
    rw [degreeOf_X, if_pos rfl]
  unfold vXY wtY
  split_ifs <;> simp only [degreeOf_C, degreeOf_zero, h0, h1, le_refl, Nat.zero_le]

theorem wdeg_Dq : wdeg wtX Div14.Dq ≤ 1 ∧ wdeg wtY Div14.Dq ≤ 1 := by native_decide

theorem wdeg_R1 : wdeg wtX Div14.R1 ≤ 3 ∧ wdeg wtY Div14.R1 ≤ 3 := by native_decide

theorem wdeg_AG : wdeg wtX Div14.AG ≤ 2 ∧ wdeg wtY Div14.AG ≤ 2 := by native_decide

theorem wdeg_J2 : wdeg wtX Div14.J2 ≤ 4 ∧ wdeg wtY Div14.J2 ≤ 4 := by native_decide

theorem deg_Dxy : degreeOf 0 (Dxy a b d B C) ≤ 1 ∧ degreeOf 1 (Dxy a b d B C) ≤ 1 :=
  ⟨(degreeOf_eval_le 0 _ wtX (degX_vXY a b d B C) _).trans wdeg_Dq.1,
    (degreeOf_eval_le 1 _ wtY (degY_vXY a b d B C) _).trans wdeg_Dq.2⟩

theorem deg_R1xy : degreeOf 0 (R1xy a b d B C) ≤ 3 ∧ degreeOf 1 (R1xy a b d B C) ≤ 3 :=
  ⟨(degreeOf_eval_le 0 _ wtX (degX_vXY a b d B C) _).trans wdeg_R1.1,
    (degreeOf_eval_le 1 _ wtY (degY_vXY a b d B C) _).trans wdeg_R1.2⟩

theorem deg_AGxy : degreeOf 0 (AGxy a b d B C) ≤ 2 ∧ degreeOf 1 (AGxy a b d B C) ≤ 2 :=
  ⟨(degreeOf_eval_le 0 _ wtX (degX_vXY a b d B C) _).trans wdeg_AG.1,
    (degreeOf_eval_le 1 _ wtY (degY_vXY a b d B C) _).trans wdeg_AG.2⟩

theorem deg_J2xy : degreeOf 0 (J2xy a b d B C) ≤ 4 ∧ degreeOf 1 (J2xy a b d B C) ≤ 4 :=
  ⟨(degreeOf_eval_le 0 _ wtX (degX_vXY a b d B C) _).trans wdeg_J2.1,
    (degreeOf_eval_le 1 _ wtY (degY_vXY a b d B C) _).trans wdeg_J2.2⟩

end NahmDR.D24
