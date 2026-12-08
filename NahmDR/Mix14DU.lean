import NahmDR.Mix14Defs
import NahmDR.Brg14Qb
import NahmDR.Eis14
import NahmDR.Lem162
import NahmDR.Div14
import NahmDR.Wt22
import NahmDR.CalcCorrect

/-!
# The mixed repeated-centre fibres: the determinant-unit point (Lemma 14.14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.9,
Lemma 14.14: at a determinant-unit point the solution of the Nahm equations modulo `49` is the
census lift, and the coefficient equations `Ψ₂ = Ψ₃ = Ψ₄ = 0` modulo `49` at that lift are
conditions on the second digits of `a, b, d, B, C` only.

* `du_close`: let the lift `X' = Xr + Xi θO`, `Y' = Yr + Yi θO` (`θO² = −h₀ − h₁θO`) pass the
  census `duOK`: the principal units `z⁴⁸ − 1` of `x' = X'/(1 + X')`, `y'`, `1 − x'`, `1 − y'` are
  divisible by `7` and satisfy the two linear relations of the Nahm equations modulo `49`. Then
  a solution `(x, y)` with a unit Hessian determinant whose chart coordinates have the residues
  of `X', Y'` has `X ≡ X'`, `Y ≡ Y'` modulo `49`. (The defects `η` of `x'^α y'^β = (1 + η)(1 − x')^m`
  have `48η ≡ 0` modulo `49` by `Eis14.eta_lin`, so `Lem162.approx_close` applies.)
* `du_sys`: if moreover `Ψ₂ = Ψ₃ = Ψ₄ = 0` there, both coordinates of the census values `VjL`
  (the universal `BP.psiLit j` at `(a, b, d, B, C, X', Y')` in `L5[θ]`) vanish at the second digit
  vector of the parameters. Evaluating `L5[θ]` at a digit vector and `θ ↦ θO` is a ring
  homomorphism to `O7/49` (`ψL`), so the census value is the residue of `Ψⱼ(X, Y) = 0`; the norm
  form (`nfOK`) turns `u + vθO ≡ 0` modulo `49` into `49 ∣ u, v`.
-/

namespace NahmDR.Mix14

/-- The coefficients of the universal `Ψ₁, …, Ψ₄` are `7`-integral. -/
def intPsiOK : Bool :=
  [1, 2, 3, 4].all fun j => (BP.psiLit j).all fun t => decide (Nat.Coprime 7 t.2.den)

theorem intPsiOK_ok : intPsiOK = true := by native_decide

end NahmDR.Mix14

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra NahmDR.Mod14
  NahmDR.Cen14Q NahmDR.Brg14 NahmDR.Brg14Q NahmDR.JetL

namespace NahmDR.Mix14

theorem int_psiLit {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) : Integral (BP.psiLit j) := by
  intro t ht
  have h1 := List.all_eq_true.mp intPsiOK_ok j hj
  exact of_decide_eq_true (List.all_eq_true.mp h1 t ht)

/-! ## Homomorphisms out of `L5[θ]` -/

section QFunL

variable {k : ℕ} {n t : L5} (φ : L5 →+* Rk k) (θk : Rk k)

/-- The value `φ(x) + φ(y)θₖ` of `x + yθ`. -/
def qfunL (z : QL n t) : Rk k := φ z.re + φ z.im * θk

theorem qfunL_one : qfunL φ θk (1 : QL n t) = 1 := by
  unfold qfunL
  rw [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_one, map_zero, zero_mul, add_zero]

theorem qfunL_zero : qfunL φ θk (0 : QL n t) = 0 := by
  unfold qfunL
  rw [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, map_zero, zero_mul, add_zero]

theorem qfunL_add (z w : QL n t) : qfunL φ θk (z + w) = qfunL φ θk z + qfunL φ θk w := by
  unfold qfunL
  rw [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add, map_add]
  ring

theorem qfunL_mul (hθ : θk * θk = φ n + φ t * θk) (z w : QL n t) :
    qfunL φ θk (z * w) = qfunL φ θk z * qfunL φ θk w := by
  unfold qfunL
  rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  simp only [map_add, map_mul]
  linear_combination (-(φ z.im * φ w.im)) * hθ

end QFunL

/-- `L5[θ] → Rₖ` from `φ : L5 → Rₖ` and a root `θₖ` of `θ² = n + tθ`. -/
def qhomL {k : ℕ} {n t : L5} (φ : L5 →+* Rk k) (θk : Rk k) (hθ : θk * θk = φ n + φ t * θk) :
    QHom (QL n t) k where
  toFun := qfunL φ θk
  map_one' := qfunL_one φ θk
  map_mul' := qfunL_mul φ θk hθ
  map_zero' := qfunL_zero φ θk
  map_add' := qfunL_add φ θk

/-! ## The evaluation at a digit vector and a root -/

/-- Evaluation of a jet at a digit vector, modulo `49`. -/
def φL (u0 u1 u2 u3 u4 : Z49) : L5 →+* Rk 2 := (ιk 2).comp (L5.ev u0 u1 u2 u3 u4)

theorem φL_apply (u0 u1 u2 u3 u4 : Z49) (x : L5) :
    φL u0 u1 u2 u3 u4 x = ιk 2 (L5.evF u0 u1 u2 u3 u4 x) := rfl

theorem φL_const (u0 u1 u2 u3 u4 b : Z49) : φL u0 u1 u2 u3 u4 (L5.const b) = ιk 2 b := by
  rw [φL_apply, L5.evF_const]

theorem hθL (M : MixE) (u0 u1 u2 u3 u4 : Z49) {θO : O7}
    (hθ : θO * θO = -(M.h0 : O7) - (M.h1 : O7) * θO) :
    πk 2 θO * πk 2 θO = φL u0 u1 u2 u3 u4 (nM M) + φL u0 u1 u2 u3 u4 (tM M) * πk 2 θO := by
  have e1 : φL u0 u1 u2 u3 u4 (nM M) = -πk 2 (M.h0 : O7) := by
    rw [nM, φL_const, map_neg, ιk_natCast]
  have e2 : φL u0 u1 u2 u3 u4 (tM M) = -πk 2 (M.h1 : O7) := by
    rw [tM, φL_const, map_neg, ιk_natCast]
  rw [e1, e2, ← map_mul, hθ, map_sub, map_neg, map_mul]
  ring

/-- **The evaluation** `L5[θ] → O7/49` at a digit vector, `θ ↦ θO`. -/
def ψL (M : MixE) (u0 u1 u2 u3 u4 : Z49) (θO : O7)
    (hθ : θO * θO = -(M.h0 : O7) - (M.h1 : O7) * θO) : QHom (QM M) 2 :=
  qhomL (φL u0 u1 u2 u3 u4) (πk 2 θO) (hθL M u0 u1 u2 u3 u4 hθ)

/-! ## The census facts and digits -/

theorem invOKL_spec {n t : L5} {z : QL n t} (h : invOKL z = true) : z * qinvL z = 1 := by
  unfold invOKL at h
  exact beq_iff_eq.mp h

/-- **The checks of `duOK`.** -/
theorem duOK_spec (M : MixE) (h : duOK M = true) :
    nfOK (entQ M) = true ∧ invOKL (1 + XpL M) = true ∧ invOKL (1 + YpL M) = true ∧
    dv1L (uxL M) = true ∧ dv1L (uyL M) = true ∧ dv1L (u1xL M) = true ∧ dv1L (u1yL M) = true ∧
    dv2L (u1xL M - cqL (L5.const (M.a : Z49)) * uxL M - cqL (L5.const (M.b : Z49)) * uyL M) =
      true ∧
    dv2L (u1yL M - cqL (L5.const (M.b : Z49)) * uxL M - cqL (L5.const (M.d : Z49)) * uyL M) =
      true := by
  unfold duOK at h
  simp only [Bool.and_eq_true, and_assoc] at h
  exact h

/-- A `7`-integral rational modulo `49` from its residue and its second digit. -/
theorem qmod2_digits {q : ℚ} {a : ℕ} (hd : (qmod 2 q).val % 7 = a) :
    qmod 2 q = (a : Z49) + 7 * ((dig2 q : ℕ) : Z49) := by
  have e : (qmod 2 q).val = a + 7 * dig2 q := by
    unfold dig2
    omega
  rw [← ZMod.natCast_zmod_val (qmod 2 q), e, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- A `7`-integral rational is congruent to its residue modulo `7`. -/
theorem rat_close_digit {q : ℚ} (hq : Nat.Coprime 7 q.den) {a : ℕ}
    (hd : (qmod 2 q).val % 7 = a) : ‖(q : C7) - (a : C7)‖ ≤ 7⁻¹ := by
  have h1 : πk 2 (qO q hq) = πk 2 (((a + 7 * dig2 q : ℕ) : O7)) := by
    rw [πk_qO, ← ιk_natCast, qmod2_digits hd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have h2 := πk_eq.mp h1
  rw [coe_qO, Subring.coe_natCast] at h2
  have e : (q : C7) - (a : C7) = ((q : C7) - ((a + 7 * dig2 q : ℕ) : C7)) +
      ((7 * dig2 q : ℕ) : C7) := by
    push_cast
    ring
  rw [e]
  exact nle_add (h2.trans (by norm_num)) (norm_nat_dvd7 (dvd_mul_right 7 _))

/-- A value within `1/49` of a represented value is represented. -/
theorem close_R2g {A : Type*} [CommRing A] {ψ : A →+* Rk 2} {j : A} {c c' : C7}
    (h : R2g ψ j c) (hc : ‖c' - c‖ ≤ 7⁻¹ ^ 2) : R2g ψ j c' := by
  obtain ⟨z, hz, hπ⟩ := h
  have hle : ‖c'‖ ≤ 1 := by
    have e : c' = (c' - c) + (z : C7) := by
      rw [hz]
      ring
    rw [e]
    exact nle_add (hc.trans (by norm_num)) (mem_O7.mp z.2)
  refine ⟨⟨c', mem_O7.mpr hle⟩, rfl, ?_⟩
  rw [← hπ]
  apply πk_eq.mpr
  show ‖c' - (z : C7)‖ ≤ 7⁻¹ ^ 2
  rw [hz]
  exact hc

/-- Products in `L5[θ]` as the census writes them (`Brg14Qa.R2g_mulQ`). -/
theorem R2g_mulQL {n t : L5} {ψ : QHom (QL n t) 2} {j j' : QL n t} {c c' : C7}
    (h : R2g ψ j c) (h' : R2g ψ j' c') : R2g ψ (j * j') (c * c') :=
  h.mul h'

/-- `z⁴⁸` by squaring has the value `c⁴⁸` (`Brg14Qa.R2g_p48`). -/
theorem R2g_p48QL {n t : L5} {ψ : QHom (QL n t) 2} {z : QL n t} {c : C7} (h : R2g ψ z c) :
    R2g ψ (p48L z) (c ^ 48) := by
  have h3 := R2g_mulQL (R2g_mulQL h h) h
  have h6 := R2g_mulQL h3 h3
  have h12 := R2g_mulQL h6 h6
  have h24 := R2g_mulQL h12 h12
  have h48 := R2g_mulQL h24 h24
  exact h48.congr_val (by ring)

/-! ## The evaluation at the census values -/

section Psi

variable (M : MixE) (u0 u1 u2 u3 u4 : Z49) (θO : O7)
  (hθ : θO * θO = -(M.h0 : O7) - (M.h1 : O7) * θO)

theorem ψL_apply (z : QM M) :
    ψL M u0 u1 u2 u3 u4 θO hθ z =
      φL u0 u1 u2 u3 u4 z.re + φL u0 u1 u2 u3 u4 z.im * πk 2 θO := rfl

theorem ψL_apply' (z : QM M) :
    ψL M u0 u1 u2 u3 u4 θO hθ z = ιk 2 (L5.evF u0 u1 u2 u3 u4 z.re) +
      ιk 2 (L5.evF u0 u1 u2 u3 u4 z.im) * πk 2 θO := rfl

theorem ψL_cqL (x : L5) : ψL M u0 u1 u2 u3 u4 θO hθ (cqL x) = φL u0 u1 u2 u3 u4 x := by
  have e1 : (cqL x : QM M).re = x := rfl
  have e2 : (cqL x : QM M).im = 0 := rfl
  rw [ψL_apply, e1, e2, map_zero, zero_mul, add_zero]

theorem ψL_cconst (b : Z49) : ψL M u0 u1 u2 u3 u4 θO hθ (cqL (L5.const b)) = ιk 2 b := by
  rw [ψL_cqL, φL_const]

theorem ψL_thL : ψL M u0 u1 u2 u3 u4 θO hθ thL = πk 2 θO := by
  have e1 : (thL : QM M).re = 0 := rfl
  have e2 : (thL : QM M).im = 1 := rfl
  rw [ψL_apply, e1, e2, map_zero, map_one, zero_add, one_mul]

theorem ψL_qpowL (x : QM M) (e : ℕ) :
    ψL M u0 u1 u2 u3 u4 θO hθ (qpowL x e) = ψL M u0 u1 u2 u3 u4 θO hθ x ^ e := by
  induction e with
  | zero =>
    show ψL M u0 u1 u2 u3 u4 θO hθ 1 = ψL M u0 u1 u2 u3 u4 θO hθ x ^ 0
    rw [map_one, pow_zero]
  | succ e ih =>
    show ψL M u0 u1 u2 u3 u4 θO hθ (x * qpowL x e) = ψL M u0 u1 u2 u3 u4 θO hθ x ^ (e + 1)
    rw [map_mul, ih, pow_succ']

/-- **A monomial at the census values** represents the monomial at the values. -/
theorem ψL_evalMonL (v : ℕ → QM M) (w : ℕ → O7)
    (hvw : ∀ i, πk 2 (w i) = ψL M u0 u1 u2 u3 u4 θO hθ (v i)) :
    ∀ (m : Mon) (i : ℕ), ψL M u0 u1 u2 u3 u4 θO hθ (evalMonL v i m) = πk 2 (evalMonZ w i m) := by
  intro m
  induction m with
  | nil =>
    intro i
    show ψL M u0 u1 u2 u3 u4 θO hθ 1 = πk 2 1
    rw [map_one, map_one]
  | cons e es ih =>
    intro i
    by_cases he : e = 0
    · have h1 : evalMonL v i (e :: es) = evalMonL v (i + 1) es := by
        rw [evalMonL, if_pos he]
      have h2 : evalMonZ w i (e :: es) = evalMonZ w (i + 1) es := by
        rw [evalMonZ, he, pow_zero, one_mul]
      rw [h1, h2]
      exact ih (i + 1)
    · have h1 : evalMonL v i (e :: es) = qpowL (v i) e * evalMonL v (i + 1) es := by
        rw [evalMonL, if_neg he]
      have h2 : evalMonZ w i (e :: es) = w i ^ e * evalMonZ w (i + 1) es := by
        rw [evalMonZ]
      rw [h1, h2, map_mul, map_mul, map_pow, ψL_qpowL, hvw, ih]

/-- **A polynomial at the census values** represents the polynomial at the values. -/
theorem ψL_evalLA (v : ℕ → QM M) (w : ℕ → O7)
    (hvw : ∀ i, πk 2 (w i) = ψL M u0 u1 u2 u3 u4 θO hθ (v i)) :
    ∀ (P : QPoly) (acc : QM M) (accO : O7), Integral P →
      ψL M u0 u1 u2 u3 u4 θO hθ acc = πk 2 accO →
      ψL M u0 u1 u2 u3 u4 θO hθ (evalLA v acc P) = πk 2 (accO + evalO w P) := by
  intro P
  induction P with
  | nil =>
    intro acc accO _ h
    show ψL M u0 u1 u2 u3 u4 θO hθ acc = πk 2 (accO + 0)
    rw [add_zero, h]
  | cons tm p ih =>
    obtain ⟨m, c⟩ := tm
    intro acc accO hP h
    have hc : Nat.Coprime 7 c.den := hP (m, c) (List.mem_cons.mpr (Or.inl rfl))
    have hp : Integral p := fun t ht => hP t (List.mem_cons.mpr (Or.inr ht))
    show ψL M u0 u1 u2 u3 u4 θO hθ
        (evalLA v (acc + cqL (L5.const (qmod 2 c)) * evalMonL v 0 m) p) =
      πk 2 (accO + ((if h : Nat.Coprime 7 c.den then qO c h else 0) * evalMonZ w 0 m +
        evalO w p))
    rw [dif_pos hc]
    have hacc : ψL M u0 u1 u2 u3 u4 θO hθ (acc + cqL (L5.const (qmod 2 c)) * evalMonL v 0 m) =
        πk 2 (accO + qO c hc * evalMonZ w 0 m) := by
      rw [map_add, map_mul, h, ψL_cconst, ← πk_qO 2 c hc,
        ψL_evalMonL M u0 u1 u2 u3 u4 θO hθ v w hvw, map_add, map_mul]
    rw [ih _ _ hp hacc, add_assoc]

/-! ### Values modulo `49` -/

/-- The operations as the census writes them (the instance path of `QuadraticAlgebra`). -/
theorem R2g_oneC : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (1 : QM M) 1 := R2g.one

theorem R2g_addC {z w : QM M} {c c' : C7} (h : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) z c)
    (h' : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) w c') :
    R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (z + w) (c + c') := h.add h'

theorem R2g_subC {z w : QM M} {c c' : C7} (h : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) z c)
    (h' : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) w c') :
    R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (z - w) (c - c') := h.sub h'

theorem R2g_mulC {z w : QM M} {c c' : C7} (h : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) z c)
    (h' : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) w c') :
    R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (z * w) (c * c') := h.mul h'

theorem R2g_negC {z : QM M} {c : C7} (h : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) z c) :
    R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (-z) (-c) := h.neg

theorem R2g_zeroL : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) 0 0 :=
  ⟨0, ZeroMemClass.coe_zero _, by rw [map_zero, map_zero]⟩

theorem R2g_natL (k : ℕ) :
    R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (cqL (L5.const (k : Z49))) (k : C7) :=
  ⟨(k : O7), Subring.coe_natCast _ k, by rw [ψL_cconst, ιk_natCast]⟩

theorem R2g_intL (k : ℤ) :
    R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (cqL (L5.const (k : Z49))) (k : C7) :=
  ⟨(k : O7), Subring.coe_intCast _ k, by rw [ψL_cconst, ιk_intCast]⟩

theorem R2g_thL : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) thL (θO : C7) :=
  ⟨θO, rfl, (ψL_thL M u0 u1 u2 u3 u4 θO hθ).symm⟩

theorem R2g_cqL_mul {x y : L5} {c c' : C7} (h : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (cqL x) c)
    (h' : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (cqL y) c') :
    R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (cqL (x * y)) (c * c') := by
  obtain ⟨z, hz, hπ⟩ := h
  obtain ⟨z', hz', hπ'⟩ := h'
  refine ⟨z * z', by rw [MulMemClass.coe_mul, hz, hz'], ?_⟩
  rw [map_mul, hπ, hπ', ψL_cqL, ψL_cqL, ψL_cqL, map_mul]

theorem R2g_hornL {x : QM M} {c : C7} (h : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) x c)
    (l : List ℤ) : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (hornL x l) (Calc.hornerVal c l) := by
  induction l with
  | nil => exact R2g_zeroL M u0 u1 u2 u3 u4 θO hθ
  | cons c0 cs ih =>
    exact R2g_addC M u0 u1 u2 u3 u4 θO hθ (R2g_intL M u0 u1 u2 u3 u4 θO hθ c0)
      (R2g_mulC M u0 u1 u2 u3 u4 θO hθ h ih)

/-- `z⁴⁸` by squaring has the value `c⁴⁸`. -/
theorem R2g_p48L {z : QM M} {c : C7} (h : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) z c) :
    R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (p48L z) (c ^ 48) :=
  R2g_p48QL h

/-- **A parameter modulo `49`**: its jet at the digit vector of its second digit. -/
theorem ψL_par {q : ℚ} (hq : Nat.Coprime 7 q.den) {a : ℕ} (hd : (qmod 2 q).val % 7 = a)
    (i : ℕ) (hu : L5.evF u0 u1 u2 u3 u4 (L5.eps i) = 7 * ((dig2 q : ℕ) : Z49)) :
    R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (cqL (L5.const (a : Z49) + L5.eps i)) (q : C7) := by
  refine ⟨qO q hq, coe_qO q hq, ?_⟩
  rw [ψL_cqL, map_add, φL_const, φL_apply, hu, ← map_add, ← qmod2_digits hd, πk_qO]

/-! ### Divisibility of the census values -/

theorem evF_seven {x : L5} (h : x.c.val % 7 = 0) :
    ∃ w : Z49, L5.evF u0 u1 u2 u3 u4 x = 7 ^ 1 * w := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, x.c.val = 7 * q := ⟨x.c.val / 7, by omega⟩
  have e : x.c = 7 * (q : Z49) := by
    rw [← ZMod.natCast_zmod_val x.c, hq, Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨(q : Z49) + (x.l0 * u0 + x.l1 * u1 + x.l2 * u2 + x.l3 * u3 + x.l4 * u4), ?_⟩
  show x.c + 7 * (x.l0 * u0 + x.l1 * u1 + x.l2 * u2 + x.l3 * u3 + x.l4 * u4) = _
  rw [e]
  ring

theorem evF_of_zeroL {x : L5} (h : zeroL x = true) : L5.evF u0 u1 u2 u3 u4 x = 0 := by
  simp only [zeroL, Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  obtain ⟨hc, h0, h1, h2, h3, h4⟩ := h
  have k : ∀ y : Z49, y.val % 7 = 0 → 7 * y = 0 := by
    intro y hy
    obtain ⟨q, hq⟩ : ∃ q : ℕ, y.val = 7 * q := ⟨y.val / 7, by omega⟩
    rw [← ZMod.natCast_zmod_val y, hq, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc,
      show (7 : Z49) * 7 = 49 by norm_num, L5.h49, zero_mul]
  have e : L5.evF u0 u1 u2 u3 u4 x = x.c + (7 * x.l0) * u0 + (7 * x.l1) * u1 +
      (7 * x.l2) * u2 + (7 * x.l3) * u3 + (7 * x.l4) * u4 := by
    show x.c + 7 * (x.l0 * u0 + x.l1 * u1 + x.l2 * u2 + x.l3 * u3 + x.l4 * u4) = _
    ring
  rw [e, hc, k _ h0, k _ h1, k _ h2, k _ h3, k _ h4]
  ring

/-- `dv1L`: both coordinates divisible by `7` give a value of norm at most `1/7`. -/
theorem norm_dv1L {z : QM M} (hz : dv1L z = true) {x : O7}
    (hx : πk 2 x = ψL M u0 u1 u2 u3 u4 θO hθ z) : ‖(x : C7)‖ ≤ 7⁻¹ := by
  simp only [dv1L, Bool.and_eq_true, beq_iff_eq] at hz
  obtain ⟨wr, hwr⟩ := evF_seven u0 u1 u2 u3 u4 hz.1
  obtain ⟨wi, hwi⟩ := evF_seven u0 u1 u2 u3 u4 hz.2
  have key : πk 2 x = πk 2 (((7 ^ 1 : ℕ) : O7) *
      (((wr.val : ℕ) : O7) + ((wi.val : ℕ) : O7) * θO)) := by
    rw [hx, ψL_apply', hwr, hwi, ιk_M7, ιk_M7]
    simp only [map_mul, map_add]
    ring
  have h := norm_le_of_πk (by norm_num : 1 ≤ 2) key
  rwa [pow_one] at h

/-- `dv2L`: both coordinates zero at every digit vector give a value of norm at most `1/49`. -/
theorem norm_dv2L {z : QM M} (hz : dv2L z = true) {x : O7}
    (hx : πk 2 x = ψL M u0 u1 u2 u3 u4 θO hθ z) : ‖(x : C7)‖ ≤ 7⁻¹ ^ 2 := by
  simp only [dv2L, Bool.and_eq_true] at hz
  apply πk_eq_zero.mp
  rw [hx, ψL_apply', evF_of_zeroL u0 u1 u2 u3 u4 hz.1, evF_of_zeroL u0 u1 u2 u3 u4 hz.2,
    map_zero, zero_mul, add_zero]

/-- **Vanishing modulo `49`.** If the value is zero in `O7/49`, both coordinates vanish at the
digit vector (the norm form, `nfOK`). -/
theorem sysL_of_zero (hnf : nfOK (entQ M) = true) {z : QM M}
    (h : ψL M u0 u1 u2 u3 u4 θO hθ z = 0) : sysL u0 u1 u2 u3 u4 z = true := by
  have hθ' : θO * θO = -((entQ M).h0 : O7) - ((entQ M).h1 : O7) * θO := hθ
  obtain ⟨xr, hxr⟩ : ∃ n : ℕ, n = (L5.evF u0 u1 u2 u3 u4 z.re).val := ⟨_, rfl⟩
  obtain ⟨xi, hxi⟩ : ∃ n : ℕ, n = (L5.evF u0 u1 u2 u3 u4 z.im).val := ⟨_, rfl⟩
  have hxr49 : xr < 49 := by
    rw [hxr]
    simpa using ZMod.val_lt (L5.evF u0 u1 u2 u3 u4 z.re)
  have hxi49 : xi < 49 := by
    rw [hxi]
    simpa using ZMod.val_lt (L5.evF u0 u1 u2 u3 u4 z.im)
  rw [ψL_apply', ιk_val, ιk_val, ← hxr, ← hxi, ← map_mul, ← map_add] at h
  have hn : ‖(xr : C7) + (xi : C7) * (θO : C7)‖ ≤ 7⁻¹ ^ 2 := by
    have h2 := πk_eq_zero.mp h
    rwa [AddMemClass.coe_add, MulMemClass.coe_mul, Subring.coe_natCast,
      Subring.coe_natCast] at h2
  -- a pair with `‖a + bθO‖ < 1` is divisible by `7`
  have step : ∀ a b : ℕ, ‖(a : C7) + (b : C7) * (θO : C7)‖ < 1 → 7 ∣ a ∧ 7 ∣ b := by
    intro a b hab
    by_contra hne
    have h7 : ¬ ((7 : ℤ) ∣ (a : ℤ) ∧ (7 : ℤ) ∣ (b : ℤ)) := by
      rintro ⟨h1, h2⟩
      exact hne ⟨by omega, by omega⟩
    have h1 := norm_one_of_nf (entQ M) θO hθ' (nf_of_nfOK (entQ M) hnf h7)
    rw [Int.cast_natCast, Int.cast_natCast] at h1
    rw [h1] at hab
    exact lt_irrefl _ hab
  obtain ⟨⟨x1, hx1⟩, ⟨y1, hy1⟩⟩ := step xr xi (lt_of_le_of_lt hn (by norm_num))
  have hn1 : ‖(x1 : C7) + (y1 : C7) * (θO : C7)‖ < 1 := by
    have e : (xr : C7) + (xi : C7) * (θO : C7) = 7 * ((x1 : C7) + (y1 : C7) * (θO : C7)) := by
      rw [hx1, hy1]
      push_cast
      ring
    rw [e, norm_mul, C7.norm_seven] at hn
    by_contra hge
    push_neg at hge
    have h3 : (7⁻¹ : ℝ) * 1 ≤ 7⁻¹ * ‖(x1 : C7) + (y1 : C7) * (θO : C7)‖ :=
      mul_le_mul_of_nonneg_left hge (by norm_num)
    have h4 : (7⁻¹ : ℝ) ≤ 7⁻¹ ^ 2 := by linarith
    norm_num at h4
  obtain ⟨⟨x2, hx2⟩, ⟨y2, hy2⟩⟩ := step x1 y1 hn1
  have hr0 : xr = 0 := by omega
  have hi0 : xi = 0 := by omega
  rw [hxr] at hr0
  rw [hxi] at hi0
  simp only [sysL, (ZMod.val_eq_zero _).mp hr0, (ZMod.val_eq_zero _).mp hi0, beq_self_eq_true,
    Bool.and_self]

end Psi

/-! ## The determinant-unit point -/

/-- **The determinant-unit lift** (Lemma 14.14): a solution in the residue disc of a census lift
that passes `duOK` is within `1/49` of it. -/
theorem du_close (M : MixE) (hdu : duOK M = true) (θO : O7)
    (hθ : θO * θO = -(M.h0 : O7) - (M.h1 : O7) * θO)
    {aQ bQ dQ : ℚ} (ia : Nat.Coprime 7 aQ.den) (ib : Nat.Coprime 7 bQ.den)
    (idd : Nat.Coprime 7 dQ.den) (da : (qmod 2 aQ).val % 7 = M.a)
    (db : (qmod 2 bQ).val % 7 = M.b) (dd : (qmod 2 dQ).val % 7 = M.d)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (ha : (aQ : C7) * m = α)
    (hb : (bQ : C7) * m = β) (hd : (dQ : C7) * m = δ)
    {x y : C7} (nx : ‖x‖ = 1) (n1x : ‖1 - x‖ = 1) (ny : ‖y‖ = 1) (n1y : ‖1 - y‖ = 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hD : ‖hessDet (aQ : C7) bQ dQ (x / (1 - x)) (y / (1 - y))‖ = 1)
    (cX : ‖x / (1 - x) - ((M.Xr : C7) + (M.Xi : C7) * (θO : C7))‖ < 1)
    (cY : ‖y / (1 - y) - ((M.Yr : C7) + (M.Yi : C7) * (θO : C7))‖ < 1) :
    ‖x / (1 - x) - ((M.Xr : C7) + (M.Xi : C7) * (θO : C7))‖ ≤ 7⁻¹ ^ 2 ∧
      ‖y / (1 - y) - ((M.Yr : C7) + (M.Yi : C7) * (θO : C7))‖ ≤ 7⁻¹ ^ 2 := by
  obtain ⟨hnf, i1X, i1Y, jx, jy, j1x, j1y, l1, l2⟩ := duOK_spec M hdu
  obtain ⟨XC, hXC⟩ : ∃ c : C7, c = (M.Xr : C7) + (M.Xi : C7) * (θO : C7) := ⟨_, rfl⟩
  obtain ⟨YC, hYC⟩ : ∃ c : C7, c = (M.Yr : C7) + (M.Yi : C7) * (θO : C7) := ⟨_, rfl⟩
  rw [← hXC] at cX ⊢
  rw [← hYC] at cY ⊢
  -- the census point modulo `49`
  have R1 := R2g_oneC M 0 0 0 0 0 θO hθ
  have Rθ := R2g_thL M 0 0 0 0 0 θO hθ
  have RX : R2g (ψL M 0 0 0 0 0 θO hθ) (XpL M) XC := by
    rw [hXC]
    exact R2g_addC M 0 0 0 0 0 θO hθ (R2g_natL M 0 0 0 0 0 θO hθ M.Xr)
      (R2g_mulC M 0 0 0 0 0 θO hθ (R2g_natL M 0 0 0 0 0 θO hθ M.Xi) Rθ)
  have RY : R2g (ψL M 0 0 0 0 0 θO hθ) (YpL M) YC := by
    rw [hYC]
    exact R2g_addC M 0 0 0 0 0 θO hθ (R2g_natL M 0 0 0 0 0 θO hθ M.Yr)
      (R2g_mulC M 0 0 0 0 0 θO hθ (R2g_natL M 0 0 0 0 0 θO hθ M.Yi) Rθ)
  have hiX := invOKL_spec i1X
  have hiY := invOKL_spec i1Y
  have R1X := R2g_addC M 0 0 0 0 0 θO hθ R1 RX
  have R1Y := R2g_addC M 0 0 0 0 0 θO hθ R1 RY
  have n1XC : ‖1 + XC‖ = 1 := R1X.norm_eq_one hiX
  have n1YC : ‖1 + YC‖ = 1 := R1Y.norm_eq_one hiY
  obtain ⟨xp, hxp⟩ : ∃ c : C7, c = XC * (1 + XC)⁻¹ := ⟨_, rfl⟩
  obtain ⟨yp, hyp⟩ : ∃ c : C7, c = YC * (1 + YC)⁻¹ := ⟨_, rfl⟩
  have Rxp : R2g (ψL M 0 0 0 0 0 θO hθ) (xpL M) xp := by
    rw [hxp]
    exact R2g_mulC M 0 0 0 0 0 θO hθ RX (R1X.inv hiX)
  have Ryp : R2g (ψL M 0 0 0 0 0 θO hθ) (ypL M) yp := by
    rw [hyp]
    exact R2g_mulC M 0 0 0 0 0 θO hθ RY (R1Y.inv hiY)
  -- the principal units
  obtain ⟨ξx, hξx, πξx⟩ := R2g_subC M 0 0 0 0 0 θO hθ (R2g_p48L M 0 0 0 0 0 θO hθ Rxp) R1
  obtain ⟨ξy, hξy, πξy⟩ := R2g_subC M 0 0 0 0 0 θO hθ (R2g_p48L M 0 0 0 0 0 θO hθ Ryp) R1
  obtain ⟨ξ1x, hξ1x, πξ1x⟩ := R2g_subC M 0 0 0 0 0 θO hθ
    (R2g_p48L M 0 0 0 0 0 θO hθ (R2g_subC M 0 0 0 0 0 θO hθ R1 Rxp)) R1
  obtain ⟨ξ1y, hξ1y, πξ1y⟩ := R2g_subC M 0 0 0 0 0 θO hθ
    (R2g_p48L M 0 0 0 0 0 θO hθ (R2g_subC M 0 0 0 0 0 θO hθ R1 Ryp)) R1
  have nξx : ‖(ξx : C7)‖ ≤ 7⁻¹ := norm_dv1L M 0 0 0 0 0 θO hθ jx πξx
  have nξy : ‖(ξy : C7)‖ ≤ 7⁻¹ := norm_dv1L M 0 0 0 0 0 θO hθ jy πξy
  have nξ1x : ‖(ξ1x : C7)‖ ≤ 7⁻¹ := norm_dv1L M 0 0 0 0 0 θO hθ j1x πξ1x
  have nξ1y : ‖(ξ1y : C7)‖ ≤ 7⁻¹ := norm_dv1L M 0 0 0 0 0 θO hθ j1y πξ1y
  have hξx1 : ‖(ξx : C7)‖ < 1 := lt_of_le_of_lt nξx (by norm_num)
  have hξy1 : ‖(ξy : C7)‖ < 1 := lt_of_le_of_lt nξy (by norm_num)
  have hξ1x1 : ‖(ξ1x : C7)‖ < 1 := lt_of_le_of_lt nξ1x (by norm_num)
  have hξ1y1 : ‖(ξ1y : C7)‖ < 1 := lt_of_le_of_lt nξ1y (by norm_num)
  have ex : 1 + (ξx : C7) = xp ^ 48 := by rw [hξx]; ring
  have ey : 1 + (ξy : C7) = yp ^ 48 := by rw [hξy]; ring
  have e1x : 1 + (ξ1x : C7) = (1 - xp) ^ 48 := by rw [hξ1x]; ring
  have e1y : 1 + (ξ1y : C7) = (1 - yp) ^ 48 := by rw [hξ1y]; ring
  have nxp : ‖xp‖ = 1 := Brg14Q.norm_one_of_pow48 ex.symm hξx1
  have nyp : ‖yp‖ = 1 := Brg14Q.norm_one_of_pow48 ey.symm hξy1
  have n1xp : ‖1 - xp‖ = 1 := Brg14Q.norm_one_of_pow48 e1x.symm hξ1x1
  have n1yp : ‖1 - yp‖ = 1 := Brg14Q.norm_one_of_pow48 e1y.symm hξ1y1
  have h1x0 : 1 - x ≠ 0 := Brg14.ne_zero_of_norm_one n1x
  have h1y0 : 1 - y ≠ 0 := Brg14.ne_zero_of_norm_one n1y
  have h1xp0 : 1 - xp ≠ 0 := Brg14.ne_zero_of_norm_one n1xp
  have h1yp0 : 1 - yp ≠ 0 := Brg14.ne_zero_of_norm_one n1yp
  have h1XC0 : 1 + XC ≠ 0 := Brg14.ne_zero_of_norm_one n1XC
  have h1YC0 : 1 + YC ≠ 0 := Brg14.ne_zero_of_norm_one n1YC
  -- the chart coordinates
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x0
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y0
  have hxp1 : xp * (1 + XC) = XC := by rw [hxp, mul_assoc, inv_mul_cancel₀ h1XC0, mul_one]
  have hyp1 : yp * (1 + YC) = YC := by rw [hyp, mul_assoc, inv_mul_cancel₀ h1YC0, mul_one]
  have keyx : (x - xp) * (1 + XC) = (1 - x) * (x / (1 - x) - XC) := by
    linear_combination (-1 : C7) * hxp1 + (-1 : C7) * hXx
  have keyy : (y - yp) * (1 + YC) = (1 - y) * (y / (1 - y) - YC) := by
    linear_combination (-1 : C7) * hyp1 + (-1 : C7) * hYy
  have nkx : ‖x - xp‖ = ‖x / (1 - x) - XC‖ := by
    have e := congrArg norm keyx
    rwa [norm_mul, norm_mul, n1XC, mul_one, n1x, one_mul] at e
  have nky : ‖y - yp‖ = ‖y / (1 - y) - YC‖ := by
    have e := congrArg norm keyy
    rwa [norm_mul, norm_mul, n1YC, mul_one, n1y, one_mul] at e
  have cAx : ‖x - xp‖ < 1 := by rw [nkx]; exact cX
  have cAy : ‖y - yp‖ < 1 := by rw [nky]; exact cY
  have cZx : ‖(1 - x) - (1 - xp)‖ < 1 := by
    rw [show (1 - x) - (1 - xp) = -(x - xp) by ring, norm_neg]
    exact cAx
  have cZy : ‖(1 - y) - (1 - yp)‖ < 1 := by
    rw [show (1 - y) - (1 - yp) = -(y - yp) by ring, norm_neg]
    exact cAy
  -- the defects of the census point
  obtain ⟨η1, hη1⟩ : ∃ η : C7, η = xp ^ α * yp ^ β / (1 - xp) ^ m - 1 := ⟨_, rfl⟩
  obtain ⟨η2, hη2⟩ : ∃ η : C7, η = xp ^ β * yp ^ δ / (1 - yp) ^ m - 1 := ⟨_, rfl⟩
  have E10 : xp ^ α * yp ^ β = (1 + η1) * (1 - xp) ^ m := by
    rw [hη1, show (1 : C7) + (xp ^ α * yp ^ β / (1 - xp) ^ m - 1) =
      xp ^ α * yp ^ β / (1 - xp) ^ m by ring, div_mul_cancel₀ _ (pow_ne_zero m h1xp0)]
  have E20 : xp ^ β * yp ^ δ = (1 + η2) * (1 - yp) ^ m := by
    rw [hη2, show (1 : C7) + (xp ^ β * yp ^ δ / (1 - yp) ^ m - 1) =
      xp ^ β * yp ^ δ / (1 - yp) ^ m by ring, div_mul_cancel₀ _ (pow_ne_zero m h1yp0)]
  have lt1 := Eis14.eta_lt_one nxp nyp n1xp E10 E1 cAx cAy cZx
  have lt2 := Eis14.eta_lt_one nxp nyp n1yp E20 E2 cAx cAy cZy
  have hQ48 : Nat.Coprime 7 48 := by norm_num
  obtain ⟨-, l1e⟩ := Eis14.eta_lin hQ48 h1xp0 lt1 E10 nξx nξy nξ1x ex ey e1x
  obtain ⟨-, l2e⟩ := Eis14.eta_lin hQ48 h1yp0 lt2 E20 nξx nξy nξ1y ex ey e1y
  -- the linear relations of the census
  have Rξx : R2g (ψL M 0 0 0 0 0 θO hθ) (uxL M) (ξx : C7) := ⟨ξx, rfl, πξx⟩
  have Rξy : R2g (ψL M 0 0 0 0 0 θO hθ) (uyL M) (ξy : C7) := ⟨ξy, rfl, πξy⟩
  have Rξ1x : R2g (ψL M 0 0 0 0 0 θO hθ) (u1xL M) (ξ1x : C7) := ⟨ξ1x, rfl, πξ1x⟩
  have Rξ1y : R2g (ψL M 0 0 0 0 0 θO hθ) (u1yL M) (ξ1y : C7) := ⟨ξ1y, rfl, πξ1y⟩
  obtain ⟨z1, hz1, πz1⟩ := R2g_subC M 0 0 0 0 0 θO hθ (R2g_subC M 0 0 0 0 0 θO hθ Rξ1x
    (R2g_mulC M 0 0 0 0 0 θO hθ (R2g_natL M 0 0 0 0 0 θO hθ M.a) Rξx))
    (R2g_mulC M 0 0 0 0 0 θO hθ (R2g_natL M 0 0 0 0 0 θO hθ M.b) Rξy)
  obtain ⟨z2, hz2, πz2⟩ := R2g_subC M 0 0 0 0 0 θO hθ (R2g_subC M 0 0 0 0 0 θO hθ Rξ1y
    (R2g_mulC M 0 0 0 0 0 θO hθ (R2g_natL M 0 0 0 0 0 θO hθ M.b) Rξx))
    (R2g_mulC M 0 0 0 0 0 θO hθ (R2g_natL M 0 0 0 0 0 θO hθ M.d) Rξy)
  have nl1 := norm_dv2L M 0 0 0 0 0 θO hθ l1 πz1
  have nl2 := norm_dv2L M 0 0 0 0 0 θO hθ l2 πz2
  rw [hz1] at nl1
  rw [hz2] at nl2
  have ra : ‖(aQ : C7) - (M.a : C7)‖ ≤ 7⁻¹ := rat_close_digit ia da
  have rb : ‖(bQ : C7) - (M.b : C7)‖ ≤ 7⁻¹ := rat_close_digit ib db
  have rd : ‖(dQ : C7) - (M.d : C7)‖ ≤ 7⁻¹ := rat_close_digit idd dd
  have prod7 : ∀ {u v : C7}, ‖u‖ ≤ 7⁻¹ → ‖v‖ ≤ 7⁻¹ → ‖u * v‖ ≤ 7⁻¹ ^ 2 := by
    intro u v hu hv
    rw [norm_mul, sq]
    exact mul_le_mul hu hv (norm_nonneg _) (by norm_num)
  have hm1 : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one hm
  have L1 : ‖(α : C7) * ξx + (β : C7) * ξy - (m : C7) * ξ1x‖ ≤ 7⁻¹ ^ 2 := by
    have e : (α : C7) * ξx + (β : C7) * ξy - (m : C7) * ξ1x =
        -(m : C7) * (((ξ1x : C7) - (M.a : C7) * ξx - (M.b : C7) * ξy) -
          ((aQ : C7) - (M.a : C7)) * ξx - ((bQ : C7) - (M.b : C7)) * ξy) := by
      rw [← ha, ← hb]
      ring
    rw [e, norm_mul, norm_neg, hm1, one_mul]
    exact Eis14.nle_sub' (Eis14.nle_sub' nl1 (prod7 ra nξx)) (prod7 rb nξy)
  have L2 : ‖(β : C7) * ξx + (δ : C7) * ξy - (m : C7) * ξ1y‖ ≤ 7⁻¹ ^ 2 := by
    have e : (β : C7) * ξx + (δ : C7) * ξy - (m : C7) * ξ1y =
        -(m : C7) * (((ξ1y : C7) - (M.b : C7) * ξx - (M.d : C7) * ξy) -
          ((bQ : C7) - (M.b : C7)) * ξx - ((dQ : C7) - (M.d : C7)) * ξy) := by
      rw [← hb, ← hd]
      ring
    rw [e, norm_mul, norm_neg, hm1, one_mul]
    exact Eis14.nle_sub' (Eis14.nle_sub' nl2 (prod7 rb nξx)) (prod7 rd nξy)
  have hQn : ‖((48 : ℕ) : C7)‖ = 1 := C7.norm_natCast_eq_one hQ48
  have nη1 : ‖η1‖ ≤ 7⁻¹ ^ 2 := by
    have h := nle_add l1e L1
    rw [sub_add_cancel, norm_mul, hQn, one_mul] at h
    exact h
  have nη2 : ‖η2‖ ≤ 7⁻¹ ^ 2 := by
    have h := nle_add l2e L2
    rw [sub_add_cancel, norm_mul, hQn, one_mul] at h
    exact h
  -- the census point solves the Nahm equations modulo `49`
  have E1' : ‖(1 - xp) ^ m - xp ^ α * yp ^ β‖ ≤ 7⁻¹ ^ 2 := by
    rw [E10, show (1 - xp) ^ m - (1 + η1) * (1 - xp) ^ m = -(η1 * (1 - xp) ^ m) by ring,
      norm_neg, norm_mul, norm_pow, n1xp, one_pow, mul_one]
    exact nη1
  have E2' : ‖(1 - yp) ^ m - xp ^ β * yp ^ δ‖ ≤ 7⁻¹ ^ 2 := by
    rw [E20, show (1 - yp) ^ m - (1 + η2) * (1 - yp) ^ m = -(η2 * (1 - yp) ^ m) by ring,
      norm_neg, norm_mul, norm_pow, n1yp, one_pow, mul_one]
    exact nη2
  obtain ⟨cx, cy⟩ := Lem162.approx_close hm ha hb hd nx n1x ny n1y hXx hYy E1 E2
    (by positivity) E1' E2' hD (by rw [norm_sub_rev]; exact cAx) (by rw [norm_sub_rev]; exact cAy)
  refine ⟨?_, ?_⟩
  · rw [← nkx, norm_sub_rev]
    exact cx
  · rw [← nky, norm_sub_rev]
    exact cy

/-- **Lemma 14.14 at an entry**: at a determinant-unit point in the residue disc of the census
lift with `Ψ₂ = Ψ₃ = Ψ₄ = 0`, both coordinates of the census values of `Ψ₂, Ψ₃, Ψ₄` vanish
modulo `49` at the second digit vector of the parameters. -/
theorem du_sys (M : MixE) (hdu : duOK M = true) (θO : O7)
    (hθ : θO * θO = -(M.h0 : O7) - (M.h1 : O7) * θO)
    {aQ bQ dQ BQ CQ : ℚ} (ia : Nat.Coprime 7 aQ.den) (ib : Nat.Coprime 7 bQ.den)
    (idd : Nat.Coprime 7 dQ.den) (iB : Nat.Coprime 7 BQ.den) (iC : Nat.Coprime 7 CQ.den)
    (da : (qmod 2 aQ).val % 7 = M.a) (db : (qmod 2 bQ).val % 7 = M.b)
    (dd : (qmod 2 dQ).val % 7 = M.d) (dB : (qmod 2 BQ).val % 7 = M.B)
    (dC : (qmod 2 CQ).val % 7 = M.C)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (ha : (aQ : C7) * m = α)
    (hb : (bQ : C7) * m = β) (hd : (dQ : C7) * m = δ)
    {x y : C7} (nx : ‖x‖ = 1) (n1x : ‖1 - x‖ = 1) (ny : ‖y‖ = 1) (n1y : ‖1 - y‖ = 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hD : ‖hessDet (aQ : C7) bQ dQ (x / (1 - x)) (y / (1 - y))‖ = 1)
    (cX : ‖x / (1 - x) - ((M.Xr : C7) + (M.Xi : C7) * (θO : C7))‖ < 1)
    (cY : ‖y / (1 - y) - ((M.Yr : C7) + (M.Yi : C7) * (θO : C7))‖ < 1)
    (h2 : Psi (aQ : C7) bQ dQ BQ CQ (x / (1 - x)) (y / (1 - y)) 2 = 0)
    (h3 : Psi (aQ : C7) bQ dQ BQ CQ (x / (1 - x)) (y / (1 - y)) 3 = 0)
    (h4 : Psi (aQ : C7) bQ dQ BQ CQ (x / (1 - x)) (y / (1 - y)) 4 = 0)
    (u0 u1 u2 u3 u4 : Z49) (hu0 : u0 = ((dig2 aQ : ℕ) : Z49))
    (hu1 : u1 = ((dig2 bQ : ℕ) : Z49)) (hu2 : u2 = ((dig2 dQ : ℕ) : Z49))
    (hu3 : u3 = ((dig2 BQ : ℕ) : Z49)) (hu4 : u4 = ((dig2 CQ : ℕ) : Z49)) :
    sysL u0 u1 u2 u3 u4 (VjL M 2) = true ∧ sysL u0 u1 u2 u3 u4 (VjL M 3) = true ∧
      sysL u0 u1 u2 u3 u4 (VjL M 4) = true := by
  obtain ⟨cX2, cY2⟩ :=
    du_close M hdu θO hθ ia ib idd da db dd hm ha hb hd nx n1x ny n1y E1 E2 hD cX cY
  have hnf := (duOK_spec M hdu).1
  -- the values modulo `49`
  have Rθ := R2g_thL M u0 u1 u2 u3 u4 θO hθ
  have RX : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (XpL M)
      ((M.Xr : C7) + (M.Xi : C7) * (θO : C7)) :=
    R2g_addC M u0 u1 u2 u3 u4 θO hθ (R2g_natL M u0 u1 u2 u3 u4 θO hθ M.Xr)
      (R2g_mulC M u0 u1 u2 u3 u4 θO hθ (R2g_natL M u0 u1 u2 u3 u4 θO hθ M.Xi) Rθ)
  have RY : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (YpL M)
      ((M.Yr : C7) + (M.Yi : C7) * (θO : C7)) :=
    R2g_addC M u0 u1 u2 u3 u4 θO hθ (R2g_natL M u0 u1 u2 u3 u4 θO hθ M.Yr)
      (R2g_mulC M u0 u1 u2 u3 u4 θO hθ (R2g_natL M u0 u1 u2 u3 u4 θO hθ M.Yi) Rθ)
  have RXa : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (XpL M) (x / (1 - x)) := close_R2g RX cX2
  have RYa : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (YpL M) (y / (1 - y)) := close_R2g RY cY2
  have Ra : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (cqL (paL M)) (aQ : C7) :=
    ψL_par M u0 u1 u2 u3 u4 θO hθ ia da 0 (by rw [L5.evF_eps0, hu0])
  have Rb : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (cqL (pbL M)) (bQ : C7) :=
    ψL_par M u0 u1 u2 u3 u4 θO hθ ib db 1 (by rw [L5.evF_eps1, hu1])
  have Rd : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (cqL (pdL M)) (dQ : C7) :=
    ψL_par M u0 u1 u2 u3 u4 θO hθ idd dd 2 (by rw [L5.evF_eps2, hu2])
  have RB : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (cqL (pBL M)) (BQ : C7) :=
    ψL_par M u0 u1 u2 u3 u4 θO hθ iB dB 3 (by rw [L5.evF_eps3, hu3])
  have RC : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (cqL (pCL M)) (CQ : C7) :=
    ψL_par M u0 u1 u2 u3 u4 θO hθ iC dC 4 (by rw [L5.evF_eps4, hu4])
  have Rbb : R2g (ψL M u0 u1 u2 u3 u4 θO hθ) (cqL (pbL M * pbL M)) ((bQ : C7) * (bQ : C7)) :=
    R2g_cqL_mul M u0 u1 u2 u3 u4 θO hθ Rb Rb
  -- the thirty universal variables
  have hR : ∀ i, R2g (ψL M u0 u1 u2 u3 u4 θO hθ) ((vtabL M).getD i 0)
      (Top5.uval5 (aQ : C7) (bQ : C7) (dQ : C7) (BQ : C7) (CQ : C7) (x / (1 - x))
        (y / (1 - y)) i) := by
    intro i
    by_cases hi : i < 30
    · have e : (vtabL M).getD i 0 = uvL M i := getD_map_range _ _ hi
      rw [e]
      unfold uvL Top5.uval5
      split_ifs
      · exact (R2g_subC M u0 u1 u2 u3 u4 θO hθ (R2g_mulC M u0 u1 u2 u3 u4 θO hθ
          (R2g_addC M u0 u1 u2 u3 u4 θO hθ Ra RXa) (R2g_addC M u0 u1 u2 u3 u4 θO hθ Rd RYa))
          Rbb).congr_val (by rw [hessDet]; ring)
      · exact R2g_addC M u0 u1 u2 u3 u4 θO hθ Rd RYa
      · exact R2g_negC M u0 u1 u2 u3 u4 θO hθ Rb
      · exact R2g_addC M u0 u1 u2 u3 u4 θO hθ Ra RXa
      · exact RB
      · exact RC
      · exact (R2g_hornL M u0 u1 u2 u3 u4 θO hθ RXa _).congr_val
          (Calc.evalP_eq_hornerVal _ _).symm
      · exact (R2g_hornL M u0 u1 u2 u3 u4 θO hθ RYa _).congr_val
          (Calc.evalP_eq_hornerVal _ _).symm
      · exact R2g_zeroL M u0 u1 u2 u3 u4 θO hθ
    · have hl : (vtabL M).length ≤ i := by
        simp only [vtabL, List.length_map, List.length_range]
        omega
      have e : (vtabL M).getD i 0 = 0 := by
        exact List.getD_eq_default _ _ hl
      have e2 : Top5.uval5 (aQ : C7) (bQ : C7) (dQ : C7) (BQ : C7) (CQ : C7) (x / (1 - x))
          (y / (1 - y)) i = 0 := by
        unfold Top5.uval5
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [e, e2]
      exact R2g_zeroL M u0 u1 u2 u3 u4 θO hθ
  have hR' : ∀ i, ∃ z : O7, (z : C7) = Top5.uval5 (aQ : C7) (bQ : C7) (dQ : C7) (BQ : C7)
      (CQ : C7) (x / (1 - x)) (y / (1 - y)) i ∧
        πk 2 z = ψL M u0 u1 u2 u3 u4 θO hθ ((vtabL M).getD i 0) := hR
  choose w hw hπ using hR'
  have hD0 : hessDet (aQ : C7) bQ dQ (x / (1 - x)) (y / (1 - y)) ≠ 0 :=
    Brg14.ne_zero_of_norm_one hD
  -- each `Ψⱼ` modulo `49`
  have key : ∀ j, j ∈ [1, 2, 3, 4] →
      Psi (aQ : C7) bQ dQ BQ CQ (x / (1 - x)) (y / (1 - y)) j = 0 →
      sysL u0 u1 u2 u3 u4 (VjL M j) = true := by
    intro j hj hP
    refine sysL_of_zero M u0 u1 u2 u3 u4 θO hθ hnf ?_
    have hint := int_psiLit hj
    have hv := ψL_evalLA M u0 u1 u2 u3 u4 θO hθ (fun i => (vtabL M).getD i 0) w hπ
      (BP.psiLit j) 0 0 hint (by rw [map_zero, map_zero])
    have hz : evalO w (BP.psiLit j) = 0 := by
      apply Subtype.ext
      rw [coe_evalO w _ hint, ZeroMemClass.coe_zero]
      have e : (fun i => ((w i : O7) : C7)) = Top5.uval5 (aQ : C7) (bQ : C7) (dQ : C7)
          (BQ : C7) (CQ : C7) (x / (1 - x)) (y / (1 - y)) := funext hw
      rw [e, Div14.eval_psiLit' hj, Wt22.eval_psi4 hD0 hj]
      exact hP
    show ψL M u0 u1 u2 u3 u4 θO hθ (evalLA (fun i => (vtabL M).getD i 0) 0 (BP.psiLit j)) = 0
    rw [hv, hz, add_zero, map_zero]
  exact ⟨key 2 (by decide) h2, key 3 (by decide) h3, key 4 (by decide) h4⟩

end NahmDR.Mix14
