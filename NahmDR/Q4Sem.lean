import NahmDR.Q4Defs
import NahmDR.Mix14DU

/-!
# The quartic point of the canonical five-point fibres: the argument (Section 11.4)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.4, the
six-fibre refinement at the quartic point of the four canonical five-point fibres (`Q4Defs`).

* `qhomG`: a homomorphism out of a quadratic algebra `R[θ]`, from `φ : R → S` and a root of
  `θ² = n + tθ` in `S`. Twice: `ψW : L5[ι][θ] → O7/49` at a digit vector, `ι ↦ ιO`, `θ ↦ θO`.
* `tower_norm_one`: by the anisotropic norm forms (`q4Norm`), `x₀₀ + x₀₁ιO + (x₁₀ + x₁₁ιO)θO` has
  norm one unless `7` divides the four integers; `sysW_of_zero`: a value zero modulo `49` has
  four coordinates zero modulo `49`.
* `close49`: an approximate solution of the Nahm equations whose principal units `z^Q − 1`
  satisfy the linear relations modulo `49` is within `1/49` of a solution in its residue disc
  (as `Mix14.du_close`, over `ℂ₇`, any `Q` prime to `7`). `q4_close`: the lift of `q4Lift`.
* `quartic_false`: a determinant-unit point in the residue disc of the lift with `Ψ₁ = rD³` and
  `Ψ₂ = 0` gives, at the second digits of `r, b, d, B, C`, eight vanishing coordinates of `F₀`
  and `Ψ₂` modulo `49`, which `q4Final` excludes.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra NahmDR.Mod14
  NahmDR.Brg14 NahmDR.Brg14Q NahmDR.JetL NahmDR.Mix14

namespace NahmDR.Q4

/-! ## Homomorphisms out of a quadratic algebra -/

section QG

variable {R S : Type*} [CommRing R] [CommRing S] {n t : R} (φ : R →+* S) (θS : S)

/-- The value `φ(x) + φ(y)θ` of `x + yθ`. -/
def qfunG (z : QuadraticAlgebra R n t) : S := φ z.re + φ z.im * θS

theorem qfunG_one : qfunG φ θS (1 : QuadraticAlgebra R n t) = 1 := by
  unfold qfunG
  rw [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_one, map_zero, zero_mul, add_zero]

theorem qfunG_zero : qfunG φ θS (0 : QuadraticAlgebra R n t) = 0 := by
  unfold qfunG
  rw [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, map_zero, zero_mul, add_zero]

theorem qfunG_add (z w : QuadraticAlgebra R n t) :
    qfunG φ θS (z + w) = qfunG φ θS z + qfunG φ θS w := by
  unfold qfunG
  rw [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add, map_add]
  ring

theorem qfunG_mul (hθ : θS * θS = φ n + φ t * θS) (z w : QuadraticAlgebra R n t) :
    qfunG φ θS (z * w) = qfunG φ θS z * qfunG φ θS w := by
  unfold qfunG
  rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  simp only [map_add, map_mul]
  linear_combination (-(φ z.im * φ w.im)) * hθ

end QG

/-- `R[θ] → S` from `φ : R → S` and a root `θS` of `θ² = n + tθ`. -/
def qhomG {R S : Type*} [CommRing R] [CommRing S] {n t : R} (φ : R →+* S) (θS : S)
    (hθ : θS * θS = φ n + φ t * θS) : QuadraticAlgebra R n t →+* S where
  toFun := qfunG φ θS
  map_one' := qfunG_one φ θS
  map_mul' := qfunG_mul φ θS hθ
  map_zero' := qfunG_zero φ θS
  map_add' := qfunG_add φ θS

theorem qhomG_apply {R S : Type*} [CommRing R] [CommRing S] {n t : R} (φ : R →+* S) (θS : S)
    (hθ : θS * θS = φ n + φ t * θS) (z : QuadraticAlgebra R n t) :
    qhomG φ θS hθ z = φ z.re + φ z.im * θS := rfl

/-! ## The evaluation `L5[ι][θ] → O7/49` -/

/-- The value of `n` at `ιO`. -/
def nO (E : QE) (ιO : O7) : O7 := (E.n0 : O7) + (E.n1 : O7) * ιO

/-- The value of `t` at `ιO`. -/
def tO (E : QE) (ιO : O7) : O7 := (E.t0 : O7) + (E.t1 : O7) * ιO

/-- The value of `mkW p`. -/
def mkO (p : ℕ × ℕ × ℕ × ℕ) (ιO θO : O7) : O7 :=
  (p.1 : O7) + (p.2.1 : O7) * ιO + ((p.2.2.1 : O7) + (p.2.2.2 : O7) * ιO) * θO

theorem hιI (u0 u1 u2 u3 u4 : Z49) {ιO : O7} (hι : ιO * ιO = -((4 : ℕ) : O7)) :
    πk 2 ιO * πk 2 ιO =
      φL u0 u1 u2 u3 u4 (L5.const (-((4 : ℕ) : Z49))) + φL u0 u1 u2 u3 u4 0 * πk 2 ιO := by
  rw [φL_const, map_zero, zero_mul, add_zero, ← map_mul, hι, map_neg, map_neg, ιk_natCast]

/-- `L5[ι] → O7/49` at a digit vector, `ι ↦ ιO`. -/
def ψI (u0 u1 u2 u3 u4 : Z49) (ιO : O7) (hι : ιO * ιO = -((4 : ℕ) : O7)) : QI →+* Rk 2 :=
  qhomG (φL u0 u1 u2 u3 u4) (πk 2 ιO) (hιI u0 u1 u2 u3 u4 hι)

section Maps

variable (E : QE) (u0 u1 u2 u3 u4 : Z49) {ιO θO : O7} (hι : ιO * ιO = -((4 : ℕ) : O7))

theorem ψI_apply (z : QI) :
    ψI u0 u1 u2 u3 u4 ιO hι z = φL u0 u1 u2 u3 u4 z.re + φL u0 u1 u2 u3 u4 z.im * πk 2 ιO := rfl

theorem ψI_nE : ψI u0 u1 u2 u3 u4 ιO hι (nE E) = πk 2 (nO E ιO) := by
  rw [ψI_apply]
  show φL u0 u1 u2 u3 u4 (L5.const (E.n0 : Z49)) +
      φL u0 u1 u2 u3 u4 (L5.const (E.n1 : Z49)) * πk 2 ιO = _
  rw [φL_const, φL_const, ιk_natCast, ιk_natCast, nO, map_add, map_mul]

theorem ψI_tE : ψI u0 u1 u2 u3 u4 ιO hι (tE E) = πk 2 (tO E ιO) := by
  rw [ψI_apply]
  show φL u0 u1 u2 u3 u4 (L5.const (E.t0 : Z49)) +
      φL u0 u1 u2 u3 u4 (L5.const (E.t1 : Z49)) * πk 2 ιO = _
  rw [φL_const, φL_const, ιk_natCast, ιk_natCast, tO, map_add, map_mul]

theorem hθW (hθ : θO * θO = nO E ιO + tO E ιO * θO) :
    πk 2 θO * πk 2 θO = ψI u0 u1 u2 u3 u4 ιO hι (nE E) +
      ψI u0 u1 u2 u3 u4 ιO hι (tE E) * πk 2 θO := by
  rw [ψI_nE, ψI_tE, ← map_mul, hθ, map_add, map_mul]

end Maps

/-- **The evaluation** `L5[ι][θ] → O7/49` at a digit vector, `ι ↦ ιO`, `θ ↦ θO`. -/
def ψW (E : QE) (u0 u1 u2 u3 u4 : Z49) (ιO θO : O7) (hι : ιO * ιO = -((4 : ℕ) : O7))
    (hθ : θO * θO = nO E ιO + tO E ιO * θO) : QW E →+* Rk 2 :=
  qhomG (ψI u0 u1 u2 u3 u4 ιO hι) (πk 2 θO) (hθW E u0 u1 u2 u3 u4 hι hθ)

section Psi

variable (E : QE) (u0 u1 u2 u3 u4 : Z49) {ιO θO : O7} (hι : ιO * ιO = -((4 : ℕ) : O7))
  (hθ : θO * θO = nO E ιO + tO E ιO * θO)

theorem ψW_apply (z : QW E) :
    ψW E u0 u1 u2 u3 u4 ιO θO hι hθ z =
      ψI u0 u1 u2 u3 u4 ιO hι z.re + ψI u0 u1 u2 u3 u4 ιO hι z.im * πk 2 θO := rfl

/-- The four coordinates. -/
theorem ψW_coords (z : QW E) :
    ψW E u0 u1 u2 u3 u4 ιO θO hι hθ z =
      ιk 2 (L5.evF u0 u1 u2 u3 u4 z.re.re) + ιk 2 (L5.evF u0 u1 u2 u3 u4 z.re.im) * πk 2 ιO +
        (ιk 2 (L5.evF u0 u1 u2 u3 u4 z.im.re) + ιk 2 (L5.evF u0 u1 u2 u3 u4 z.im.im) * πk 2 ιO) *
          πk 2 θO := rfl

theorem ψW_cW (x : L5) : ψW E u0 u1 u2 u3 u4 ιO θO hι hθ (cW x) = φL u0 u1 u2 u3 u4 x := by
  rw [ψW_apply]
  show ψI u0 u1 u2 u3 u4 ιO hι (cI x) + ψI u0 u1 u2 u3 u4 ιO hι 0 * πk 2 θO = _
  rw [map_zero, zero_mul, add_zero, ψI_apply]
  show φL u0 u1 u2 u3 u4 x + φL u0 u1 u2 u3 u4 0 * πk 2 ιO = _
  rw [map_zero, zero_mul, add_zero]

theorem ψW_cconst (b : Z49) : ψW E u0 u1 u2 u3 u4 ιO θO hι hθ (cW (L5.const b)) = ιk 2 b := by
  rw [ψW_cW, φL_const]

theorem ψW_thW : ψW E u0 u1 u2 u3 u4 ιO θO hι hθ thW = πk 2 θO := by
  rw [ψW_apply]
  show ψI u0 u1 u2 u3 u4 ιO hι 0 + ψI u0 u1 u2 u3 u4 ιO hι 1 * πk 2 θO = _
  rw [map_zero, map_one, zero_add, one_mul]

theorem ψW_mkW (p : ℕ × ℕ × ℕ × ℕ) :
    ψW E u0 u1 u2 u3 u4 ιO θO hι hθ (mkW p) = πk 2 (mkO p ιO θO) := by
  rw [ψW_coords]
  show ιk 2 (L5.evF u0 u1 u2 u3 u4 (L5.const (p.1 : Z49))) +
      ιk 2 (L5.evF u0 u1 u2 u3 u4 (L5.const (p.2.1 : Z49))) * πk 2 ιO +
        (ιk 2 (L5.evF u0 u1 u2 u3 u4 (L5.const (p.2.2.1 : Z49))) +
          ιk 2 (L5.evF u0 u1 u2 u3 u4 (L5.const (p.2.2.2 : Z49))) * πk 2 ιO) * πk 2 θO = _
  rw [L5.evF_const, L5.evF_const, L5.evF_const, L5.evF_const, ιk_natCast, ιk_natCast,
    ιk_natCast, ιk_natCast, mkO]
  simp only [map_add, map_mul]

theorem ψW_qpowW (x : QW E) (e : ℕ) :
    ψW E u0 u1 u2 u3 u4 ιO θO hι hθ (qpowW x e) = ψW E u0 u1 u2 u3 u4 ιO θO hι hθ x ^ e := by
  induction e with
  | zero =>
    show ψW E u0 u1 u2 u3 u4 ιO θO hι hθ 1 = ψW E u0 u1 u2 u3 u4 ιO θO hι hθ x ^ 0
    rw [map_one, pow_zero]
  | succ e ih =>
    show ψW E u0 u1 u2 u3 u4 ιO θO hι hθ (x * qpowW x e) =
      ψW E u0 u1 u2 u3 u4 ιO θO hι hθ x ^ (e + 1)
    rw [map_mul, ih]
    exact (pow_succ' _ _).symm

/-- **A monomial at the census values** represents the monomial at the values. -/
theorem ψW_evalMonW (v : ℕ → QW E) (w : ℕ → O7)
    (hvw : ∀ i, πk 2 (w i) = ψW E u0 u1 u2 u3 u4 ιO θO hι hθ (v i)) :
    ∀ (m : Mon) (i : ℕ),
      ψW E u0 u1 u2 u3 u4 ιO θO hι hθ (evalMonW v i m) = πk 2 (evalMonZ w i m) := by
  intro m
  induction m with
  | nil =>
    intro i
    show ψW E u0 u1 u2 u3 u4 ιO θO hι hθ 1 = πk 2 1
    rw [map_one, map_one]
  | cons e es ih =>
    intro i
    by_cases he : e = 0
    · have h1 : evalMonW v i (e :: es) = evalMonW v (i + 1) es := by
        rw [evalMonW, if_pos he]
      have h2 : evalMonZ w i (e :: es) = evalMonZ w (i + 1) es := by
        rw [evalMonZ, he, pow_zero, one_mul]
      rw [h1, h2]
      exact ih (i + 1)
    · have h1 : evalMonW v i (e :: es) = qpowW (v i) e * evalMonW v (i + 1) es := by
        rw [evalMonW, if_neg he]
      have h2 : evalMonZ w i (e :: es) = w i ^ e * evalMonZ w (i + 1) es := by
        rw [evalMonZ]
      rw [h1, h2, map_mul, map_mul, map_pow, ψW_qpowW, hvw, ih]

/-- **A polynomial at the census values** represents the polynomial at the values. -/
theorem ψW_evalW (v : ℕ → QW E) (w : ℕ → O7)
    (hvw : ∀ i, πk 2 (w i) = ψW E u0 u1 u2 u3 u4 ιO θO hι hθ (v i)) :
    ∀ (P : QPoly) (acc : QW E) (accO : O7), Integral P →
      ψW E u0 u1 u2 u3 u4 ιO θO hι hθ acc = πk 2 accO →
      ψW E u0 u1 u2 u3 u4 ιO θO hι hθ (evalW v acc P) = πk 2 (accO + evalO w P) := by
  intro P
  induction P with
  | nil =>
    intro acc accO _ h
    show ψW E u0 u1 u2 u3 u4 ιO θO hι hθ acc = πk 2 (accO + 0)
    rw [add_zero, h]
  | cons tm p ih =>
    obtain ⟨m, c⟩ := tm
    intro acc accO hP h
    have hc : Nat.Coprime 7 c.den := hP (m, c) (List.mem_cons.mpr (Or.inl rfl))
    have hp : Integral p := fun t ht => hP t (List.mem_cons.mpr (Or.inr ht))
    show ψW E u0 u1 u2 u3 u4 ιO θO hι hθ
        (evalW v (acc + cW (L5.const (qmod 2 c)) * evalMonW v 0 m) p) =
      πk 2 (accO + ((if h : Nat.Coprime 7 c.den then qO c h else 0) * evalMonZ w 0 m +
        evalO w p))
    rw [dif_pos hc]
    have hacc : ψW E u0 u1 u2 u3 u4 ιO θO hι hθ
        (acc + cW (L5.const (qmod 2 c)) * evalMonW v 0 m) =
        πk 2 (accO + qO c hc * evalMonZ w 0 m) := by
      rw [map_add, map_mul, h, ψW_cconst, ← πk_qO 2 c hc,
        ψW_evalMonW E u0 u1 u2 u3 u4 hι hθ v w hvw, map_add, map_mul]
    rw [ih _ _ hp hacc, add_assoc]

/-! ### Values modulo `49` -/

/-- The operations as the census writes them (the instance path of `QuadraticAlgebra`). -/
theorem R2g_oneCW : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (1 : QW E) 1 := R2g.one

theorem R2g_addCW {z w : QW E} {c c' : C7} (h : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) z c)
    (h' : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) w c') :
    R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (z + w) (c + c') := h.add h'

theorem R2g_subCW {z w : QW E} {c c' : C7} (h : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) z c)
    (h' : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) w c') :
    R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (z - w) (c - c') := h.sub h'

theorem R2g_mulCW {z w : QW E} {c c' : C7} (h : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) z c)
    (h' : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) w c') :
    R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (z * w) (c * c') := h.mul h'

theorem R2g_negCW {z : QW E} {c : C7} (h : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) z c) :
    R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (-z) (-c) := h.neg

theorem R2g_zeroW : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) 0 0 :=
  ⟨0, ZeroMemClass.coe_zero _, by rw [map_zero, map_zero]⟩

theorem R2g_natW (k : ℕ) :
    R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (cW (L5.const (k : Z49))) (k : C7) :=
  ⟨(k : O7), Subring.coe_natCast _ k, by rw [ψW_cconst, ιk_natCast]⟩

theorem R2g_intW (k : ℤ) :
    R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (cW (L5.const (k : Z49))) (k : C7) :=
  ⟨(k : O7), Subring.coe_intCast _ k, by rw [ψW_cconst, ιk_intCast]⟩

theorem R2g_mkW (p : ℕ × ℕ × ℕ × ℕ) :
    R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (mkW p) ((mkO p ιO θO : O7) : C7) :=
  ⟨mkO p ιO θO, rfl, (ψW_mkW E u0 u1 u2 u3 u4 hι hθ p).symm⟩

theorem R2g_hornW {x : QW E} {c : C7} (h : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) x c)
    (l : List ℤ) : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (hornW x l) (Calc.hornerVal c l) := by
  induction l with
  | nil => exact R2g_zeroW E u0 u1 u2 u3 u4 hι hθ
  | cons c0 cs ih => exact (R2g_intW E u0 u1 u2 u3 u4 hι hθ c0).add (h.mul ih)

theorem p2400W_eq (x : QW E) : p2400W x = x ^ 2400 := by
  simp only [p2400W, mulW]
  ring

theorem R2g_p2400W {z : QW E} {c : C7} (h : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) z c) :
    R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (p2400W z) (c ^ 2400) := by
  rw [p2400W_eq]
  exact h.pow 2400

theorem R2g_cW_mul {x y : L5} {c c' : C7}
    (h : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (cW x) c)
    (h' : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (cW y) c') :
    R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (cW (x * y)) (c * c') := by
  obtain ⟨z, hz, hπ⟩ := h
  obtain ⟨z', hz', hπ'⟩ := h'
  refine ⟨z * z', by rw [MulMemClass.coe_mul, hz, hz'], ?_⟩
  rw [map_mul, hπ, hπ', ψW_cW, ψW_cW, ψW_cW, map_mul]

/-- **A parameter modulo `49`**: its jet at the digit vector of its second digit. -/
theorem ψW_par {q : ℚ} (hq : Nat.Coprime 7 q.den) {a : ℕ} (hd : (qmod 2 q).val % 7 = a)
    (i : ℕ) (hu : L5.evF u0 u1 u2 u3 u4 (L5.eps i) = 7 * ((dig2 q : ℕ) : Z49)) :
    R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (cW (L5.const (a : Z49) + L5.eps i)) (q : C7) := by
  refine ⟨qO q hq, coe_qO q hq, ?_⟩
  rw [ψW_cW, map_add, φL_const, φL_apply, hu, ← map_add, ← qmod2_digits hd, πk_qO]

/-! ### Divisibility of the census values -/

/-- `dv1W`: the four coordinates divisible by `7` give a value of norm at most `1/7`. -/
theorem norm_dv1W {z : QW E} (hz : dv1W z = true) {x : O7}
    (hx : πk 2 x = ψW E u0 u1 u2 u3 u4 ιO θO hι hθ z) : ‖(x : C7)‖ ≤ 7⁻¹ := by
  simp only [dv1W, Bool.and_eq_true, beq_iff_eq] at hz
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hz
  obtain ⟨w1, hw1⟩ := evF_seven u0 u1 u2 u3 u4 h1
  obtain ⟨w2, hw2⟩ := evF_seven u0 u1 u2 u3 u4 h2
  obtain ⟨w3, hw3⟩ := evF_seven u0 u1 u2 u3 u4 h3
  obtain ⟨w4, hw4⟩ := evF_seven u0 u1 u2 u3 u4 h4
  have key : πk 2 x = πk 2 (((7 ^ 1 : ℕ) : O7) *
      (((w1.val : ℕ) : O7) + ((w2.val : ℕ) : O7) * ιO +
        (((w3.val : ℕ) : O7) + ((w4.val : ℕ) : O7) * ιO) * θO)) := by
    rw [hx, ψW_coords, hw1, hw2, hw3, hw4, ιk_M7, ιk_M7, ιk_M7, ιk_M7]
    simp only [map_mul, map_add]
    ring
  have h := norm_le_of_πk (by norm_num : 1 ≤ 2) key
  rwa [pow_one] at h

/-- `dv2W`: the four coordinates zero at every digit vector give the value zero. -/
theorem zero_dv2W {z : QW E} (hz : dv2W z = true) :
    ψW E u0 u1 u2 u3 u4 ιO θO hι hθ z = 0 := by
  simp only [dv2W, Bool.and_eq_true] at hz
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hz
  rw [ψW_coords, evF_of_zeroL u0 u1 u2 u3 u4 h1, evF_of_zeroL u0 u1 u2 u3 u4 h2,
    evF_of_zeroL u0 u1 u2 u3 u4 h3, evF_of_zeroL u0 u1 u2 u3 u4 h4, map_zero]
  ring

theorem norm_dv2W {z : QW E} (hz : dv2W z = true) {x : O7}
    (hx : πk 2 x = ψW E u0 u1 u2 u3 u4 ιO θO hι hθ z) : ‖(x : C7)‖ ≤ 7⁻¹ ^ 2 := by
  apply πk_eq_zero.mp
  rw [hx, zero_dv2W E u0 u1 u2 u3 u4 hι hθ hz]

end Psi

/-! ## The norm forms -/

section Norm

variable (E : QE) {ιO θO : O7}

/-- `‖x + yιO‖ = 1` when `7` does not divide both. -/
theorem inner_norm_one (hι : ιO * ιO = -((4 : ℕ) : O7)) (hnf : nfI = true) {x y : ℤ}
    (h : ¬ ((7 : ℤ) ∣ x ∧ (7 : ℤ) ∣ y)) :
    ‖(x : C7) + (y : C7) * (ιO : C7)‖ = 1 := by
  have hι' : (ιO : C7) * (ιO : C7) = -4 := by
    have e := congrArg (fun z : O7 => (z : C7)) hι
    simp only [MulMemClass.coe_mul, NegMemClass.coe_neg, Subring.coe_natCast,
      Nat.cast_ofNat] at e
    exact e
  -- the norm `x² + 4y²` is prime to `7`
  have hN : ¬ (7 : ℤ) ∣ (x * x + 4 * y * y) := by
    intro h7
    have hz : (x : ZMod 7) * (x : ZMod 7) + 4 * (y : ZMod 7) * (y : ZMod 7) = 0 := by
      have h7' : ((7 : ℕ) : ℤ) ∣ (x * x + 4 * y * y) := by exact_mod_cast h7
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr h7'
      push_cast at this
      exact this
    have hx := ZMod.natCast_zmod_val (x : ZMod 7)
    have hy := ZMod.natCast_zmod_val (y : ZMod 7)
    unfold nfI at hnf
    have h1 := List.all_eq_true.mp hnf (x : ZMod 7).val (List.mem_range.mpr (ZMod.val_lt _))
    have h2 := List.all_eq_true.mp h1 (y : ZMod 7).val (List.mem_range.mpr (ZMod.val_lt _))
    rw [hx, hy, hz] at h2
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_self_eq_false,
      Bool.false_eq_true, or_false] at h2
    obtain ⟨hx0, hy0⟩ := h2
    apply h
    constructor
    · have : (x : ZMod 7) = 0 := by
        rw [← ZMod.natCast_zmod_val (x : ZMod 7), hx0, Nat.cast_zero]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd x 7).mp this
    · have : (y : ZMod 7) = 0 := by
        rw [← ZMod.natCast_zmod_val (y : ZMod 7), hy0, Nat.cast_zero]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd y 7).mp this
  have hN1 : ‖((x * x + 4 * y * y : ℤ) : C7)‖ = 1 := norm_int_one hN
  have e : ((x * x + 4 * y * y : ℤ) : C7) =
      ((x : C7) + (y : C7) * (ιO : C7)) * ((x : C7) - (y : C7) * (ιO : C7)) := by
    push_cast
    linear_combination ((y : C7) * (y : C7)) * hι'
  rw [e, norm_mul] at hN1
  have nι : ‖(ιO : C7)‖ ≤ 1 := mem_O7.mp ιO.2
  have h1 : ‖(x : C7) + (y : C7) * (ιO : C7)‖ ≤ 1 := by
    refine nle_add (norm_int_le x) ?_
    rw [norm_mul]
    exact mul_le_one₀ (norm_int_le y) (norm_nonneg _) nι
  have h2 : ‖(x : C7) - (y : C7) * (ιO : C7)‖ ≤ 1 := by
    refine Eis14.nle_sub' (norm_int_le x) ?_
    rw [norm_mul]
    exact mul_le_one₀ (norm_int_le y) (norm_nonneg _) nι
  have h3 : ‖(x : C7) + (y : C7) * (ιO : C7)‖ * ‖(x : C7) - (y : C7) * (ιO : C7)‖ ≤
      ‖(x : C7) + (y : C7) * (ιO : C7)‖ := mul_le_of_le_one_right (norm_nonneg _) h2
  linarith

/-- The coordinates of the norm `u² + tuv − nv²`. -/
def N0 (E : QE) (c00 c01 c10 c11 : ℤ) : ℤ :=
  (c00 * c00 - 4 * c01 * c01) +
    ((E.t0 : ℤ) * (c00 * c10 - 4 * c01 * c11) - 4 * (E.t1 : ℤ) * (c00 * c11 + c01 * c10)) -
    ((E.n0 : ℤ) * (c10 * c10 - 4 * c11 * c11) - 4 * (E.n1 : ℤ) * (2 * c10 * c11))

def N1 (E : QE) (c00 c01 c10 c11 : ℤ) : ℤ :=
  2 * c00 * c01 + ((E.t0 : ℤ) * (c00 * c11 + c01 * c10) + (E.t1 : ℤ) * (c00 * c10 - 4 * c01 * c11)) -
    ((E.n0 : ℤ) * (2 * c10 * c11) + (E.n1 : ℤ) * (c10 * c10 - 4 * c11 * c11))

theorem nf_pair_eq (c00 c01 c10 c11 : ℤ) :
    nfPair E (c00 : ZMod 7) (c01 : ZMod 7) (c10 : ZMod 7) (c11 : ZMod 7) =
      (((N0 E c00 c01 c10 c11 : ℤ) : ZMod 7), ((N1 E c00 c01 c10 c11 : ℤ) : ZMod 7)) := by
  unfold nfPair N0 N1
  simp only [Prod.mk.injEq]
  push_cast
  constructor <;> ring

/-- **`‖x₀₀ + x₀₁ιO + (x₁₀ + x₁₁ιO)θO‖ = 1`** unless `7` divides the four integers. -/
theorem tower_norm_one (hι : ιO * ιO = -((4 : ℕ) : O7)) (hθ : θO * θO = nO E ιO + tO E ιO * θO)
    (hnf : q4Norm E = true) {c00 c01 c10 c11 : ℤ}
    (h : ¬ ((7 : ℤ) ∣ c00 ∧ (7 : ℤ) ∣ c01 ∧ (7 : ℤ) ∣ c10 ∧ (7 : ℤ) ∣ c11)) :
    ‖(c00 : C7) + (c01 : C7) * (ιO : C7) + ((c10 : C7) + (c11 : C7) * (ιO : C7)) * (θO : C7)‖ =
      1 := by
  simp only [q4Norm, Bool.and_eq_true] at hnf
  obtain ⟨hI, hW⟩ := hnf
  have hι' : (ιO : C7) * (ιO : C7) = -4 := by
    have e := congrArg (fun z : O7 => (z : C7)) hι
    simp only [MulMemClass.coe_mul, NegMemClass.coe_neg, Subring.coe_natCast,
      Nat.cast_ofNat] at e
    exact e
  have hθ' : (θO : C7) * (θO : C7) = ((E.n0 : C7) + (E.n1 : C7) * (ιO : C7)) +
      ((E.t0 : C7) + (E.t1 : C7) * (ιO : C7)) * (θO : C7) := by
    have e := congrArg (fun z : O7 => (z : C7)) hθ
    simp only [nO, tO, MulMemClass.coe_mul, AddMemClass.coe_add, Subring.coe_natCast] at e
    exact e
  -- the norm is not divisible by `7`
  have hnd : ¬ ((7 : ℤ) ∣ N0 E c00 c01 c10 c11 ∧ (7 : ℤ) ∣ N1 E c00 c01 c10 c11) := by
    rintro ⟨h0, h1⟩
    have z0 : ((N0 E c00 c01 c10 c11 : ℤ) : ZMod 7) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr (by exact_mod_cast h0)
    have z1 : ((N1 E c00 c01 c10 c11 : ℤ) : ZMod 7) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr (by exact_mod_cast h1)
    have hpair : nfPair E (c00 : ZMod 7) (c01 : ZMod 7) (c10 : ZMod 7) (c11 : ZMod 7) = (0, 0) := by
      rw [nf_pair_eq, z0, z1]
    unfold nfW at hW
    have e00 := ZMod.natCast_zmod_val (c00 : ZMod 7)
    have e01 := ZMod.natCast_zmod_val (c01 : ZMod 7)
    have e10 := ZMod.natCast_zmod_val (c10 : ZMod 7)
    have e11 := ZMod.natCast_zmod_val (c11 : ZMod 7)
    have k := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp hW _ (List.mem_range.mpr (ZMod.val_lt (c00 : ZMod 7))))
        _ (List.mem_range.mpr (ZMod.val_lt (c01 : ZMod 7))))
          _ (List.mem_range.mpr (ZMod.val_lt (c10 : ZMod 7))))
            _ (List.mem_range.mpr (ZMod.val_lt (c11 : ZMod 7)))
    rw [e00, e01, e10, e11, hpair] at k
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_self_eq_false,
      Bool.false_eq_true, or_false] at k
    obtain ⟨⟨⟨k0, k1⟩, k2⟩, k3⟩ := k
    have dz : ∀ c : ℤ, (c : ZMod 7).val = 0 → (7 : ℤ) ∣ c := by
      intro c hc
      have : (c : ZMod 7) = 0 := by
        rw [← ZMod.natCast_zmod_val (c : ZMod 7), hc, Nat.cast_zero]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd c 7).mp this
    exact h ⟨dz _ k0, dz _ k1, dz _ k2, dz _ k3⟩
  have hNn : ‖(N0 E c00 c01 c10 c11 : C7) + (N1 E c00 c01 c10 c11 : C7) * (ιO : C7)‖ = 1 :=
    inner_norm_one hι hI hnd
  -- the norm identity
  obtain ⟨u, hu⟩ : ∃ u : C7, u = (c00 : C7) + (c01 : C7) * (ιO : C7) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : C7, v = (c10 : C7) + (c11 : C7) * (ιO : C7) := ⟨_, rfl⟩
  obtain ⟨tc, htc⟩ : ∃ s : C7, s = (E.t0 : C7) + (E.t1 : C7) * (ιO : C7) := ⟨_, rfl⟩
  have key : (u + v * (θO : C7)) * (u + v * tc - v * (θO : C7)) =
      (N0 E c00 c01 c10 c11 : C7) + (N1 E c00 c01 c10 c11 : C7) * (ιO : C7) := by
    rw [hu, hv, htc]
    simp only [N0, N1]
    push_cast
    linear_combination (-((c10 : C7) + (c11 : C7) * (ιO : C7)) ^ 2) * hθ' +
      ((c00 : C7) * (c11 : C7) * (E.t1 : C7) + (c01 : C7) ^ 2 +
        (c01 : C7) * (c10 : C7) * (E.t1 : C7) + (c01 : C7) * (c11 : C7) * (ιO : C7) * (E.t1 : C7) +
        (c01 : C7) * (c11 : C7) * (E.t0 : C7) - 2 * (c10 : C7) * (c11 : C7) * (E.n1 : C7) -
        (c11 : C7) ^ 2 * (ιO : C7) * (E.n1 : C7) - (c11 : C7) ^ 2 * (E.n0 : C7)) * hι'
  rw [← key] at hNn
  -- both factors have norm at most one
  have nι : ‖(ιO : C7)‖ ≤ 1 := mem_O7.mp ιO.2
  have nθ : ‖(θO : C7)‖ ≤ 1 := mem_O7.mp θO.2
  have nlin : ∀ a b : ℤ, ‖(a : C7) + (b : C7) * (ιO : C7)‖ ≤ 1 := by
    intro a b
    refine nle_add (norm_int_le a) ?_
    rw [norm_mul]
    exact mul_le_one₀ (norm_int_le b) (norm_nonneg _) nι
  have nu : ‖u‖ ≤ 1 := by rw [hu]; exact nlin _ _
  have nv : ‖v‖ ≤ 1 := by rw [hv]; exact nlin _ _
  have nt : ‖tc‖ ≤ 1 := by
    rw [htc]
    have h := nlin (E.t0 : ℤ) (E.t1 : ℤ)
    push_cast at h
    exact h
  have nvθ : ‖v * (θO : C7)‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ nv (norm_nonneg _) nθ
  have h1 : ‖u + v * (θO : C7)‖ ≤ 1 := nle_add nu nvθ
  have h2 : ‖u + v * tc - v * (θO : C7)‖ ≤ 1 := by
    refine Eis14.nle_sub' (nle_add nu ?_) nvθ
    rw [norm_mul]
    exact mul_le_one₀ nv (norm_nonneg _) nt
  rw [norm_mul] at hNn
  have h3 : ‖u + v * (θO : C7)‖ * ‖u + v * tc - v * (θO : C7)‖ ≤ ‖u + v * (θO : C7)‖ :=
    mul_le_of_le_one_right (norm_nonneg _) h2
  have h4 : ‖u + v * (θO : C7)‖ = 1 := le_antisymm h1 (by linarith)
  rw [hu, hv] at h4
  exact h4

end Norm

/-! ## Vanishing modulo `49` -/

section Zero

variable (E : QE) (u0 u1 u2 u3 u4 : Z49) {ιO θO : O7} (hι : ιO * ιO = -((4 : ℕ) : O7))
  (hθ : θO * θO = nO E ιO + tO E ιO * θO)

/-- **Vanishing modulo `49`.** If the value is zero in `O7/49`, the four coordinates vanish at the
digit vector (the norm forms, `q4Norm`). -/
theorem sysW_of_zero (hnf : q4Norm E = true) {z : QW E}
    (h : ψW E u0 u1 u2 u3 u4 ιO θO hι hθ z = 0) : sysW u0 u1 u2 u3 u4 z = true := by
  obtain ⟨x0, hx0⟩ : ∃ n : ℕ, n = (L5.evF u0 u1 u2 u3 u4 z.re.re).val := ⟨_, rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ n : ℕ, n = (L5.evF u0 u1 u2 u3 u4 z.re.im).val := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ n : ℕ, n = (L5.evF u0 u1 u2 u3 u4 z.im.re).val := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ n : ℕ, n = (L5.evF u0 u1 u2 u3 u4 z.im.im).val := ⟨_, rfl⟩
  have lt49 : ∀ w : Z49, w.val < 49 := fun w => by simpa using ZMod.val_lt w
  have b0 : x0 < 49 := by rw [hx0]; exact lt49 _
  have b1 : x1 < 49 := by rw [hx1]; exact lt49 _
  have b2 : x2 < 49 := by rw [hx2]; exact lt49 _
  have b3 : x3 < 49 := by rw [hx3]; exact lt49 _
  rw [ψW_coords, ιk_val, ιk_val, ιk_val, ιk_val, ← hx0, ← hx1, ← hx2, ← hx3] at h
  have h' : πk 2 ((x0 : O7) + (x1 : O7) * ιO + ((x2 : O7) + (x3 : O7) * ιO) * θO) = 0 := by
    simp only [map_add, map_mul]
    exact h
  have hn : ‖(x0 : C7) + (x1 : C7) * (ιO : C7) + ((x2 : C7) + (x3 : C7) * (ιO : C7)) *
      (θO : C7)‖ ≤ 7⁻¹ ^ 2 := by
    have h2 := πk_eq_zero.mp h'
    simp only [AddMemClass.coe_add, MulMemClass.coe_mul, Subring.coe_natCast] at h2
    exact h2
  -- a quadruple with a value of norm less than one is divisible by `7`
  have step : ∀ a b c d : ℕ, ‖(a : C7) + (b : C7) * (ιO : C7) +
      ((c : C7) + (d : C7) * (ιO : C7)) * (θO : C7)‖ < 1 → 7 ∣ a ∧ 7 ∣ b ∧ 7 ∣ c ∧ 7 ∣ d := by
    intro a b c d hab
    by_contra hne
    have h7 : ¬ ((7 : ℤ) ∣ (a : ℤ) ∧ (7 : ℤ) ∣ (b : ℤ) ∧ (7 : ℤ) ∣ (c : ℤ) ∧ (7 : ℤ) ∣ (d : ℤ)) := by
      rintro ⟨h1, h2, h3, h4⟩
      exact hne ⟨by omega, by omega, by omega, by omega⟩
    have h1 := tower_norm_one E hι hθ hnf h7
    simp only [Int.cast_natCast] at h1
    rw [h1] at hab
    exact lt_irrefl _ hab
  obtain ⟨⟨y0, hy0⟩, ⟨y1, hy1⟩, ⟨y2, hy2⟩, ⟨y3, hy3⟩⟩ :=
    step x0 x1 x2 x3 (lt_of_le_of_lt hn (by norm_num))
  have hn1 : ‖(y0 : C7) + (y1 : C7) * (ιO : C7) + ((y2 : C7) + (y3 : C7) * (ιO : C7)) *
      (θO : C7)‖ < 1 := by
    have e : (x0 : C7) + (x1 : C7) * (ιO : C7) + ((x2 : C7) + (x3 : C7) * (ιO : C7)) * (θO : C7) =
        7 * ((y0 : C7) + (y1 : C7) * (ιO : C7) + ((y2 : C7) + (y3 : C7) * (ιO : C7)) *
          (θO : C7)) := by
      rw [hy0, hy1, hy2, hy3]
      push_cast
      ring
    rw [e, norm_mul, C7.norm_seven] at hn
    by_contra hge
    push_neg at hge
    have h3 : (7⁻¹ : ℝ) * 1 ≤ 7⁻¹ * ‖(y0 : C7) + (y1 : C7) * (ιO : C7) +
        ((y2 : C7) + (y3 : C7) * (ιO : C7)) * (θO : C7)‖ :=
      mul_le_mul_of_nonneg_left hge (by norm_num)
    have h4 : (7⁻¹ : ℝ) ≤ 7⁻¹ ^ 2 := by linarith
    norm_num at h4
  obtain ⟨⟨z0, hz0⟩, ⟨z1, hz1⟩, ⟨z2, hz2⟩, ⟨z3, hz3⟩⟩ := step y0 y1 y2 y3 hn1
  have r0 : x0 = 0 := by omega
  have r1 : x1 = 0 := by omega
  have r2 : x2 = 0 := by omega
  have r3 : x3 = 0 := by omega
  rw [hx0] at r0
  rw [hx1] at r1
  rw [hx2] at r2
  rw [hx3] at r3
  simp only [sysW, (ZMod.val_eq_zero _).mp r0, (ZMod.val_eq_zero _).mp r1,
    (ZMod.val_eq_zero _).mp r2, (ZMod.val_eq_zero _).mp r3, beq_self_eq_true, Bool.and_self]

end Zero

/-! ## The lift modulo `49` over `ℂ₇` -/

theorem norm_one_of_powQ {x ξ : C7} {Q : ℕ} (hQ : Q ≠ 0) (h : x ^ Q = 1 + ξ) (hξ : ‖ξ‖ < 1) :
    ‖x‖ = 1 := by
  have h1 : ‖(1 : C7) + ξ‖ = 1 := by
    have hlt : ‖ξ‖ < ‖(1 : C7)‖ := by rwa [norm_one]
    rw [nadd_of_lt hlt, norm_one]
  have h2 : ‖x‖ ^ Q = 1 := by rw [← norm_pow, h, h1]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hQ).mp h2

/-- **The determinant-unit lift modulo `49`** (as `Mix14.du_close`, over `ℂ₇`, any `Q` prime to
`7`): an approximate solution `(XC, YC)` whose principal units `z^Q − 1` satisfy the two linear
relations of the Nahm equations modulo `49` is within `1/49` of a solution in its residue disc. -/
theorem close49 {Q : ℕ} (hQ : Nat.Coprime 7 Q) (hQ0 : Q ≠ 0) {aQ bQ dQ : ℚ} {a0 b0 d0 : ℕ}
    (ra : ‖(aQ : C7) - (a0 : C7)‖ ≤ 7⁻¹) (rb : ‖(bQ : C7) - (b0 : C7)‖ ≤ 7⁻¹)
    (rd : ‖(dQ : C7) - (d0 : C7)‖ ≤ 7⁻¹)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (ha : (aQ : C7) * m = α)
    (hb : (bQ : C7) * m = β) (hd : (dQ : C7) * m = δ)
    {x y : C7} (nx : ‖x‖ = 1) (n1x : ‖1 - x‖ = 1) (ny : ‖y‖ = 1) (n1y : ‖1 - y‖ = 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hD : ‖hessDet (aQ : C7) bQ dQ (x / (1 - x)) (y / (1 - y))‖ = 1)
    {XC YC : C7} (n1XC : ‖1 + XC‖ = 1) (n1YC : ‖1 + YC‖ = 1) {ξx ξy ξ1x ξ1y : O7}
    (ex : 1 + (ξx : C7) = (XC * (1 + XC)⁻¹) ^ Q) (ey : 1 + (ξy : C7) = (YC * (1 + YC)⁻¹) ^ Q)
    (e1x : 1 + (ξ1x : C7) = (1 - XC * (1 + XC)⁻¹) ^ Q)
    (e1y : 1 + (ξ1y : C7) = (1 - YC * (1 + YC)⁻¹) ^ Q)
    (nξx : ‖(ξx : C7)‖ ≤ 7⁻¹) (nξy : ‖(ξy : C7)‖ ≤ 7⁻¹) (nξ1x : ‖(ξ1x : C7)‖ ≤ 7⁻¹)
    (nξ1y : ‖(ξ1y : C7)‖ ≤ 7⁻¹)
    (nl1 : ‖(ξ1x : C7) - (a0 : C7) * ξx - (b0 : C7) * ξy‖ ≤ 7⁻¹ ^ 2)
    (nl2 : ‖(ξ1y : C7) - (b0 : C7) * ξx - (d0 : C7) * ξy‖ ≤ 7⁻¹ ^ 2)
    (cX : ‖x / (1 - x) - XC‖ < 1) (cY : ‖y / (1 - y) - YC‖ < 1) :
    ‖x / (1 - x) - XC‖ ≤ 7⁻¹ ^ 2 ∧ ‖y / (1 - y) - YC‖ ≤ 7⁻¹ ^ 2 := by
  obtain ⟨xp, hxp⟩ : ∃ c : C7, c = XC * (1 + XC)⁻¹ := ⟨_, rfl⟩
  obtain ⟨yp, hyp⟩ : ∃ c : C7, c = YC * (1 + YC)⁻¹ := ⟨_, rfl⟩
  rw [← hxp] at ex e1x
  rw [← hyp] at ey e1y
  have hξx1 : ‖(ξx : C7)‖ < 1 := lt_of_le_of_lt nξx (by norm_num)
  have hξy1 : ‖(ξy : C7)‖ < 1 := lt_of_le_of_lt nξy (by norm_num)
  have hξ1x1 : ‖(ξ1x : C7)‖ < 1 := lt_of_le_of_lt nξ1x (by norm_num)
  have hξ1y1 : ‖(ξ1y : C7)‖ < 1 := lt_of_le_of_lt nξ1y (by norm_num)
  have nxp : ‖xp‖ = 1 := norm_one_of_powQ hQ0 ex.symm hξx1
  have nyp : ‖yp‖ = 1 := norm_one_of_powQ hQ0 ey.symm hξy1
  have n1xp : ‖1 - xp‖ = 1 := norm_one_of_powQ hQ0 e1x.symm hξ1x1
  have n1yp : ‖1 - yp‖ = 1 := norm_one_of_powQ hQ0 e1y.symm hξ1y1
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
  -- the defects of the approximate solution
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
  obtain ⟨-, l1e⟩ := Eis14.eta_lin hQ h1xp0 lt1 E10 nξx nξy nξ1x ex ey e1x
  obtain ⟨-, l2e⟩ := Eis14.eta_lin hQ h1yp0 lt2 E20 nξx nξy nξ1y ex ey e1y
  -- the linear relations
  have prod7 : ∀ {u v : C7}, ‖u‖ ≤ 7⁻¹ → ‖v‖ ≤ 7⁻¹ → ‖u * v‖ ≤ 7⁻¹ ^ 2 := by
    intro u v hu hv
    rw [norm_mul, sq]
    exact mul_le_mul hu hv (norm_nonneg _) (by norm_num)
  have hm1 : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one hm
  have L1 : ‖(α : C7) * ξx + (β : C7) * ξy - (m : C7) * ξ1x‖ ≤ 7⁻¹ ^ 2 := by
    have e : (α : C7) * ξx + (β : C7) * ξy - (m : C7) * ξ1x =
        -(m : C7) * (((ξ1x : C7) - (a0 : C7) * ξx - (b0 : C7) * ξy) -
          ((aQ : C7) - (a0 : C7)) * ξx - ((bQ : C7) - (b0 : C7)) * ξy) := by
      rw [← ha, ← hb]
      ring
    rw [e, norm_mul, norm_neg, hm1, one_mul]
    exact Eis14.nle_sub' (Eis14.nle_sub' nl1 (prod7 ra nξx)) (prod7 rb nξy)
  have L2 : ‖(β : C7) * ξx + (δ : C7) * ξy - (m : C7) * ξ1y‖ ≤ 7⁻¹ ^ 2 := by
    have e : (β : C7) * ξx + (δ : C7) * ξy - (m : C7) * ξ1y =
        -(m : C7) * (((ξ1y : C7) - (b0 : C7) * ξx - (d0 : C7) * ξy) -
          ((bQ : C7) - (b0 : C7)) * ξx - ((dQ : C7) - (d0 : C7)) * ξy) := by
      rw [← hb, ← hd]
      ring
    rw [e, norm_mul, norm_neg, hm1, one_mul]
    exact Eis14.nle_sub' (Eis14.nle_sub' nl2 (prod7 rb nξx)) (prod7 rd nξy)
  have hQn : ‖((Q : ℕ) : C7)‖ = 1 := C7.norm_natCast_eq_one hQ
  have nη1 : ‖η1‖ ≤ 7⁻¹ ^ 2 := by
    have h := nle_add l1e L1
    rw [sub_add_cancel, norm_mul, hQn, one_mul] at h
    exact h
  have nη2 : ‖η2‖ ≤ 7⁻¹ ^ 2 := by
    have h := nle_add l2e L2
    rw [sub_add_cancel, norm_mul, hQn, one_mul] at h
    exact h
  -- the approximate solution solves the Nahm equations modulo `49`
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

/-! ## The quartic point -/

section Quartic

variable (E : QE)

theorem lift_spec (h : q4Lift E = true) :
    invOKW (1 + XpW E) = true ∧ invOKW (1 + YpW E) = true ∧
    dv1W (uxW E) = true ∧ dv1W (uyW E) = true ∧ dv1W (u1xW E) = true ∧ dv1W (u1yW E) = true ∧
    dv2W (u1xW E - uxW E - cW (L5.const ((6 : ℕ) : Z49)) * uyW E) = true ∧
    dv2W (u1yW E - cW (L5.const ((6 : ℕ) : Z49)) * uxW E - cW (L5.const (E.d0 : Z49)) * uyW E) =
      true := by
  unfold q4Lift at h
  simp only [Bool.and_eq_true, and_assoc] at h
  exact h

theorem invOKW_spec {z : QW E} (h : invOKW z = true) : z * invW z = 1 := by
  unfold invOKW at h
  exact beq_iff_eq.mp h

/-- **The lift modulo `49`** (`q4Lift`): a determinant-unit point in the residue disc of
`(X', Y')` is within `1/49` of it. -/
theorem q4_close {ιO θO : O7} (hι : ιO * ιO = -((4 : ℕ) : O7)) (hθ : θO * θO = nO E ιO + tO E ιO * θO)
    (hok : q4Lift E = true) {bQ dQ : ℚ} (ib : Nat.Coprime 7 bQ.den)
    (idd : Nat.Coprime 7 dQ.den) (db : (qmod 2 bQ).val % 7 = 6)
    (dd : (qmod 2 dQ).val % 7 = E.d0)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (ha : ((1 : ℚ) : C7) * m = α)
    (hb : (bQ : C7) * m = β) (hd : (dQ : C7) * m = δ)
    {x y : C7} (nx : ‖x‖ = 1) (n1x : ‖1 - x‖ = 1) (ny : ‖y‖ = 1) (n1y : ‖1 - y‖ = 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hD : ‖hessDet ((1 : ℚ) : C7) bQ dQ (x / (1 - x)) (y / (1 - y))‖ = 1)
    (cX : ‖x / (1 - x) - ((mkO E.X ιO θO : O7) : C7)‖ < 1)
    (cY : ‖y / (1 - y) - ((mkO E.Y ιO θO : O7) : C7)‖ < 1) :
    ‖x / (1 - x) - ((mkO E.X ιO θO : O7) : C7)‖ ≤ 7⁻¹ ^ 2 ∧
      ‖y / (1 - y) - ((mkO E.Y ιO θO : O7) : C7)‖ ≤ 7⁻¹ ^ 2 := by
  obtain ⟨i1X, i1Y, jx, jy, j1x, j1y, l1, l2⟩ := lift_spec E hok
  obtain ⟨XC, hXC⟩ : ∃ c : C7, c = ((mkO E.X ιO θO : O7) : C7) := ⟨_, rfl⟩
  obtain ⟨YC, hYC⟩ : ∃ c : C7, c = ((mkO E.Y ιO θO : O7) : C7) := ⟨_, rfl⟩
  rw [← hXC] at cX ⊢
  rw [← hYC] at cY ⊢
  -- the census point modulo `49`
  have R1 := R2g_oneCW E 0 0 0 0 0 hι hθ
  have RX : R2g (ψW E 0 0 0 0 0 ιO θO hι hθ) (XpW E) XC := by
    rw [hXC]
    exact R2g_mkW E 0 0 0 0 0 hι hθ E.X
  have RY : R2g (ψW E 0 0 0 0 0 ιO θO hι hθ) (YpW E) YC := by
    rw [hYC]
    exact R2g_mkW E 0 0 0 0 0 hι hθ E.Y
  have hiX := invOKW_spec E i1X
  have hiY := invOKW_spec E i1Y
  have R1X := R2g_addCW E 0 0 0 0 0 hι hθ R1 RX
  have R1Y := R2g_addCW E 0 0 0 0 0 hι hθ R1 RY
  have n1XC : ‖1 + XC‖ = 1 := R1X.norm_eq_one hiX
  have n1YC : ‖1 + YC‖ = 1 := R1Y.norm_eq_one hiY
  have Rxp : R2g (ψW E 0 0 0 0 0 ιO θO hι hθ) (xpW E) (XC * (1 + XC)⁻¹) :=
    R2g_mulCW E 0 0 0 0 0 hι hθ RX (R1X.inv hiX)
  have Ryp : R2g (ψW E 0 0 0 0 0 ιO θO hι hθ) (ypW E) (YC * (1 + YC)⁻¹) :=
    R2g_mulCW E 0 0 0 0 0 hι hθ RY (R1Y.inv hiY)
  -- the principal units
  obtain ⟨ξx, hξx, πξx⟩ := R2g_subCW E 0 0 0 0 0 hι hθ (R2g_p2400W E 0 0 0 0 0 hι hθ Rxp) R1
  obtain ⟨ξy, hξy, πξy⟩ := R2g_subCW E 0 0 0 0 0 hι hθ (R2g_p2400W E 0 0 0 0 0 hι hθ Ryp) R1
  obtain ⟨ξ1x, hξ1x, πξ1x⟩ := R2g_subCW E 0 0 0 0 0 hι hθ
    (R2g_p2400W E 0 0 0 0 0 hι hθ (R2g_subCW E 0 0 0 0 0 hι hθ R1 Rxp)) R1
  obtain ⟨ξ1y, hξ1y, πξ1y⟩ := R2g_subCW E 0 0 0 0 0 hι hθ
    (R2g_p2400W E 0 0 0 0 0 hι hθ (R2g_subCW E 0 0 0 0 0 hι hθ R1 Ryp)) R1
  have nξx : ‖(ξx : C7)‖ ≤ 7⁻¹ := norm_dv1W E 0 0 0 0 0 hι hθ jx πξx
  have nξy : ‖(ξy : C7)‖ ≤ 7⁻¹ := norm_dv1W E 0 0 0 0 0 hι hθ jy πξy
  have nξ1x : ‖(ξ1x : C7)‖ ≤ 7⁻¹ := norm_dv1W E 0 0 0 0 0 hι hθ j1x πξ1x
  have nξ1y : ‖(ξ1y : C7)‖ ≤ 7⁻¹ := norm_dv1W E 0 0 0 0 0 hι hθ j1y πξ1y
  -- (`abel`, not `ring`: `ring` would expand the binomial `(1 - X')²⁴⁰⁰`)
  have ex : 1 + (ξx : C7) = (XC * (1 + XC)⁻¹) ^ 2400 := by rw [hξx]; abel
  have ey : 1 + (ξy : C7) = (YC * (1 + YC)⁻¹) ^ 2400 := by rw [hξy]; abel
  have e1x : 1 + (ξ1x : C7) = (1 - XC * (1 + XC)⁻¹) ^ 2400 := by rw [hξ1x]; abel
  have e1y : 1 + (ξ1y : C7) = (1 - YC * (1 + YC)⁻¹) ^ 2400 := by rw [hξ1y]; abel
  -- the linear relations of the census
  have Rξx : R2g (ψW E 0 0 0 0 0 ιO θO hι hθ) (uxW E) (ξx : C7) := ⟨ξx, rfl, πξx⟩
  have Rξy : R2g (ψW E 0 0 0 0 0 ιO θO hι hθ) (uyW E) (ξy : C7) := ⟨ξy, rfl, πξy⟩
  have Rξ1x : R2g (ψW E 0 0 0 0 0 ιO θO hι hθ) (u1xW E) (ξ1x : C7) := ⟨ξ1x, rfl, πξ1x⟩
  have Rξ1y : R2g (ψW E 0 0 0 0 0 ιO θO hι hθ) (u1yW E) (ξ1y : C7) := ⟨ξ1y, rfl, πξ1y⟩
  obtain ⟨z1, hz1, πz1⟩ := R2g_subCW E 0 0 0 0 0 hι hθ (R2g_subCW E 0 0 0 0 0 hι hθ Rξ1x Rξx)
    (R2g_mulCW E 0 0 0 0 0 hι hθ (R2g_natW E 0 0 0 0 0 hι hθ 6) Rξy)
  obtain ⟨z2, hz2, πz2⟩ := R2g_subCW E 0 0 0 0 0 hι hθ
    (R2g_subCW E 0 0 0 0 0 hι hθ Rξ1y (R2g_mulCW E 0 0 0 0 0 hι hθ (R2g_natW E 0 0 0 0 0 hι hθ 6) Rξx))
    (R2g_mulCW E 0 0 0 0 0 hι hθ (R2g_natW E 0 0 0 0 0 hι hθ E.d0) Rξy)
  have nl1 := norm_dv2W E 0 0 0 0 0 hι hθ l1 πz1
  have nl2 := norm_dv2W E 0 0 0 0 0 hι hθ l2 πz2
  rw [hz1] at nl1
  rw [hz2] at nl2
  have nl1' : ‖(ξ1x : C7) - ((1 : ℕ) : C7) * ξx - ((6 : ℕ) : C7) * ξy‖ ≤ 7⁻¹ ^ 2 := by
    rw [Nat.cast_one, one_mul]
    exact nl1
  have ra : ‖((1 : ℚ) : C7) - ((1 : ℕ) : C7)‖ ≤ 7⁻¹ := by
    rw [Rat.cast_one, Nat.cast_one, sub_self, norm_zero]
    norm_num
  have rb : ‖(bQ : C7) - ((6 : ℕ) : C7)‖ ≤ 7⁻¹ := rat_close_digit ib db
  have rd : ‖(dQ : C7) - ((E.d0 : ℕ) : C7)‖ ≤ 7⁻¹ := rat_close_digit idd dd
  exact close49 (by norm_num : Nat.Coprime 7 2400) (by norm_num) ra rb rd hm ha hb hd nx n1x ny
    n1y E1 E2 hD n1XC n1YC ex ey e1x e1y nξx nξy nξ1x nξ1y nl1' nl2 cX cY

theorem q4OK_spec (h : q4OK E = true) :
    q4Norm E = true ∧ q4Lift E = true ∧ q4Final E = true := by
  unfold q4OK at h
  simp only [Bool.and_eq_true, and_assoc] at h
  exact h

set_option maxHeartbeats 2000000 in
/-- **The quartic point is excluded** (Section 11.4): no determinant-unit point with
`Ψ₁ = rD³` and `Ψ₂ = 0` lies in the residue disc of the lift `(X', Y')`, for rational
`b, d, B, C, r` with the residues `6, d₀, 4, C₀, 1` of the entry and `a = 1`. -/
theorem quartic_false {ιO θO : O7} (hι : ιO * ιO = -((4 : ℕ) : O7)) (hθ : θO * θO = nO E ιO + tO E ιO * θO)
    (hE : q4OK E = true) {bQ dQ BQ CQ rQ : ℚ} (ib : Nat.Coprime 7 bQ.den) (idd : Nat.Coprime 7 dQ.den)
    (iB : Nat.Coprime 7 BQ.den) (iC : Nat.Coprime 7 CQ.den) (ir : Nat.Coprime 7 rQ.den)
    (db : (qmod 2 bQ).val % 7 = 6) (dd : (qmod 2 dQ).val % 7 = E.d0)
    (dB : (qmod 2 BQ).val % 7 = 4) (dC : (qmod 2 CQ).val % 7 = E.C0)
    (dr : (qmod 2 rQ).val % 7 = 1)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (ha : ((1 : ℚ) : C7) * m = α)
    (hb : (bQ : C7) * m = β) (hd : (dQ : C7) * m = δ)
    {x y : C7} (nx : ‖x‖ = 1) (n1x : ‖1 - x‖ = 1) (ny : ‖y‖ = 1) (n1y : ‖1 - y‖ = 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hD : ‖hessDet ((1 : ℚ) : C7) bQ dQ (x / (1 - x)) (y / (1 - y))‖ = 1)
    (cX : ‖x / (1 - x) - ((mkO E.X ιO θO : O7) : C7)‖ < 1)
    (cY : ‖y / (1 - y) - ((mkO E.Y ιO θO : O7) : C7)‖ < 1)
    (h1 : Psi ((1 : ℚ) : C7) bQ dQ BQ CQ (x / (1 - x)) (y / (1 - y)) 1 =
      (rQ : C7) * hessDet ((1 : ℚ) : C7) bQ dQ (x / (1 - x)) (y / (1 - y)) ^ 3)
    (h2 : Psi ((1 : ℚ) : C7) bQ dQ BQ CQ (x / (1 - x)) (y / (1 - y)) 2 = 0) : False := by
  obtain ⟨hnf, hlift, hfin⟩ := q4OK_spec E hE
  obtain ⟨cX2, cY2⟩ := q4_close E hι hθ hlift ib idd db dd hm ha hb hd nx n1x ny n1y E1 E2 hD cX cY
  -- the digit vector
  obtain ⟨u0, hu0⟩ : ∃ u : Z49, u = ((dig2 rQ : ℕ) : Z49) := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ u : Z49, u = ((dig2 bQ : ℕ) : Z49) := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u : Z49, u = ((dig2 dQ : ℕ) : Z49) := ⟨_, rfl⟩
  obtain ⟨u3, hu3⟩ : ∃ u : Z49, u = ((dig2 BQ : ℕ) : Z49) := ⟨_, rfl⟩
  obtain ⟨u4, hu4⟩ : ∃ u : Z49, u = ((dig2 CQ : ℕ) : Z49) := ⟨_, rfl⟩
  -- the values modulo `49`
  have RXa : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (XpW E) (x / (1 - x)) :=
    close_R2g (R2g_mkW E u0 u1 u2 u3 u4 hι hθ E.X) cX2
  have RYa : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (YpW E) (y / (1 - y)) :=
    close_R2g (R2g_mkW E u0 u1 u2 u3 u4 hι hθ E.Y) cY2
  have Ra : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (cW (L5.const ((1 : ℕ) : Z49)))
      ((1 : ℚ) : C7) := (R2g_natW E u0 u1 u2 u3 u4 hι hθ 1).congr_val (by rw [Nat.cast_one, Rat.cast_one])
  have Rr : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (cW (prW E)) (rQ : C7) :=
    ψW_par E u0 u1 u2 u3 u4 hι hθ ir dr 0 (by rw [L5.evF_eps0, hu0])
  have Rb : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (cW (pbW E)) (bQ : C7) :=
    ψW_par E u0 u1 u2 u3 u4 hι hθ ib db 1 (by rw [L5.evF_eps1, hu1])
  have Rd : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (cW (pdW E)) (dQ : C7) :=
    ψW_par E u0 u1 u2 u3 u4 hι hθ idd dd 2 (by rw [L5.evF_eps2, hu2])
  have RB : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (cW (pBW E)) (BQ : C7) :=
    ψW_par E u0 u1 u2 u3 u4 hι hθ iB dB 3 (by rw [L5.evF_eps3, hu3])
  have RC : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (cW (pCW E)) (CQ : C7) :=
    ψW_par E u0 u1 u2 u3 u4 hι hθ iC dC 4 (by rw [L5.evF_eps4, hu4])
  have Rbb : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (cW (pbW E * pbW E)) ((bQ : C7) * (bQ : C7)) :=
    R2g_cW_mul E u0 u1 u2 u3 u4 hι hθ Rb Rb
  -- the thirty universal variables
  have hR : ∀ i, R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) ((vtabW E).getD i 0)
      (Top5.uval5 ((1 : ℚ) : C7) (bQ : C7) (dQ : C7) (BQ : C7) (CQ : C7) (x / (1 - x))
        (y / (1 - y)) i) := by
    intro i
    by_cases hi : i < 30
    · have e : (vtabW E).getD i 0 = uvW E i := Brg14.getD_map_range _ _ hi
      rw [e]
      unfold uvW Top5.uval5
      split_ifs
      · exact (R2g_subCW E u0 u1 u2 u3 u4 hι hθ (R2g_mulCW E u0 u1 u2 u3 u4 hι hθ (R2g_addCW E u0 u1 u2 u3 u4 hι hθ Ra RXa)
          (R2g_addCW E u0 u1 u2 u3 u4 hι hθ Rd RYa)) Rbb).congr_val (by rw [hessDet]; ring)
      · exact R2g_addCW E u0 u1 u2 u3 u4 hι hθ Rd RYa
      · exact R2g_negCW E u0 u1 u2 u3 u4 hι hθ Rb
      · exact R2g_addCW E u0 u1 u2 u3 u4 hι hθ Ra RXa
      · exact RB
      · exact RC
      · exact (R2g_hornW E u0 u1 u2 u3 u4 hι hθ RXa _).congr_val
          (Calc.evalP_eq_hornerVal _ _).symm
      · exact (R2g_hornW E u0 u1 u2 u3 u4 hι hθ RYa _).congr_val
          (Calc.evalP_eq_hornerVal _ _).symm
      · exact R2g_zeroW E u0 u1 u2 u3 u4 hι hθ
    · have hl : (vtabW E).length ≤ i := by
        simp only [vtabW, List.length_map, List.length_range]
        omega
      have e : (vtabW E).getD i 0 = 0 := List.getD_eq_default _ _ hl
      have e2 : Top5.uval5 ((1 : ℚ) : C7) (bQ : C7) (dQ : C7) (BQ : C7) (CQ : C7) (x / (1 - x))
          (y / (1 - y)) i = 0 := by
        unfold Top5.uval5
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [e, e2]
      exact R2g_zeroW E u0 u1 u2 u3 u4 hι hθ
  have hR' : ∀ i, ∃ z : O7, (z : C7) = Top5.uval5 ((1 : ℚ) : C7) (bQ : C7) (dQ : C7) (BQ : C7)
      (CQ : C7) (x / (1 - x)) (y / (1 - y)) i ∧
        πk 2 z = ψW E u0 u1 u2 u3 u4 ιO θO hι hθ ((vtabW E).getD i 0) := hR
  choose w hw hπ using hR'
  have hD0 : hessDet ((1 : ℚ) : C7) bQ dQ (x / (1 - x)) (y / (1 - y)) ≠ 0 :=
    Brg14.ne_zero_of_norm_one hD
  -- `Ψⱼ` modulo `49`
  have val : ∀ j, j ∈ [1, 2, 3, 4] → R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (VjW E j)
      (Psi ((1 : ℚ) : C7) bQ dQ BQ CQ (x / (1 - x)) (y / (1 - y)) j) := by
    intro j hj
    have hint := int_psiLit hj
    have hv := ψW_evalW E u0 u1 u2 u3 u4 hι hθ (fun i => (vtabW E).getD i 0) w hπ
      (BP.psiLit j) 0 0 hint (by rw [map_zero, map_zero])
    refine ⟨evalO w (BP.psiLit j), ?_, ?_⟩
    · rw [coe_evalO w _ hint]
      have e : (fun i => ((w i : O7) : C7)) = Top5.uval5 ((1 : ℚ) : C7) (bQ : C7) (dQ : C7)
          (BQ : C7) (CQ : C7) (x / (1 - x)) (y / (1 - y)) := funext hw
      rw [e, Div14.eval_psiLit' hj, Wt22.eval_psi4 hD0 hj]
    · show πk 2 (evalO w (BP.psiLit j)) =
        ψW E u0 u1 u2 u3 u4 ιO θO hι hθ (evalW (fun i => (vtabW E).getD i 0) 0 (BP.psiLit j))
      rw [hv, zero_add]
  have RD : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (uvW E 2)
      (hessDet ((1 : ℚ) : C7) bQ dQ (x / (1 - x)) (y / (1 - y))) := by
    have h := hR 2
    have e : (vtabW E).getD 2 0 = uvW E 2 := Brg14.getD_map_range _ _ (by norm_num)
    rwa [e, Top5.uv2] at h
  have RF0 : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (F0W E) 0 := by
    have h := R2g_subCW E u0 u1 u2 u3 u4 hι hθ (val 1 (by decide))
      (R2g_mulCW E u0 u1 u2 u3 u4 hι hθ (R2g_mulCW E u0 u1 u2 u3 u4 hι hθ (R2g_mulCW E u0 u1 u2 u3 u4 hι hθ Rr RD) RD) RD)
    unfold F0W
    refine h.congr_val ?_
    rw [h1]
    ring
  have RF1 : R2g (ψW E u0 u1 u2 u3 u4 ιO θO hι hθ) (VjW E 2) 0 :=
    (val 2 (by decide)).congr_val h2
  have z0 : ψW E u0 u1 u2 u3 u4 ιO θO hι hθ (F0W E) = 0 := by
    rw [← RF0.πk_of (z := 0) (by rw [ZeroMemClass.coe_zero]), map_zero]
  have z1 : ψW E u0 u1 u2 u3 u4 ιO θO hι hθ (VjW E 2) = 0 := by
    rw [← RF1.πk_of (z := 0) (by rw [ZeroMemClass.coe_zero]), map_zero]
  have s0 := sysW_of_zero E u0 u1 u2 u3 u4 hι hθ hnf z0
  have s1 := sysW_of_zero E u0 u1 u2 u3 u4 hι hθ hnf z1
  -- the verdict
  unfold q4Final q4FinalAux at hfin
  simp only [List.all_eq_true] at hfin
  have h := hfin (dig2 rQ) (List.mem_range.mpr (dig2_lt rQ)) (dig2 bQ)
    (List.mem_range.mpr (dig2_lt bQ)) (dig2 dQ) (List.mem_range.mpr (dig2_lt dQ)) (dig2 BQ)
    (List.mem_range.mpr (dig2_lt BQ)) (dig2 CQ) (List.mem_range.mpr (dig2_lt CQ))
  rw [← hu0, ← hu1, ← hu2, ← hu3, ← hu4] at h
  simp only [s0, s1, Bool.and_self, Bool.not_true, Bool.false_eq_true] at h

end Quartic

end NahmDR.Q4
