import NahmDR.Cen14Q
import NahmDR.Brg14a

/-!
# The census at quadratic centres: from the computed checks to statements (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
`Cen14Q.checkQ` computes in `QT = T[θ]`, `θ² = -h₀ - h₁θ`. For a root `θO ∈ O7` of
`h = x² + h₁x + h₀` (either root) this file turns its checks into statements about series over
`O7`:

* `qhom`: a hom `φ : T → Rₖ` and a root `θₖ` of `θ² = n + tθ` give `T[θ] → Rₖ`; `ψ3Q`, `ψ2Q` at a
  digit vector send `θ ↦ θO`, and the value of `z` is the residue of the lift `x + yθO` of its
  coordinates (`ψ3Q_lift`, `ψ2Q_lift`);
* `R2g`: the value relation of `Brg14a.R2` over any ring (`R2toG` embeds `T`);
* norms: `M7` of both coordinates bounds the lift (`norm_ψ3Q`, `norm_ψ2Q`); the norm form
  `(x + yθO)(x + yθO') = x² - h₁xy + h₀y²`, `θO' = -h₁ - θO` (`norm_form`), gives
  `‖x + yθO‖ = 1` when it is prime to `7` (`norm_one_of_nf`); with `nfOK` this gives units
  (`unitQ_spec`) and the dichotomy `≤ 7⁻³` or `= 7⁻²` for remainders divisible by `49`
  (`norm_49`, `hc_T2`, `hc_Tr`);
* `evalP = Cen14.evalR` (`evalP_eq`), the blocks (`Rep_blockQ`), the hats (`hatQ`);
* `checkQ_spec`, `killQ_spec`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra NahmDR.Mod14
  NahmDR.Img14 NahmDR.Curve14 NahmDR.Jet14 NahmDR.Cen14 NahmDR.Cen14Q NahmDR.Brg14

namespace NahmDR.Brg14Q

/-! ## Homomorphisms out of `T[θ]` -/

/-- Ring homomorphisms `A → Rₖ` with the instance path of the generic lemmas (`Mod14.Rep`, `R2g`):
writing `T[θ] →+* Rₖ` directly would pick the semiring instance of `QuadraticAlgebra` instead. -/
abbrev QHom (A : Type) [CommRing A] (k : ℕ) : Type := A →+* Rk k

/-- The value `φ(x) + φ(y)θₖ` of `x + yθ`. -/
def qfun {k : ℕ} {n t : T} (φ : T →+* Rk k) (θk : Rk k) (z : QT n t) : Rk k :=
  φ z.re + φ z.im * θk

section QFun

variable {k : ℕ} {n t : T} (φ : T →+* Rk k) (θk : Rk k)

theorem qfun_one : qfun φ θk (1 : QT n t) = 1 := by
  unfold qfun
  rw [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_one, map_zero, zero_mul, add_zero]

theorem qfun_zero : qfun φ θk (0 : QT n t) = 0 := by
  unfold qfun
  rw [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, map_zero, zero_mul, add_zero]

theorem qfun_add (z w : QT n t) : qfun φ θk (z + w) = qfun φ θk z + qfun φ θk w := by
  unfold qfun
  rw [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add, map_add]
  ring

theorem qfun_mul (hθ : θk * θk = φ n + φ t * θk) (z w : QT n t) :
    qfun φ θk (z * w) = qfun φ θk z * qfun φ θk w := by
  unfold qfun
  rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  simp only [map_add, map_mul]
  linear_combination (-(φ z.im * φ w.im)) * hθ

end QFun

/-- `T[θ] → Rₖ` from `φ : T → Rₖ` and a root `θₖ` of `θ² = n + tθ`. -/
def qhom {k : ℕ} {n t : T} (φ : T →+* Rk k) (θk : Rk k) (hθ : θk * θk = φ n + φ t * θk) :
    QHom (QT n t) k where
  toFun := qfun φ θk
  map_one' := qfun_one φ θk
  map_mul' := qfun_mul φ θk hθ
  map_zero' := qfun_zero φ θk
  map_add' := qfun_add φ θk

theorem qhom_apply {k : ℕ} {n t : T} (φ : T →+* Rk k) (θk : Rk k)
    (hθ : θk * θk = φ n + φ t * θk) (z : QT n t) : qhom φ θk hθ z = φ z.re + φ z.im * θk := rfl

/-! ## Values modulo `49` over any ring -/

/-- `j` gives the value `c` modulo `49` under `ψ` (`Brg14a.R2` over any ring). -/
def R2g {A : Type*} [CommRing A] (ψ : A →+* Rk 2) (j : A) (c : C7) : Prop :=
  ∃ z : O7, (z : C7) = c ∧ πk 2 z = ψ j

namespace R2g

variable {A : Type*} [CommRing A] {ψ : A →+* Rk 2}

theorem add {j j' : A} {c c' : C7} (h : R2g ψ j c) (h' : R2g ψ j' c') :
    R2g ψ (j + j') (c + c') := by
  obtain ⟨z, hz, hπ⟩ := h
  obtain ⟨z', hz', hπ'⟩ := h'
  exact ⟨z + z', by rw [AddMemClass.coe_add, hz, hz'], by rw [map_add, map_add, hπ, hπ']⟩

theorem sub {j j' : A} {c c' : C7} (h : R2g ψ j c) (h' : R2g ψ j' c') :
    R2g ψ (j - j') (c - c') := by
  obtain ⟨z, hz, hπ⟩ := h
  obtain ⟨z', hz', hπ'⟩ := h'
  exact ⟨z - z', by rw [AddSubgroupClass.coe_sub, hz, hz'], by rw [map_sub, map_sub, hπ, hπ']⟩

theorem mul {j j' : A} {c c' : C7} (h : R2g ψ j c) (h' : R2g ψ j' c') :
    R2g ψ (j * j') (c * c') := by
  obtain ⟨z, hz, hπ⟩ := h
  obtain ⟨z', hz', hπ'⟩ := h'
  exact ⟨z * z', by rw [MulMemClass.coe_mul, hz, hz'], by rw [map_mul, map_mul, hπ, hπ']⟩

theorem neg {j : A} {c : C7} (h : R2g ψ j c) : R2g ψ (-j) (-c) := by
  obtain ⟨z, hz, hπ⟩ := h
  exact ⟨-z, by rw [NegMemClass.coe_neg, hz], by rw [map_neg, map_neg, hπ]⟩

theorem pow {j : A} {c : C7} (h : R2g ψ j c) (n : ℕ) : R2g ψ (j ^ n) (c ^ n) := by
  obtain ⟨z, hz, hπ⟩ := h
  exact ⟨z ^ n, by rw [SubmonoidClass.coe_pow, hz], by rw [map_pow, map_pow, hπ]⟩

theorem one : R2g ψ 1 1 := ⟨1, OneMemClass.coe_one _, by rw [map_one, map_one]⟩

theorem congr_val {j : A} {c c' : C7} (h : R2g ψ j c) (e : c = c') : R2g ψ j c' := e ▸ h

/-- A residue that is invertible modulo `49` belongs to a value of norm one. -/
theorem norm_eq_one {j ji : A} {c : C7} (h : R2g ψ j c) (hji : j * ji = 1) : ‖c‖ = 1 := by
  obtain ⟨z, hz, hπ⟩ := h
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (ψ ji)
  have hw' : πk 2 w = ψ ji := hw
  have h1 : πk 2 (z * w) = πk 2 1 := by
    rw [map_mul, hπ, hw', ← map_mul, hji, map_one, map_one]
  rw [πk_eq, MulMemClass.coe_mul, OneMemClass.coe_one] at h1
  have hlt : ‖(z : C7) * (w : C7) - 1‖ < ‖(1 : C7)‖ := by
    rw [norm_one]
    exact lt_of_le_of_lt h1 (by norm_num)
  have hzw : ‖(z : C7) * (w : C7)‖ = 1 := by
    have e := nadd_of_lt hlt
    have e2 : (1 : C7) + ((z : C7) * (w : C7) - 1) = (z : C7) * (w : C7) := by ring
    rw [e2, norm_one] at e
    exact e
  have nz : ‖(z : C7)‖ ≤ 1 := mem_O7.mp z.2
  have nw : ‖(w : C7)‖ ≤ 1 := mem_O7.mp w.2
  rw [norm_mul] at hzw
  have hle : ‖(z : C7)‖ * ‖(w : C7)‖ ≤ ‖(z : C7)‖ := mul_le_of_le_one_right (norm_nonneg _) nw
  rw [← hz]
  exact le_antisymm nz (by linarith)

/-- **Inverses.** -/
theorem inv {j ji : A} {c : C7} (h : R2g ψ j c) (hji : j * ji = 1) : R2g ψ ji c⁻¹ := by
  have hc1 : ‖c‖ = 1 := h.norm_eq_one hji
  obtain ⟨z, hz, hπ⟩ := h
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc1
    exact zero_ne_one hc1
  obtain ⟨zi, hzi⟩ : ∃ zi : O7, (zi : C7) = c⁻¹ :=
    ⟨⟨c⁻¹, mem_O7.mpr (by rw [norm_inv, hc1, inv_one])⟩, rfl⟩
  have e1 : zi * z = 1 := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, hzi, hz, OneMemClass.coe_one]
    exact inv_mul_cancel₀ hc0
  refine ⟨zi, hzi, ?_⟩
  have h2 : πk 2 zi * ψ j = 1 := by rw [← hπ, ← map_mul, e1, map_one]
  have h3 : ψ j * ψ ji = 1 := by rw [← map_mul, hji, map_one]
  calc πk 2 zi = πk 2 zi * (ψ j * ψ ji) := by rw [h3, mul_one]
    _ = (πk 2 zi * ψ j) * ψ ji := by ring
    _ = ψ ji := by rw [h2, one_mul]

/-- The witness is any element with the value. -/
theorem πk_of {j : A} {c : C7} (h : R2g ψ j c) {z : O7} (hz : (z : C7) = c) : πk 2 z = ψ j := by
  obtain ⟨z', hz', hπ⟩ := h
  have e : z = z' := Subtype.ext (hz.trans hz'.symm)
  rw [e, hπ]

/-- The value lies in the closed unit disc. -/
theorem norm_le {j : A} {c : C7} (h : R2g ψ j c) : ‖c‖ ≤ 1 := by
  obtain ⟨z, hz, -⟩ := h
  rw [← hz]
  exact mem_O7.mp z.2

/-- An exponent in `ℤ₇` with the value. -/
theorem ιZ_of {j : A} {e : ℤ_[7]} (h : R2g ψ j (ιC e)) : πk 2 (ιZ e) = ψ j := h.πk_of rfl

end R2g

/-- Products in `T[θ]` as the census writes them. -/
theorem R2g_mulQ {n t : T} {ψ : QHom (QT n t) 2} {j j' : QT n t} {c c' : C7} (h : R2g ψ j c)
    (h' : R2g ψ j' c') : R2g ψ (j * j') (c * c') :=
  h.mul h'

/-- `z⁴⁸` by squaring has the value `c⁴⁸`. -/
theorem R2g_p48 {n t : T} {ψ : QHom (QT n t) 2} {z : QT n t} {c : C7} (h : R2g ψ z c) :
    R2g ψ (p48 z) (c ^ 48) := by
  have h3 := R2g_mulQ (R2g_mulQ h h) h
  have h6 := R2g_mulQ h3 h3
  have h12 := R2g_mulQ h6 h6
  have h24 := R2g_mulQ h12 h12
  have h48 := R2g_mulQ h24 h24
  exact h48.congr_val (by ring)

/-! ## The evaluations at a root `θO` -/

section Root

variable (E : EntQ) (θO : O7) (hθ : θO * θO = -(E.h0 : O7) - (E.h1 : O7) * θO)

theorem ψ3_nE (u : U5) : ψ3 u (nE E) = -πk 3 (E.h0 : O7) := by
  simp only [nE, ψ3_const, map_neg, ιk_natCast]

theorem ψ3_tE (u : U5) : ψ3 u (tE E) = -πk 3 (E.h1 : O7) := by
  simp only [tE, ψ3_const, map_neg, ιk_natCast]

theorem ψ2_nE (u : U5) : ψ2 u (nE E) = -πk 2 (E.h0 : O7) := by
  simp only [nE, ψ2_const, map_neg, c49_natCast, ιk_natCast]

theorem ψ2_tE (u : U5) : ψ2 u (tE E) = -πk 2 (E.h1 : O7) := by
  simp only [tE, ψ2_const, map_neg, c49_natCast, ιk_natCast]

include hθ in
theorem hθk (k : ℕ) :
    πk k θO * πk k θO = -πk k (E.h0 : O7) + -πk k (E.h1 : O7) * πk k θO := by
  rw [← map_mul, hθ, map_sub, map_neg, map_mul]
  ring

/-- Evaluation modulo `343` at a digit vector, `θ ↦ θO`. -/
def ψ3Q (u : U5) : QHom (QE E) 3 :=
  qhom (ψ3 u) (πk 3 θO) (by rw [ψ3_nE, ψ3_tE]; exact hθk E θO hθ 3)

/-- Evaluation modulo `49` at a digit vector, `θ ↦ θO`. -/
def ψ2Q (u : U5) : QHom (QE E) 2 :=
  qhom (ψ2 u) (πk 2 θO) (by rw [ψ2_nE, ψ2_tE]; exact hθk E θO hθ 2)

theorem ψ3Q_apply (u : U5) (z : QE E) :
    ψ3Q E θO hθ u z = ψ3 u z.re + ψ3 u z.im * πk 3 θO := rfl

theorem ψ2Q_apply (u : U5) (z : QE E) :
    ψ2Q E θO hθ u z = ψ2 u z.re + ψ2 u z.im * πk 2 θO := rfl

theorem ψ3Q_cq (u : U5) (x : T) : ψ3Q E θO hθ u (cq E x) = ψ3 u x := by
  have e1 : (cq E x).re = x := rfl
  have e2 : (cq E x).im = 0 := rfl
  rw [ψ3Q_apply, e1, e2, map_zero, zero_mul, add_zero]

theorem ψ2Q_cq (u : U5) (x : T) : ψ2Q E θO hθ u (cq E x) = ψ2 u x := by
  have e1 : (cq E x).re = x := rfl
  have e2 : (cq E x).im = 0 := rfl
  rw [ψ2Q_apply, e1, e2, map_zero, zero_mul, add_zero]

/-- A value relation in `T` gives one in `T[θ]`. -/
theorem R2toG {u : U5} {j : T} {c : C7} (h : R2 (ψ2 u) j c) : R2g (ψ2Q E θO hθ u) (cq E j) c := by
  obtain ⟨z, hz, hπ⟩ := h
  exact ⟨z, hz, by rw [ψ2Q_cq, hπ]⟩

/-- The lift `x + yθO` of a pair of residues. -/
def liftQ (p : B3 × B3) : O7 := ((p.1.val : ℕ) : O7) + ((p.2.val : ℕ) : O7) * θO

/-- The two coordinates at a digit vector. -/
def evU (u : U5) (z : QE E) : B3 × B3 := (u.ev z.re, u.ev z.im)

theorem ψ3Q_lift (u : U5) (z : QE E) : ψ3Q E θO hθ u z = πk 3 (liftQ θO (evU E u z)) := by
  rw [ψ3Q_apply, ψ3_apply, ψ3_apply, ιk_val, ιk_val]
  simp only [liftQ, evU, map_add, map_mul]

theorem ψ2Q_lift (u : U5) (z : QE E) : ψ2Q E θO hθ u z = πk 2 (liftQ θO (evU E u z)) := by
  rw [ψ2Q_apply, ψ2_apply, ψ2_apply, c49_val, c49_val, ιk_natCast, ιk_natCast]
  simp only [liftQ, evU, map_add, map_mul]

theorem coe_liftQ (p : B3 × B3) :
    ((liftQ θO p : O7) : C7) = ((p.1.val : ℤ) : C7) + ((p.2.val : ℤ) : C7) * (θO : C7) := by
  rw [liftQ, AddMemClass.coe_add, MulMemClass.coe_mul, Subring.coe_natCast, Subring.coe_natCast,
    Int.cast_natCast, Int.cast_natCast]

theorem coe_liftQ_evU (u : U5) (z : QE E) :
    ((liftQ θO (evU E u z) : O7) : C7) =
      (((u.ev z.re).val : ℤ) : C7) + (((u.ev z.im).val : ℤ) : C7) * (θO : C7) :=
  coe_liftQ θO (evU E u z)

/-! ## Norms of lifts -/

theorem jdvQ_M7 {k : ℕ} {z : QE E} (h : jdvQ E k z = true) (u : U5) :
    M7 k (u.ev z.re) ∧ M7 k (u.ev z.im) := by
  unfold jdvQ at h
  rw [Bool.and_eq_true] at h
  exact ⟨jdv_M7 h.1 u, jdv_M7 h.2 u⟩

theorem c49_M7 {i : ℕ} (w : B3) : c49 (7 ^ i * w) = 7 ^ i * c49 w := by
  rw [map_mul, map_pow, map_ofNat]

/-- **Divisibility of both coordinates gives a norm** (level `343`). -/
theorem norm_ψ3Q {u : U5} {x : O7} {z : QE E} {i : ℕ} (hi : i ≤ 3)
    (hx : πk 3 x = ψ3Q E θO hθ u z) (hM : M7 i (u.ev z.re) ∧ M7 i (u.ev z.im)) :
    ‖(x : C7)‖ ≤ 7⁻¹ ^ i := by
  obtain ⟨⟨w, hw⟩, ⟨w', hw'⟩⟩ := hM
  refine norm_le_of_πk hi (y := ((w.val : ℕ) : O7) + ((w'.val : ℕ) : O7) * θO) ?_
  rw [hx, ψ3Q_apply, ψ3_apply, ψ3_apply, hw, hw', ιk_M7, ιk_M7]
  simp only [map_mul, map_add]
  ring

/-- **Divisibility of both coordinates gives a norm** (level `49`). -/
theorem norm_ψ2Q {u : U5} {x : O7} {z : QE E} {i : ℕ} (hi : i ≤ 2)
    (hx : πk 2 x = ψ2Q E θO hθ u z) (hM : M7 i (u.ev z.re) ∧ M7 i (u.ev z.im)) :
    ‖(x : C7)‖ ≤ 7⁻¹ ^ i := by
  obtain ⟨⟨w, hw⟩, ⟨w', hw'⟩⟩ := hM
  refine norm_le_of_πk hi (y := (((c49 w).val : ℕ) : O7) + (((c49 w').val : ℕ) : O7) * θO) ?_
  rw [hx, ψ2Q_apply, ψ2_apply, ψ2_apply, hw, hw', c49_M7, c49_M7, ιk_M7, ιk_M7]
  simp only [map_mul, map_add]
  ring

/-- The conjugate root `θO' = -h₁ - θO`. -/
def θc : O7 := -(E.h1 : O7) - θO

theorem coe_θc : ((θc E θO : O7) : C7) = -(E.h1 : C7) - (θO : C7) := by
  simp [θc]

include hθ in
theorem hθC : (θO : C7) * (θO : C7) = -(E.h0 : C7) - (E.h1 : C7) * (θO : C7) := by
  have h := congrArg (fun z : O7 => (z : C7)) hθ
  simpa using h

include hθ in
/-- **The norm form.** -/
theorem norm_form (x y : C7) :
    (x + y * (θO : C7)) * (x + y * ((θc E θO : O7) : C7)) =
      x * x - (E.h1 : C7) * x * y + (E.h0 : C7) * y * y := by
  rw [coe_θc]
  linear_combination (-(y * y)) * hθC E θO hθ

theorem norm_int_one {N : ℤ} (h : ¬ (7 : ℤ) ∣ N) : ‖(N : C7)‖ = 1 := by
  have hc : Nat.Coprime 7 N.natAbs := by
    refine (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr ?_
    intro h7
    apply h
    exact Int.ofNat_dvd_left.mpr h7
  rcases Int.natAbs_eq N with e | e
  · rw [e, Int.cast_natCast]
    exact C7.norm_natCast_eq_one hc
  · rw [e, Int.cast_neg, Int.cast_natCast, norm_neg]
    exact C7.norm_natCast_eq_one hc

include hθ in
/-- **`‖x + yθO‖ = 1`** when the norm form is prime to `7`. -/
theorem norm_one_of_nf {x y : ℤ}
    (h : ¬ (7 : ℤ) ∣ (x * x - (E.h1 : ℤ) * x * y + (E.h0 : ℤ) * y * y)) :
    ‖(x : C7) + (y : C7) * (θO : C7)‖ = 1 := by
  have hN : ‖(x : C7) * x - (E.h1 : C7) * x * y + (E.h0 : C7) * y * y‖ = 1 := by
    have e : (((x * x - (E.h1 : ℤ) * x * y + (E.h0 : ℤ) * y * y : ℤ)) : C7) =
        (x : C7) * x - (E.h1 : C7) * x * y + (E.h0 : C7) * y * y := by
      push_cast
      ring
    rw [← e]
    exact norm_int_one h
  rw [← norm_form E θO hθ (x : C7) (y : C7), norm_mul] at hN
  have h1 : ‖(x : C7) + (y : C7) * (θO : C7)‖ ≤ 1 := by
    refine nle_add (norm_int_le x) ?_
    rw [norm_mul]
    exact mul_le_one₀ (norm_int_le y) (norm_nonneg _) (mem_O7.mp θO.2)
  have h2 : ‖(x : C7) + (y : C7) * ((θc E θO : O7) : C7)‖ ≤ 1 := by
    refine nle_add (norm_int_le x) ?_
    rw [norm_mul]
    exact mul_le_one₀ (norm_int_le y) (norm_nonneg _) (mem_O7.mp (θc E θO).2)
  have hL0 := norm_nonneg ((x : C7) + (y : C7) * (θO : C7))
  have key : 1 ≤ ‖(x : C7) + (y : C7) * (θO : C7)‖ := by
    calc (1 : ℝ) = ‖(x : C7) + (y : C7) * (θO : C7)‖ *
          ‖(x : C7) + (y : C7) * ((θc E θO : O7) : C7)‖ := hN.symm
      _ ≤ ‖(x : C7) + (y : C7) * (θO : C7)‖ * 1 := mul_le_mul_of_nonneg_left h2 hL0
      _ = ‖(x : C7) + (y : C7) * (θO : C7)‖ := mul_one _
  exact le_antisymm h1 key

/-- **The norm form has no nontrivial zero modulo `7`** (`nfOK`). -/
theorem nf_of_nfOK (hnf : nfOK E = true) {x y : ℤ} (h : ¬ ((7 : ℤ) ∣ x ∧ (7 : ℤ) ∣ y)) :
    ¬ (7 : ℤ) ∣ (x * x - (E.h1 : ℤ) * x * y + (E.h0 : ℤ) * y * y) := by
  intro h7
  have hN : (x : ZMod 7) * (x : ZMod 7) - (E.h1 : ZMod 7) * (x : ZMod 7) * (y : ZMod 7) +
      (E.h0 : ZMod 7) * (y : ZMod 7) * (y : ZMod 7) = 0 := by
    have h7' : ((7 : ℕ) : ℤ) ∣ (x * x - (E.h1 : ℤ) * x * y + (E.h0 : ℤ) * y * y) := by
      exact_mod_cast h7
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr h7'
    push_cast at this
    exact this
  unfold nfOK at hnf
  have h1 := List.all_eq_true.mp hnf (x : ZMod 7).val (List.mem_range.mpr (ZMod.val_lt _))
  have h2 := List.all_eq_true.mp h1 (y : ZMod 7).val (List.mem_range.mpr (ZMod.val_lt _))
  simp only [ZMod.natCast_zmod_val, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    ne_eq] at h2
  rcases h2 with ⟨h3, h4⟩ | h3
  · apply h
    refine ⟨?_, ?_⟩
    · have := (ZMod.intCast_zmod_eq_zero_iff_dvd x 7).mp ((ZMod.val_eq_zero _).mp h3)
      exact_mod_cast this
    · have := (ZMod.intCast_zmod_eq_zero_iff_dvd y 7).mp ((ZMod.val_eq_zero _).mp h4)
      exact_mod_cast this
  · exact h3 hN

include hθ in
/-- **Remainders divisible by `49`**: `X + YθO` has norm at most `7⁻³` if `343 ∣ X, Y`, and
exactly `7⁻²` otherwise. -/
theorem norm_49 (hnf : nfOK E = true) {X Y : ℤ} (hX : (49 : ℤ) ∣ X) (hY : (49 : ℤ) ∣ Y) :
    (((343 : ℤ) ∣ X ∧ (343 : ℤ) ∣ Y) → ‖(X : C7) + (Y : C7) * (θO : C7)‖ ≤ 7⁻¹ ^ 3) ∧
    (¬ ((343 : ℤ) ∣ X ∧ (343 : ℤ) ∣ Y) → ‖(X : C7) + (Y : C7) * (θO : C7)‖ = 7⁻¹ ^ 2) := by
  obtain ⟨X', rfl⟩ := hX
  obtain ⟨Y', rfl⟩ := hY
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩
  · obtain ⟨X'', hX''⟩ := h1
    obtain ⟨Y'', hY''⟩ := h2
    rw [hX'', hY'']
    push_cast
    have e : (343 : C7) * X'' + 343 * Y'' * θO = 343 * (X'' + Y'' * θO) := by ring
    rw [e, norm_mul]
    have h343 : ‖(343 : C7)‖ = 7⁻¹ ^ 3 := by
      rw [show (343 : C7) = 7 ^ 3 by norm_num, norm_pow, C7.norm_seven]
    rw [h343]
    refine mul_le_of_le_one_right (by positivity) ?_
    refine nle_add (norm_int_le X'') ?_
    rw [norm_mul]
    exact mul_le_one₀ (norm_int_le Y'') (norm_nonneg _) (mem_O7.mp θO.2)
  · have h7 : ¬ ((7 : ℤ) ∣ X' ∧ (7 : ℤ) ∣ Y') := by
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact h ⟨⟨a, by rw [ha]; ring⟩, ⟨b, by rw [hb]; ring⟩⟩
    have h1 := norm_one_of_nf E θO hθ (nf_of_nfOK E hnf h7)
    push_cast
    have e : (49 : C7) * X' + 49 * Y' * θO = 49 * (X' + Y' * θO) := by ring
    rw [e, norm_mul, h1, mul_one]
    rw [show (49 : C7) = 7 ^ 2 by norm_num, norm_pow, C7.norm_seven]

/-- A residue divisible by `49` has a lift divisible by `49`. -/
theorem dvd49_val {w : B3} (h : M7 2 w) : (49 : ℤ) ∣ (w.val : ℤ) := by
  obtain ⟨w', rfl⟩ := h
  have h49 : (7 ^ 2 : B3).val = 49 := by
    rw [show (7 ^ 2 : B3) = ((49 : ℕ) : B3) by norm_num, ZMod.val_natCast] <;>
      exact Nat.mod_eq_of_lt (by norm_num)
  have e : (7 ^ 2 * w' : B3).val = 49 * (w'.val % 7) := by
    rw [ZMod.val_mul, h49]
    generalize w'.val = v
    rw [show (7 : ℕ) ^ 3 = 49 * 7 by norm_num, Nat.mul_mod_mul_left]
  rw [e]
  exact ⟨((w'.val % 7 : ℕ) : ℤ), by push_cast; ring⟩

theorem val_lt343 (w : B3) : w.val < 343 := by
  simpa using ZMod.val_lt w

include hθ in
/-- **A unit at every digit vector**: the lift has norm one. -/
theorem unitQ_spec {z : QE E} (h : unitQ E z = true) (u : U5) :
    ‖((liftQ θO (evU E u z) : O7) : C7)‖ = 1 := by
  have hu := unit7_spec h u
  have hφ : ∀ w : T, u.ev w = J5.ev u.u0 u.u1 u.u2 u.u3 u.u4 h343 w := fun w => rfl
  have hc : ∀ b : B3, J5.ev u.u0 u.u1 u.u2 u.u3 u.u4 h343 (J5.const b) = b := fun b => ev_const u b
  have key : u.ev (qnorm z) = u.ev z.re * u.ev z.re - (E.h1 : B3) * u.ev z.re * u.ev z.im +
      (E.h0 : B3) * u.ev z.im * u.ev z.im := by
    rw [hφ (qnorm z), hφ z.re, hφ z.im]
    simp only [qnorm, map_add, map_sub, map_mul, tE, nE, hc]
    ring
  have c7e : ∀ w : B3, c7 w = ((w.val : ℕ) : ZMod 7) := fun w => by
    rw [← map_natCast c7, ZMod.natCast_zmod_val]
  have hq7 : c7 (u.ev (qnorm z)) ≠ 0 := by
    intro h0
    apply hu
    rw [← c7_val, h0, ZMod.val_zero]
  have h7 : ¬ (7 : ℤ) ∣ (((u.ev z.re).val : ℤ) * ((u.ev z.re).val : ℤ) -
      (E.h1 : ℤ) * ((u.ev z.re).val : ℤ) * ((u.ev z.im).val : ℤ) +
      (E.h0 : ℤ) * ((u.ev z.im).val : ℤ) * ((u.ev z.im).val : ℤ)) := by
    intro hd
    apply hq7
    have hd' : ((7 : ℕ) : ℤ) ∣ (((u.ev z.re).val : ℤ) * ((u.ev z.re).val : ℤ) -
        (E.h1 : ℤ) * ((u.ev z.re).val : ℤ) * ((u.ev z.im).val : ℤ) +
        (E.h0 : ℤ) * ((u.ev z.im).val : ℤ) * ((u.ev z.im).val : ℤ)) := by
      exact_mod_cast hd
    have hN7 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd'
    have e : c7 (u.ev (qnorm z)) = ((((u.ev z.re).val : ℤ) * ((u.ev z.re).val : ℤ) -
        (E.h1 : ℤ) * ((u.ev z.re).val : ℤ) * ((u.ev z.im).val : ℤ) +
        (E.h0 : ℤ) * ((u.ev z.im).val : ℤ) * ((u.ev z.im).val : ℤ) : ℤ) : ZMod 7) := by
      rw [key]
      simp only [map_add, map_sub, map_mul, map_natCast]
      simp only [c7e]
      push_cast
      ring
    rw [e, hN7]
  rw [coe_liftQ_evU]
  exact norm_one_of_nf E θO hθ h7

include hθ in
/-- **The `Ψ₂`-remainder**: a coefficient divisible by `49` is zero or of norm `7⁻²`, and of norm
`7⁻²` if the residues are not both zero. -/
theorem hc_T2 (hnf : nfOK E = true) {z : QE E} (hz : jdvQ E 2 z = true) (u : U5) :
    (liftQ θO (evU E u z) = 0 ∨ ‖((liftQ θO (evU E u z) : O7) : C7)‖ = 7⁻¹ ^ 2) ∧
    (evU E u z ≠ (0, 0) → ‖((liftQ θO (evU E u z) : O7) : C7)‖ = 7⁻¹ ^ 2) := by
  obtain ⟨h1, h2⟩ := jdvQ_M7 E hz u
  have d1 := dvd49_val h1
  have d2 := dvd49_val h2
  have key : ¬ ((u.ev z.re).val = 0 ∧ (u.ev z.im).val = 0) →
      ‖((liftQ θO (evU E u z) : O7) : C7)‖ = 7⁻¹ ^ 2 := by
    intro h0
    rw [coe_liftQ_evU]
    refine (norm_49 E θO hθ hnf d1 d2).2 ?_
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    apply h0
    have l1 := val_lt343 (u.ev z.re)
    have l2 := val_lt343 (u.ev z.im)
    constructor <;> omega
  refine ⟨?_, fun hne => key fun h0 => hne ?_⟩
  · by_cases h0 : (u.ev z.re).val = 0 ∧ (u.ev z.im).val = 0
    · left
      simp [liftQ, evU, h0.1, h0.2]
    · exact Or.inr (key h0)
  · rw [evU, (ZMod.val_eq_zero _).mp h0.1, (ZMod.val_eq_zero _).mp h0.2]

include hθ in
/-- **The `(7R - ρD³)`-remainder**: norm at most `7⁻³` or exactly `7⁻²`, and exactly `7⁻²` if the
residues differ. -/
theorem hc_Tr (hnf : nfOK E = true) {r d : QE E} (hr : jdvQ E 2 r = true)
    (hd : jdvQ E 2 d = true) (u : U5) (ρ : ℕ) :
    (‖((liftQ θO (evU E u r) - (ρ : O7) * liftQ θO (evU E u d) : O7) : C7)‖ ≤ 7⁻¹ ^ 3 ∨
      ‖((liftQ θO (evU E u r) - (ρ : O7) * liftQ θO (evU E u d) : O7) : C7)‖ = 7⁻¹ ^ 2) ∧
    ((u.ev r.re - (ρ : B3) * u.ev d.re ≠ 0 ∨ u.ev r.im - (ρ : B3) * u.ev d.im ≠ 0) →
      ‖((liftQ θO (evU E u r) - (ρ : O7) * liftQ θO (evU E u d) : O7) : C7)‖ = 7⁻¹ ^ 2) := by
  obtain ⟨r1, r2⟩ := jdvQ_M7 E hr u
  obtain ⟨d1, d2⟩ := jdvQ_M7 E hd u
  have hX : (49 : ℤ) ∣ ((u.ev r.re).val : ℤ) - ρ * ((u.ev d.re).val : ℤ) :=
    dvd_sub (dvd49_val r1) (dvd_mul_of_dvd_right (dvd49_val d1) _)
  have hY : (49 : ℤ) ∣ ((u.ev r.im).val : ℤ) - ρ * ((u.ev d.im).val : ℤ) :=
    dvd_sub (dvd49_val r2) (dvd_mul_of_dvd_right (dvd49_val d2) _)
  have hL : ((liftQ θO (evU E u r) - (ρ : O7) * liftQ θO (evU E u d) : O7) : C7) =
      ((((u.ev r.re).val : ℤ) - ρ * ((u.ev d.re).val : ℤ) : ℤ) : C7) +
        ((((u.ev r.im).val : ℤ) - ρ * ((u.ev d.im).val : ℤ) : ℤ) : C7) * (θO : C7) := by
    rw [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, coe_liftQ_evU, coe_liftQ_evU]
    push_cast
    ring
  have N := norm_49 E θO hθ hnf hX hY
  rw [hL]
  refine ⟨?_, fun h => N.2 ?_⟩
  · by_cases h3 : (343 : ℤ) ∣ (((u.ev r.re).val : ℤ) - ρ * ((u.ev d.re).val : ℤ)) ∧
        (343 : ℤ) ∣ (((u.ev r.im).val : ℤ) - ρ * ((u.ev d.im).val : ℤ))
    · exact Or.inl (N.1 h3)
    · exact Or.inr (N.2 h3)
  · rintro ⟨h3, h4⟩
    have z3 : ∀ {a b : B3}, (343 : ℤ) ∣ ((a.val : ℤ) - ρ * (b.val : ℤ)) → a - (ρ : B3) * b = 0 := by
      intro a b hab
      have hab' : ((7 ^ 3 : ℕ) : ℤ) ∣ ((a.val : ℤ) - ρ * (b.val : ℤ)) := by
        norm_num
        exact hab
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (7 ^ 3)).mpr hab'
      push_cast at this
      simpa only [ZMod.natCast_zmod_val, ZMod.natCast_val, ZMod.cast_id', id_eq] using this
    rcases h with h | h
    · exact h (z3 h3)
    · exact h (z3 h4)

/-! ## Polynomials at jets from the power tables -/

theorem pw_ptab (x : T) (e : ℕ) : pw (ptab x) x e = x ^ e := by
  unfold pw ptab
  split_ifs with h
  · exact getD_map_range _ _ h
  · rfl

theorem smulJ_eq (b : B3) (x : T) : smulJ b x = J5.const b * x := by
  ext <;> simp [smulJ, J5.const]

theorem tabs_get (E' : Ent) {i : ℕ} (h : 30 ≤ i ∧ i < 35) :
    (tabsE E').getD (i - 30) [] = ptab (parV E' i) := by
  obtain ⟨h1, h2⟩ := h
  interval_cases i <;> simp [tabsE, parV]

theorem evalMonP_eq (E' : Ent) : ∀ (m : Mon) (i : ℕ),
    evalMonP (tabsE E') (parV E') i m = evalMonR (parV E') i m := by
  intro m
  induction m with
  | nil => intro i; rfl
  | cons e es ih =>
    intro i
    by_cases he : e = 0
    · rw [evalMonP, if_pos he, evalMonR, if_pos he, ih]
    · rw [evalMonP, if_neg he, evalMonR, if_neg he, ih]
      congr 1
      split_ifs with hi
      · rw [tabs_get E' hi, pw_ptab]
      · rfl

/-- **`evalP` is `Cen14.evalR`.** -/
theorem evalP_eq (E' : Ent) :
    ∀ P : QPoly, Cen14Q.evalP (tabsE E') (parV E') P = evalR (parV E') P := by
  intro P
  induction P with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    rw [Cen14Q.evalP, evalR, ih, evalMonP_eq, smulJ_eq]

/-! ## The blocks -/

theorem mkTabQ_get (Xs Ys : List (QE E)) {i j : ℕ} (hi : i < 5) (hj : j < 5) :
    ((mkTabQ E Xs Ys).getD i []).getD j [] = lmul 6 (lpow 6 Xs i) (lpow 6 Ys j) := by
  simp only [mkTabQ, getD_map_range _ _ hi, getD_map_range _ _ hj]

/-- **A block modulo `49`** (`Brg14a.Rep_blockL` over `T[θ]`). -/
theorem Rep_blockQ (u : U5) (pc : List (List QPoly))
    (hpc : ∀ i j, i < 5 → j < 5 → Integral ((pc.getD i []).getD j []))
    (v : ℕ → T) (w : ℕ → O7) (hvw : ∀ i, πk 2 (w i) = ψ2 u (v i))
    {XsL YsL : List (QE E)} {F G : PowerSeries O7} (hX : Rep 2 6 (ψ2Q E θO hθ u) XsL F)
    (hY : Rep 2 6 (ψ2Q E θO hθ u) YsL G) :
    Rep 2 6 (ψ2Q E θO hθ u) (blockQ E pc (evalR v) (mkTabQ E XsL YsL)) (blockS pc w F G) := by
  unfold blockQ blockS
  refine Rep_foldl _ _ (List.range 5) (fun aL aS i hi hA => ?_) _ _ ?_
  · have hi5 : i < 5 := List.mem_range.mp hi
    refine Rep_foldl _ _ (List.range 5) (fun aL' aS' j hj hA' => ?_) _ _ hA
    have hj5 : j < 5 := List.mem_range.mp hj
    have hT : Rep 2 6 (ψ2Q E θO hθ u) (((mkTabQ E XsL YsL).getD i []).getD j [])
        (F ^ i * G ^ j) := by
      rw [mkTabQ_get E XsL YsL hi5 hj5]
      exact Rep_mul (Rep_pow hX i) (Rep_pow hY j)
    have hs : πk 2 (evalO w ((pc.getD i []).getD j [])) =
        ψ2Q E θO hθ u (cq E (evalR v ((pc.getD i []).getD j []))) := by
      rw [ψ2Q_cq]
      exact πk_evalR v w hvw (ψ2_qmod u) _ (hpc i j hi5 hj5)
    exact Rep_add hA' (Rep_scale _ hs hT)
  · have h := Rep_C (k := 2) (N := 6) (ψ := ψ2Q E θO hθ u) (0 : O7) (0 : QE E)
      (by rw [map_zero, map_zero])
    simpa only [map_zero] using h

/-! ## The hats -/

/-- The lift of the first `n0` entries of a list at a digit vector. -/
def hatQ (u : U5) (L : List (QE E)) (n0 : ℕ) : PowerSeries O7 :=
  PowerSeries.mk fun n => if n < n0 then liftQ θO (evU E u (lget L n)) else 0

theorem coeff_hatQ (u : U5) (L : List (QE E)) (n0 n : ℕ) :
    coeff n (hatQ E θO u L n0) = if n < n0 then liftQ θO (evU E u (lget L n)) else 0 :=
  coeff_mk _ _

theorem hatQ_zero (u : U5) (L : List (QE E)) {n0 n : ℕ} (hn : n0 ≤ n) :
    coeff n (hatQ E θO u L n0) = 0 := by
  rw [coeff_hatQ, if_neg (by omega)]

theorem πk3_hatQ (u : U5) (L : List (QE E)) {n0 n : ℕ} (hn : n < n0) :
    πk 3 (coeff n (hatQ E θO u L n0)) = ψ3Q E θO hθ u (lget L n) := by
  rw [coeff_hatQ, if_pos hn, ψ3Q_lift]

theorem πk2_hatQ (u : U5) (L : List (QE E)) {n0 n : ℕ} (hn : n < n0) :
    πk 2 (coeff n (hatQ E θO u L n0)) = ψ2Q E θO hθ u (lget L n) := by
  rw [coeff_hatQ, if_pos hn, ψ2Q_lift]

/-- **The hat at level `343`.** -/
theorem Rep_hatQ (u : U5) (L : List (QE E)) (n0 : ℕ) (hn0 : n0 ≤ 9) :
    Rep 3 9 (ψ3Q E θO hθ u) (tr9g n0 L) (hatQ E θO u L n0) := by
  intro n hn
  rw [coeff_hatQ, tr9g, lget_map_range _ hn]
  by_cases h : n < n0
  · rw [if_pos h, if_pos h, ψ3Q_lift]
  · rw [if_neg h, if_neg h, map_zero, map_zero]

theorem Rep_hat9Q (u : U5) (L : List (QE E)) : Rep 3 9 (ψ3Q E θO hθ u) L (hatQ E θO u L 9) :=
  fun n hn => πk3_hatQ E θO hθ u L hn

/-- A list that vanishes from `3` on is the hat of its first three entries. -/
theorem Rep_hat3Q (u : U5) (L : List (QE E)) (hL : ∀ n < 6, lget L (n + 3) = 0) :
    Rep 3 9 (ψ3Q E θO hθ u) L (hatQ E θO u L 3) := by
  intro n hn
  rw [coeff_hatQ]
  by_cases h : n < 3
  · rw [if_pos h, ψ3Q_lift]
  · rw [if_neg h, map_zero]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [hL m (by omega), map_zero]

end Root

/-! ## The checks of `checkQ` -/

/-- The lists of the census, by name. -/
def evE (E : EntQ) : QPoly → T := Cen14Q.evalP (tabsE (ratE E)) (parV (ratE E))
def RLQ (E : EntQ) : List (QE E) := blockQ E R1p (evE E) (mkTabQ E (XsQ E) (YsQ E))
def ALQ (E : EntQ) : List (QE E) := blockQ E AGp (evE E) (mkTabQ E (XsQ E) (YsQ E))
def JLQ (E : EntQ) : List (QE E) := blockQ E J2p (evE E) (mkTabQ E (XsQ E) (YsQ E))
def DLQ (E : EntQ) : List (QE E) := DQ E (XsQ E) (YsQ E)
def G9Q (E : EntQ) : List (QE E) := tr9g 6 (GsQ E)
def g3iQ (E : EntQ) : QE E := qinv (lget (G9Q E) 3)
def F9Q (E : EntQ) : List (QE E) := FLg (cq E (J5.const (qmod 3 (36 / 5)))) (tr9g 6 (RLQ E))
  (tr9g 5 (DLQ E)) (tr9g 4 (ALQ E)) (tr9g 5 (JLQ E))
def QCQ (E : EntQ) : List (QE E) × List (QE E) := wdivg (g3iQ E) (F9Q E) (G9Q E)
def E9Q (E : EntQ) : List (QE E) := ELg (F9Q E) (QCQ E).1 (G9Q E) (QCQ E).2
def FRQ (E : EntQ) : List (QE E) := lscale 9 (cq E (J5.const 7)) (tr9g 6 (RLQ E))
def FDQ (E : EntQ) : List (QE E) :=
  lmul 9 (lmul 9 (tr9g 5 (DLQ E)) (tr9g 5 (DLQ E))) (tr9g 5 (DLQ E))
def QRQ (E : EntQ) : List (QE E) × List (QE E) := wdivg (g3iQ E) (FRQ E) (G9Q E)
def QDQ (E : EntQ) : List (QE E) × List (QE E) := wdivg (g3iQ E) (FDQ E) (G9Q E)
def ERQ (E : EntQ) : List (QE E) := ELg (FRQ E) (QRQ E).1 (G9Q E) (QRQ E).2
def EDQ (E : EntQ) : List (QE E) := ELg (FDQ E) (QDQ E).1 (G9Q E) (QDQ E).2

/-- **The checks of `checkQ`.** -/
theorem checkQ_spec (E : EntQ) (h : checkQ E = true) :
    nfOK E = true ∧ ((48 : B3) * (48 : B3)⁻¹ == 1) = true ∧
    ((List.range 5).all fun j => ((j + 1 : ℕ) : T) * invT (j + 1) == 1) = true ∧
    invOKQ E (thE E) = true ∧ invOKQ E (1 + X0Q E) = true ∧ invOKQ E (1 + Y0Q E) = true ∧
    invOK (J5.const 48 * pb (ratE E)) = true ∧ invOK (pb (ratE E)) = true ∧
    invOKQ E (1 - x0Q E) = true ∧ invOKQ E (1 - y0Q E * C1Q E) = true ∧
    invOKQ E (lget (G9Q E) 3) = true ∧
    jdvQ E 1 (ξxQ E) = true ∧ jdvQ E 1 (ξyQ E) = true ∧ jdvQ E 1 (ξ1xQ E) = true ∧
    jdvQ E 1 (ξ1yQ E) = true ∧
    jdvQ E 1 (lget (RLQ E) 0) = true ∧ jdvQ E 1 (lget (RLQ E) 1) = true ∧
    jdvQ E 1 (lget (RLQ E) 2) = true ∧
    jdvQ E 1 (lget (DLQ E) 0) = true ∧ jdvQ E 1 (lget (DLQ E) 1) = true ∧
    unitQ E (lget (DLQ E) 2) = true ∧
    jdvQ E 1 (lget (ALQ E) 0) = true ∧ jdvQ E 1 (lget (JLQ E) 0) = true ∧
    jdvQ E 1 (lget (JLQ E) 1) = true ∧
    jdvQ E 1 (lget (GsQ E) 0) = true ∧ jdvQ E 1 (lget (GsQ E) 1) = true ∧
    jdvQ E 1 (lget (GsQ E) 2) = true ∧ unitQ E (lget (GsQ E) 3) = true ∧
    wtOK E (E9Q E) = true ∧
    jdvQ E 1 (lget (QCQ E).1 0) = true ∧ jdvQ E 1 (lget (QCQ E).1 1) = true ∧
    jdvQ E 1 (lget (QCQ E).1 2) = true ∧
    jdvQ E 2 (lget (QCQ E).2 0) = true ∧ jdvQ E 2 (lget (QCQ E).2 1) = true ∧
    jdvQ E 2 (lget (QCQ E).2 2) = true ∧
    ((List.range 6).all fun n => lget (QCQ E).2 (n + 3) == 0) = true ∧
    wtOK E (ERQ E) = true ∧ wtOK E (EDQ E) = true ∧
    jdvQ E 1 (lget (QRQ E).1 0) = true ∧ jdvQ E 1 (lget (QRQ E).1 1) = true ∧
    jdvQ E 1 (lget (QRQ E).1 2) = true ∧
    jdvQ E 1 (lget (QDQ E).1 0) = true ∧ jdvQ E 1 (lget (QDQ E).1 1) = true ∧
    jdvQ E 1 (lget (QDQ E).1 2) = true ∧
    jdvQ E 2 (lget (QRQ E).2 0) = true ∧ jdvQ E 2 (lget (QRQ E).2 1) = true ∧
    jdvQ E 2 (lget (QRQ E).2 2) = true ∧
    jdvQ E 2 (lget (QDQ E).2 0) = true ∧ jdvQ E 2 (lget (QDQ E).2 1) = true ∧
    jdvQ E 2 (lget (QDQ E).2 2) = true ∧
    ((List.range 6).all fun n => lget (QRQ E).2 (n + 3) == 0) = true ∧
    ((List.range 6).all fun n => lget (QDQ E).2 (n + 3) == 0) = true ∧
    killQ E (lget (QCQ E).2 0) (lget (QCQ E).2 1) (lget (QCQ E).2 2) (lget (QRQ E).2 0)
      (lget (QRQ E).2 1) (lget (QRQ E).2 2) (lget (QDQ E).2 0) (lget (QDQ E).2 1)
      (lget (QDQ E).2 2) = true := by
  unfold checkQ at h
  simp only [Bool.and_eq_true, and_assoc] at h
  exact h

/-- `invOKQ` is a product identity. -/
theorem invOKQ_spec {E : EntQ} {z : QE E} (h : invOKQ E z = true) : z * qinv z = 1 := by
  unfold invOKQ at h
  exact beq_iff_eq.mp h

/-- A nonzero pair is not `(0, 0)`. -/
theorem ne_of_nz2 {p : B3 × B3} (h : nz2 p = true) : p ≠ (0, 0) := by
  intro h0
  rw [h0] at h
  exact absurd h (by decide)

/-- **The verdict at the digit vector.** -/
theorem killQ_spec (E : EntQ) {c0 c1 c2 r0 r1 r2 d0 d1 d2 : QE E}
    (h : killQ E c0 c1 c2 r0 r1 r2 d0 d1 d2 = true) (u : U5) (h0 : u.u0.val < 7)
    (h1 : u.u1.val < 7) (h2 : u.u2.val < 7) (h3 : u.u3.val < 7) (h4 : u.u4.val < 7) :
    (evU E u c0 ≠ (0, 0) ∨ evU E u c1 ≠ (0, 0) ∨ evU E u c2 ≠ (0, 0)) ∨
    ∀ ρ : ℕ, ρ < 7 →
      (u.ev r0.re - (ρ : B3) * u.ev d0.re ≠ 0 ∨ u.ev r0.im - (ρ : B3) * u.ev d0.im ≠ 0) ∨
      (u.ev r1.re - (ρ : B3) * u.ev d1.re ≠ 0 ∨ u.ev r1.im - (ρ : B3) * u.ev d1.im ≠ 0) ∨
      (u.ev r2.re - (ρ : B3) * u.ev d2.re ≠ 0 ∨ u.ev r2.im - (ρ : B3) * u.ev d2.im ≠ 0) := by
  unfold killQ at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨i0, i0'⟩, i1⟩, i1'⟩, i2⟩, i2'⟩, hall⟩ := h
  -- the last two digits do not matter for `c`
  have ind : ∀ {c : T}, indep34 c = true →
      u.ev c = J5.evF u.u0 u.u1 u.u2 0 0 c := by
    intro c hc
    unfold indep34 at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l3, l4⟩, q03⟩, q04⟩, q13⟩, q14⟩, q23⟩, q24⟩, q33⟩, q34⟩, q44⟩ := hc
    unfold U5.ev J5.evF
    linear_combination (u.u3) * l3 + (u.u4) * l4 + (u.u0 * u.u3) * q03 + (u.u0 * u.u4) * q04 +
      (u.u1 * u.u3) * q13 + (u.u1 * u.u4) * q14 + (u.u2 * u.u3) * q23 + (u.u2 * u.u4) * q24 +
      (u.u3 * u.u3) * q33 + (u.u3 * u.u4) * q34 + (u.u4 * u.u4) * q44
  have g0 := List.all_eq_true.mp hall u.u0.val (List.mem_range.mpr h0)
  have g1 := List.all_eq_true.mp g0 u.u1.val (List.mem_range.mpr h1)
  have g2 := List.all_eq_true.mp g1 u.u2.val (List.mem_range.mpr h2)
  rw [Bool.or_eq_true] at g2
  rcases g2 with hT | hR
  · left
    have hq : ∀ {z : QE E}, indep34 z.re = true → indep34 z.im = true →
        evq E ((u.u0.val : ℕ) : B3) ((u.u1.val : ℕ) : B3) ((u.u2.val : ℕ) : B3) 0 0 z =
          evU E u z := by
      intro z hr hi
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, evq, evU,
        ← ind hr, ← ind hi]
    rw [Bool.or_eq_true, Bool.or_eq_true] at hT
    rcases hT with (hc | hc) | hc
    · rw [hq i0 i0'] at hc
      exact Or.inl (ne_of_nz2 hc)
    · rw [hq i1 i1'] at hc
      exact Or.inr (Or.inl (ne_of_nz2 hc))
    · rw [hq i2 i2'] at hc
      exact Or.inr (Or.inr (ne_of_nz2 hc))
  · right
    intro ρ hρ
    have k3 := List.all_eq_true.mp hR u.u3.val (List.mem_range.mpr h3)
    have k4 := List.all_eq_true.mp k3 u.u4.val (List.mem_range.mpr h4)
    unfold trdead at k4
    have k5 := List.all_eq_true.mp k4 ρ (List.mem_range.mpr hρ)
    have hq : ∀ z : QE E, evq E ((u.u0.val : ℕ) : B3) ((u.u1.val : ℕ) : B3)
        ((u.u2.val : ℕ) : B3) ((u.u3.val : ℕ) : B3) ((u.u4.val : ℕ) : B3) z = evU E u z := by
      intro z
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rfl
    rw [hq, hq, hq, hq, hq, hq] at k5
    simp only [nz2, evU, Bool.or_eq_true, bne_iff_ne, or_assoc] at k5
    simpa only [or_assoc] using k5

end NahmDR.Brg14Q
