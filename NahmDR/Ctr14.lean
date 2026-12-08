import NahmDR.Loc14
import NahmDR.Disc14
import NahmDR.Eis14

/-!
# The residue disc of a centre (Section 14): `τ` from the Nahm equations

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
A centre is a root `θO` of the monic lift `mPol E.m` of an admissible factor of `q̄`. Its base
point `X₀ = θO - a`, `Y₀ = b²/θO - d` lies on `D = 0`; the defects `η₁, η₂` of the Nahm equations
at the base point lie in `ℚ⟮θO⟯`, so (discreteness) they are `0` or have norm in `7^ℤ`; they
are small because the disc contains a solution (`Eis14.eta_lt_one`). Then `Disc14.disc_core`
applies: either `ε = bη₁ - θOη₂` has norm `1/7` (Eisenstein: at most three points in the disc,
each with `‖h - θO‖³ = 1/7`, `h = a + X`), or `‖ε‖ ≤ 1/49` (then `‖h - θO‖² ≤ 1/7`).

* `natDegree_mPol`, `aeval_mPol`: the monic lift as a polynomial over `ℚ`.
* `ind_F7`, `ind_QA`, `ind_Cub`: `1, θ, θ²` are independent in the three residue rings.
* `regular_b`: at a regular residue `b ≢ 0`.
* `tau_cases`: the dichotomy for a finite set of solutions in the disc.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

open Polynomial NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Res14 NahmDR.Ent14 NahmDR.Loc14

namespace NahmDR.Ctr14

/-! ## The monic lift -/

theorem natDegree_mPol (m : List ℕ) : (mPol m).natDegree = m.length := by
  unfold mPol
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt
    (by rw [Polynomial.degree_X_pow]; exact degree_pvPol_lt m), Polynomial.natDegree_X_pow]

theorem aeval_mPol (m : List ℕ) (x : C7) : aeval x (mPol m) = mev m x := by
  rw [aeval_def, ← eval_map, eval_mPol]

/-! ## Independence of `1, θ, θ²` in the residue rings -/

theorem ind_F7 (m0 : ℕ) : ∀ n0 n1 n2 : F7, ((mPol [m0]).natDegree ≤ 2 → n2 = 0) →
    ((mPol [m0]).natDegree ≤ 1 → n1 = 0) →
    (RingHom.id F7) n0 + (RingHom.id F7) n1 * (-(m0 : F7)) +
      (RingHom.id F7) n2 * (-(m0 : F7)) ^ 2 = 0 → n0 = 0 ∧ n1 = 0 ∧ n2 = 0 := by
  intro n0 n1 n2 h2 h1 h
  have e : (mPol [m0]).natDegree = 1 := natDegree_mPol [m0]
  obtain rfl := h2 (by omega)
  obtain rfl := h1 (by omega)
  refine ⟨?_, rfl, rfl⟩
  simpa using h

theorem ind_QA (m0 m1 : ℕ) : ∀ n0 n1 n2 : F7, ((mPol [m0, m1]).natDegree ≤ 2 → n2 = 0) →
    ((mPol [m0, m1]).natDegree ≤ 1 → n1 = 0) →
    (qκ : KH (QA (-(m0 : F7)) (-(m1 : F7)))) n0 + qκ n1 * qθ + qκ n2 * qθ ^ 2 = 0 →
    n0 = 0 ∧ n1 = 0 ∧ n2 = 0 := by
  intro n0 n1 n2 h2 h1 h
  have e : (mPol [m0, m1]).natDegree = 2 := natDegree_mPol [m0, m1]
  obtain rfl := h2 (by omega)
  have k0 : ∀ x : F7, ((qκ : KH (QA (-(m0 : F7)) (-(m1 : F7)))) x).re = x := fun x => rfl
  have k1 : ∀ x : F7, ((qκ : KH (QA (-(m0 : F7)) (-(m1 : F7)))) x).im = 0 := fun x => rfl
  have t0 : (qθ : QA (-(m0 : F7)) (-(m1 : F7))).re = 0 := rfl
  have t1 : (qθ : QA (-(m0 : F7)) (-(m1 : F7))).im = 1 := rfl
  simp only [map_zero, zero_mul, add_zero] at h
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_add,
    QuadraticAlgebra.im_mul, k0, k1, t0, t1, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
    mul_zero, zero_mul, mul_one, add_zero, zero_add] at hr hi
  refine ⟨?_, ?_, rfl⟩
  · linear_combination hr
  · linear_combination hi

theorem ind_Cub (m0 m1 m2 : ℕ) : ∀ n0 n1 n2 : F7,
    ((mPol [m0, m1, m2]).natDegree ≤ 2 → n2 = 0) → ((mPol [m0, m1, m2]).natDegree ≤ 1 → n1 = 0) →
    (cκ : KH (Cub (-(m0 : F7)) (-(m1 : F7)) (-(m2 : F7)))) n0 + cκ n1 * cθ + cκ n2 * cθ ^ 2 = 0 →
    n0 = 0 ∧ n1 = 0 ∧ n2 = 0 := by
  intro n0 n1 n2 _ _ h
  have k0 : ∀ x : F7,
      ((cκ : KH (Cub (-(m0 : F7)) (-(m1 : F7)) (-(m2 : F7)))) x).x0 = x := fun x => rfl
  have k1 : ∀ x : F7,
      ((cκ : KH (Cub (-(m0 : F7)) (-(m1 : F7)) (-(m2 : F7)))) x).x1 = 0 := fun x => rfl
  have k2 : ∀ x : F7,
      ((cκ : KH (Cub (-(m0 : F7)) (-(m1 : F7)) (-(m2 : F7)))) x).x2 = 0 := fun x => rfl
  have t0 : (cθ : Cub (-(m0 : F7)) (-(m1 : F7)) (-(m2 : F7))).x0 = 0 := rfl
  have t1 : (cθ : Cub (-(m0 : F7)) (-(m1 : F7)) (-(m2 : F7))).x1 = 1 := rfl
  have t2 : (cθ : Cub (-(m0 : F7)) (-(m1 : F7)) (-(m2 : F7))).x2 = 0 := rfl
  have hsq : (cθ : Cub (-(m0 : F7)) (-(m1 : F7)) (-(m2 : F7))) ^ 2 = cθ * cθ := pow_two _
  rw [hsq] at h
  have h0 := congrArg Cub.x0 h
  have h1 := congrArg Cub.x1 h
  have h2 := congrArg Cub.x2 h
  simp only [Cub.add_x0, Cub.add_x1, Cub.add_x2, Cub.mul_x0, Cub.mul_x1, Cub.mul_x2, k0, k1, k2,
    t0, t1, t2, Cub.zero_x0, Cub.zero_x1, Cub.zero_x2, mul_zero, zero_mul, mul_one, one_mul,
    add_zero, zero_add] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h0
  · linear_combination h1
  · linear_combination h2

/-! ## Regular residues -/

theorem regular_b {a b d : ZMod 7} (h : Cen22.regular a b d = true) : b ≠ 0 := by
  rintro rfl
  simp [Cen22.regular] at h

/-! ## Units and closeness -/

theorem unit_of_close {u v : C7} (hu : ‖u‖ = 1) (h : ‖u - v‖ < 1) : ‖v‖ = 1 := by
  have e : v = u + (v - u) := by ring
  rw [e, nadd_of_lt (by rw [norm_sub_rev, hu]; exact h), hu]

theorem frac_facts {p : C7} (n1 : ‖p‖ = 1) (n2 : ‖1 - p‖ = 1) :
    p / (1 - p) * (1 - p) = p ∧ ‖p / (1 - p)‖ = 1 ∧ ‖1 + p / (1 - p)‖ = 1 := by
  have h0 : (1 : C7) - p ≠ 0 := fun h => by rw [h, norm_zero] at n2; exact zero_ne_one n2
  have e1 : p / (1 - p) * (1 - p) = p := div_mul_cancel₀ p h0
  refine ⟨e1, by rw [norm_div, n1, n2, div_one], ?_⟩
  have e2 : (1 + p / (1 - p)) * (1 - p) = 1 := by linear_combination e1
  have e := congrArg norm e2
  rw [norm_mul, n2, mul_one, norm_one] at e
  exact e

theorem base_facts {X0 : C7} (n1 : ‖X0‖ = 1) (n2 : ‖1 + X0‖ = 1) :
    X0 * (1 - X0 / (1 + X0)) = X0 / (1 + X0) ∧ ‖X0 / (1 + X0)‖ = 1 ∧
      ‖1 - X0 / (1 + X0)‖ = 1 := by
  have h0 : (1 : C7) + X0 ≠ 0 := fun h => by rw [h, norm_zero] at n2; exact zero_ne_one n2
  have e1 : (1 - X0 / (1 + X0)) * (1 + X0) = 1 := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ h0]
    ring
  have n3 : ‖1 - X0 / (1 + X0)‖ = 1 := by
    have e := congrArg norm e1
    rw [norm_mul, n2, mul_one, norm_one] at e
    exact e
  have n4 : ‖X0 / (1 + X0)‖ = 1 := by rw [norm_div, n1, n2, div_one]
  have e2 : X0 * (1 - X0 / (1 + X0)) = X0 / (1 + X0) := by
    rw [eq_div_iff h0, mul_assoc, e1, mul_one]
  exact ⟨e2, n4, n3⟩

/-- Distance to the base point in the `x`-coordinate. -/
theorem abs_close {p X0 x0 : C7} (n2 : ‖1 - p‖ = 1) (hXp : p / (1 - p) * (1 - p) = p)
    (hX0 : X0 * (1 - x0) = x0) (n1x0 : ‖1 - x0‖ = 1) :
    ‖p - x0‖ = ‖p / (1 - p) - X0‖ := by
  have e : p - x0 = (p / (1 - p) - X0) * (1 - x0) * (1 - p) := by
    linear_combination (-(1 - x0)) * hXp + (1 - p) * hX0
  rw [e, norm_mul, norm_mul, n1x0, n2, mul_one, mul_one]

/-! ## The base point -/

/-- `X₀ = θO - a`. -/
def bX (aq : ℚ) (θO : C7) : C7 := θO - aq

/-- `Y₀ = b²/θO - d`. -/
def bY (bq dq : ℚ) (θO : C7) : C7 := (bq : C7) ^ 2 / θO - dq

/-- `x₀ = X₀/(1 + X₀)`. -/
def bx (aq : ℚ) (θO : C7) : C7 := bX aq θO / (1 + bX aq θO)

/-- `y₀ = Y₀/(1 + Y₀)`. -/
def byy (bq dq : ℚ) (θO : C7) : C7 := bY bq dq θO / (1 + bY bq dq θO)

/-- The defect of the first Nahm equation at the base point. -/
def eta1 (m : ℕ) (α β : ℤ) (aq bq dq : ℚ) (θO : C7) : C7 :=
  bx aq θO ^ α * byy bq dq θO ^ β / (1 - bx aq θO) ^ m - 1

/-- The defect of the second Nahm equation at the base point. -/
def eta2 (m : ℕ) (β δ : ℤ) (aq bq dq : ℚ) (θO : C7) : C7 :=
  bx aq θO ^ β * byy bq dq θO ^ δ / (1 - byy bq dq θO) ^ m - 1

/-- `ε = bη₁ - θOη₂`, the Eisenstein quantity of `Disc14.disc_core`. -/
def epsC (m : ℕ) (α β δ : ℤ) (aq bq dq : ℚ) (θO : C7) : C7 :=
  bq * eta1 m α β aq bq dq θO - θO * eta2 m β δ aq bq dq θO

/-- Discreteness of `ℚ⟮θO⟯`. -/
def Disc (θO : C7) : Prop :=
  ∀ z ∈ IntermediateField.adjoin ℚ ({θO} : Set C7), z = 0 ∨ ∃ k : ℤ, ‖z‖ = 7 ^ k

theorem mem_eps (m : ℕ) (α β δ : ℤ) (aq bq dq : ℚ) (θO : C7) :
    epsC m α β δ aq bq dq θO ∈ IntermediateField.adjoin ℚ ({θO} : Set C7) ∧
      eta1 m α β aq bq dq θO ∈ IntermediateField.adjoin ℚ ({θO} : Set C7) ∧
      eta2 m β δ aq bq dq θO ∈ IntermediateField.adjoin ℚ ({θO} : Set C7) := by
  set F := IntermediateField.adjoin ℚ ({θO} : Set C7) with hF
  have hθ : θO ∈ F := IntermediateField.mem_adjoin_simple_self ℚ θO
  have hr : ∀ q : ℚ, (q : C7) ∈ F := fun q => SubfieldClass.ratCast_mem F q
  have h1 : (1 : C7) ∈ F := one_mem F
  have hX : bX aq θO ∈ F := sub_mem hθ (hr aq)
  have hY : bY bq dq θO ∈ F := sub_mem (div_mem (pow_mem (hr bq) 2) hθ) (hr dq)
  have hx : bx aq θO ∈ F := div_mem hX (add_mem h1 hX)
  have hy : byy bq dq θO ∈ F := div_mem hY (add_mem h1 hY)
  have he1 : eta1 m α β aq bq dq θO ∈ F :=
    sub_mem (div_mem (mul_mem (zpow_mem hx α) (zpow_mem hy β)) (pow_mem (sub_mem h1 hx) m)) h1
  have he2 : eta2 m β δ aq bq dq θO ∈ F :=
    sub_mem (div_mem (mul_mem (zpow_mem hx β) (zpow_mem hy δ)) (pow_mem (sub_mem h1 hy) m)) h1
  exact ⟨sub_mem (mul_mem (hr bq) he1) (mul_mem hθ he2), he1, he2⟩

/-- A point in the disc is close to the base point. -/
theorem close_point {aq bq dq : ℚ} {θO : C7} (nb : ‖(bq : C7)‖ ≤ 1) (nθ : ‖θO‖ = 1) {X Y : C7}
    (hD : ‖hessDet (aq : C7) bq dq X Y‖ < 1) (hc : ‖(aq : C7) + X - θO‖ < 1) :
    ‖X - bX aq θO‖ < 1 ∧ ‖Y - bY bq dq θO‖ < 1 := by
  have hθ0 : θO ≠ 0 := fun h => by rw [h, norm_zero] at nθ; exact zero_ne_one nθ
  constructor
  · have e : X - bX aq θO = (aq : C7) + X - θO := by unfold bX; ring
    rw [e]
    exact hc
  · have nh : ‖(aq : C7) + X‖ = 1 := by
      have e : (aq : C7) + X = θO + ((aq : C7) + X - θO) := by ring
      rw [e, nadd_of_lt (by rw [nθ]; exact hc), nθ]
    have hY0 : θO * ((dq : C7) + bY bq dq θO) = (bq : C7) ^ 2 := by
      have e : (dq : C7) + bY bq dq θO = (bq : C7) ^ 2 / θO := by unfold bY; ring
      rw [e, mul_comm, div_mul_cancel₀ _ hθ0]
    have key : θO * ((aq : C7) + X) * (Y - bY bq dq θO) =
        (bq : C7) ^ 2 * (θO - ((aq : C7) + X)) + θO * hessDet (aq : C7) bq dq X Y := by
      unfold hessDet
      linear_combination (-((aq : C7) + X)) * hY0
    have n1 : ‖(bq : C7) ^ 2 * (θO - ((aq : C7) + X))‖ < 1 := by
      have hc' : ‖θO - ((aq : C7) + X)‖ < 1 := by rw [norm_sub_rev]; exact hc
      rw [norm_mul, norm_pow]
      calc ‖(bq : C7)‖ ^ 2 * ‖θO - ((aq : C7) + X)‖ ≤ 1 * ‖θO - ((aq : C7) + X)‖ :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) nb) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hc'
    have n2 : ‖θO * hessDet (aq : C7) bq dq X Y‖ < 1 := by
      rw [norm_mul, nθ, one_mul]
      exact hD
    have e := congrArg norm key
    rw [norm_mul, norm_mul, nθ, nh, one_mul, one_mul] at e
    rw [e]
    exact nlt_add n1 n2

/-! ## The dichotomy -/

/-- **The residue disc of a centre.** `S` is a finite set of solutions of the Nahm equations with
`x, 1 - x, y, 1 - y` units, `D` small and `h = a + X` in the disc of `θO`. Either `‖ε‖ = 1/7`
and the disc has at most three solutions, each with `‖h - θO‖³ = 1/7`, or `‖ε‖ ≤ 1/49` and every
solution has `‖h - θO‖² ≤ 1/7`. -/
theorem tau_cases {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (hβ : ‖(β : C7)‖ = 1)
    {aq bq dq : ℚ} (ha : (aq : C7) * m = α) (hb : (bq : C7) * m = β) (hd : (dq : C7) * m = δ)
    {θO : C7} (hdisc : Disc θO) (nθ : ‖θO‖ = 1)
    (hq : ‖Cubic22.qcub (aq : C7) bq dq θO‖ ≤ 7⁻¹) (hdq : ‖Cubic22.dqcub (aq : C7) bq dq θO‖ = 1)
    (S : Finset (C7 × C7))
    (hS : ∀ p ∈ S, (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1‖ = 1 ∧ ‖1 - p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
      ‖hessDet (aq : C7) bq dq (p.1 / (1 - p.1)) (p.2 / (1 - p.2))‖ < 1 ∧
      ‖(aq : C7) + p.1 / (1 - p.1) - θO‖ < 1)
    (hne : S.Nonempty) :
    (‖epsC m α β δ aq bq dq θO‖ = 7⁻¹ ∨ ‖epsC m α β δ aq bq dq θO‖ ≤ 7⁻¹ ^ 2) ∧
      (‖epsC m α β δ aq bq dq θO‖ = 7⁻¹ →
        S.card ≤ 3 ∧ ∀ p ∈ S, ‖(aq : C7) + p.1 / (1 - p.1) - θO‖ ^ 3 = 7⁻¹) ∧
      (‖epsC m α β δ aq bq dq θO‖ ≤ 7⁻¹ ^ 2 →
        ∀ p ∈ S, ‖(aq : C7) + p.1 / (1 - p.1) - θO‖ ^ 2 ≤ 7⁻¹) := by
  classical
  obtain ⟨p0, hp0⟩ := hne
  have nm : ‖(m : C7)‖ = 1 := NahmDR.Branch7.C7.norm_natCast_eq_one hm
  have nb : ‖(bq : C7)‖ = 1 := by
    have e := congrArg norm hb
    rw [norm_mul, nm, mul_one] at e
    rw [e]
    exact hβ
  -- every point of `S` is close to the base point
  have hcl : ∀ p ∈ S, ‖p.1 / (1 - p.1) - bX aq θO‖ < 1 ∧
      ‖p.2 / (1 - p.2) - bY bq dq θO‖ < 1 := by
    intro p hp
    obtain ⟨-, -, -, -, -, -, hDp, hcp⟩ := hS p hp
    exact close_point nb.le nθ hDp hcp
  -- the base point
  obtain ⟨-, -, n1, n2, n3, n4, -, -⟩ := hS p0 hp0
  obtain ⟨-, nXp, n1Xp⟩ := frac_facts n1 n2
  obtain ⟨-, nYp, n1Yp⟩ := frac_facts n3 n4
  obtain ⟨c1, c2⟩ := hcl p0 hp0
  have nX0 : ‖bX aq θO‖ = 1 := unit_of_close nXp c1
  have n1X0 : ‖1 + bX aq θO‖ = 1 := by
    refine unit_of_close n1Xp ?_
    rw [show (1 + p0.1 / (1 - p0.1)) - (1 + bX aq θO) = p0.1 / (1 - p0.1) - bX aq θO by ring]
    exact c1
  have nY0 : ‖bY bq dq θO‖ = 1 := unit_of_close nYp c2
  have n1Y0 : ‖1 + bY bq dq θO‖ = 1 := by
    refine unit_of_close n1Yp ?_
    rw [show (1 + p0.2 / (1 - p0.2)) - (1 + bY bq dq θO) = p0.2 / (1 - p0.2) - bY bq dq θO by
      ring]
    exact c2
  have hXx0 : bX aq θO * (1 - bx aq θO) = bx aq θO := (base_facts nX0 n1X0).1
  have nx0 : ‖bx aq θO‖ = 1 := (base_facts nX0 n1X0).2.1
  have n1x0 : ‖1 - bx aq θO‖ = 1 := (base_facts nX0 n1X0).2.2
  have hYy0 : bY bq dq θO * (1 - byy bq dq θO) = byy bq dq θO := (base_facts nY0 n1Y0).1
  have ny0 : ‖byy bq dq θO‖ = 1 := (base_facts nY0 n1Y0).2.1
  have n1y0 : ‖1 - byy bq dq θO‖ = 1 := (base_facts nY0 n1Y0).2.2
  have h1x0 : (1 : C7) - bx aq θO ≠ 0 := fun h => by rw [h, norm_zero] at n1x0; exact zero_ne_one n1x0
  have h1y0 : (1 : C7) - byy bq dq θO ≠ 0 := fun h => by
    rw [h, norm_zero] at n1y0
    exact zero_ne_one n1y0
  -- distances to the base point
  have dx : ∀ p ∈ S, ‖p.1 - bx aq θO‖ = ‖p.1 / (1 - p.1) - bX aq θO‖ := by
    intro p hp
    obtain ⟨-, -, q1, q2, -, -, -, -⟩ := hS p hp
    exact abs_close q2 (frac_facts q1 q2).1 hXx0 n1x0
  have dy : ∀ p ∈ S, ‖p.2 - byy bq dq θO‖ = ‖p.2 / (1 - p.2) - bY bq dq θO‖ := by
    intro p hp
    obtain ⟨-, -, -, -, q3, q4, -, -⟩ := hS p hp
    exact abs_close q4 (frac_facts q3 q4).1 hYy0 n1y0
  -- the defects
  have E10 : bx aq θO ^ α * byy bq dq θO ^ β =
      (1 + eta1 m α β aq bq dq θO) * (1 - bx aq θO) ^ m := by
    have e : (1 : C7) + eta1 m α β aq bq dq θO =
        bx aq θO ^ α * byy bq dq θO ^ β / (1 - bx aq θO) ^ m := by
      unfold eta1
      ring
    rw [e, div_mul_cancel₀ _ (pow_ne_zero m h1x0)]
  have E20 : bx aq θO ^ β * byy bq dq θO ^ δ =
      (1 + eta2 m β δ aq bq dq θO) * (1 - byy bq dq θO) ^ m := by
    have e : (1 : C7) + eta2 m β δ aq bq dq θO =
        bx aq θO ^ β * byy bq dq θO ^ δ / (1 - byy bq dq θO) ^ m := by
      unfold eta2
      ring
    rw [e, div_mul_cancel₀ _ (pow_ne_zero m h1y0)]
  obtain ⟨P1, P2, -, -, -, -, -, -⟩ := hS p0 hp0
  have cx : ‖p0.1 - bx aq θO‖ < 1 := by rw [dx p0 hp0]; exact c1
  have cy : ‖p0.2 - byy bq dq θO‖ < 1 := by rw [dy p0 hp0]; exact c2
  have cz1 : ‖(1 - p0.1) - (1 - bx aq θO)‖ < 1 := by
    rw [show (1 - p0.1) - (1 - bx aq θO) = -(p0.1 - bx aq θO) by ring, norm_neg]
    exact cx
  have cz2 : ‖(1 - p0.2) - (1 - byy bq dq θO)‖ < 1 := by
    rw [show (1 - p0.2) - (1 - byy bq dq θO) = -(p0.2 - byy bq dq θO) by ring, norm_neg]
    exact cy
  have l1 : ‖eta1 m α β aq bq dq θO‖ < 1 :=
    Eis14.eta_lt_one nx0 ny0 n1x0 E10 P1 cx cy cz1
  have l2 : ‖eta2 m β δ aq bq dq θO‖ < 1 :=
    Eis14.eta_lt_one nx0 ny0 n1y0 E20 P2 cx cy cz2
  obtain ⟨mE, m1, m2⟩ := mem_eps m α β δ aq bq dq θO
  have hη1 : ‖eta1 m α β aq bq dq θO‖ ≤ 7⁻¹ := lt_one_disc (hdisc _ m1) l1
  have hη2 : ‖eta2 m β δ aq bq dq θO‖ ≤ 7⁻¹ := lt_one_disc (hdisc _ m2) l2
  have hεle : ‖epsC m α β δ aq bq dq θO‖ ≤ 7⁻¹ := by
    unfold epsC
    refine Val14.nle_sub ?_ ?_
    · rw [norm_mul, nb, one_mul]
      exact hη1
    · rw [norm_mul, nθ, one_mul]
      exact hη2
  have hdich := dich_disc (hdisc _ mE) hεle
  -- the base point lies on `D = 0`, at the centre
  have hθ0 : θO ≠ 0 := fun h => by rw [h, norm_zero] at nθ; exact zero_ne_one nθ
  have hc0 : (aq : C7) + bX aq θO = θO := by unfold bX; ring
  have hD0 : hessDet (aq : C7) bq dq (bX aq θO) (bY bq dq θO) = 0 := by
    unfold hessDet
    rw [hc0]
    have e : (dq : C7) + bY bq dq θO = (bq : C7) ^ 2 / θO := by unfold bY; ring
    rw [e, mul_comm θO, div_mul_cancel₀ _ hθ0, sub_self]
  have hq0 : ‖Cubic22.qcub (aq : C7) bq dq ((aq : C7) + bX aq θO)‖ ≤ 7⁻¹ := by rw [hc0]; exact hq
  have hdq0 : ‖Cubic22.dqcub (aq : C7) bq dq ((aq : C7) + bX aq θO)‖ = 1 := by rw [hc0]; exact hdq
  have hS' : ∀ p ∈ S, (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1 - bx aq θO‖ < 1 ∧ ‖p.2 - byy bq dq θO‖ < 1 := by
    intro p hp
    obtain ⟨Q1, Q2, -⟩ := hS p hp
    obtain ⟨d1, d2⟩ := hcl p hp
    exact ⟨Q1, Q2, by rw [dx p hp]; exact d1, by rw [dy p hp]; exact d2⟩
  obtain ⟨hE, hN⟩ := Disc14.disc_core (a := (aq : C7)) (b := (bq : C7)) (d := (dq : C7))
    (x0 := bx aq θO) (y0 := byy bq dq θO) (X := bX aq θO) (Y := bY bq dq θO)
    (η1 := eta1 m α β aq bq dq θO) (η2 := eta2 m β δ aq bq dq θO) hm hβ ha hb hd nx0 n1x0 ny0
    n1y0 hXx0 hYy0 hη1 hη2 E10 E20 hD0 hq0 hdq0 S hS'
  rw [hc0] at hE hN
  -- back to `h - θO`
  have hrel : ∀ p ∈ S, ‖(p.1 - bx aq θO) / bx aq θO‖ = ‖(aq : C7) + p.1 / (1 - p.1) - θO‖ := by
    intro p hp
    rw [norm_div, nx0, div_one, dx p hp]
    congr 1
    unfold bX
    ring
  refine ⟨hdich, fun h => ?_, fun h p hp => ?_⟩
  · obtain ⟨hcard, hpts⟩ := hE h
    exact ⟨hcard, fun p hp => by rw [← hrel p hp]; exact hpts p hp⟩
  · rw [← hrel p hp]
    exact hN h p hp

end NahmDR.Ctr14
