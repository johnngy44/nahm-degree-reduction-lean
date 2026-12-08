import NahmDR.BP24Asm
import NahmDR.Thm221

/-!
# The boundary pairs: no field in the controlled chart

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 24.17 and
24.19, for the two boundary pairs `z = 0` and `z = −1` (written `z = 1` here; the third pair is
their transpose). The matrix is `(a b; b t)` and the coordinates of Section 24.17 are

  `τ = 1/C`,  `u = (B − 1)/C` or `B/C + 1`,  `ℓ = u` or `u − 1`,
  `εa = a/t − ℓ²`,  `εb = (b − 1)/t − ℓ`,  `εR = tτ²r − (1/2 + tτ²/24)`,  `Q = (XY − 1)/t`.

* `eqn_of_lam`: in these coordinates `λ₁ = r`, `λ₂ = λ₃ = λ₄ = 0` are the four normalized
  equations `Eᵢ = 0` of `BP24Loc`.
* `bp_places` (over `ℂ₇`, the places indexed by `ι`): either there is no place, or `p = 0` and
  `XY = 1` at every place (`bp_core`, `Chart.Q_zero`).
* `bp_field`: **no number field.** Let `K = ℚ(x, y)` with the Nahm equations, the four global
  units, `λ₁ = r ∈ ℚ`, `λ₂ = λ₃ = λ₄ = 0`, and a real embedding. If every embedding of `K` into
  `ℚ̄₇` is in the controlled chart (the entry table of Section 24.16, not yet formalized: it is a
  hypothesis here), there is a contradiction. For `p = 0`: `XY = 1` gives `x + y = 1`, and the
  matrix is `(0, 1, t)` or `(t, 1 − t, t)`; the Nahm equations give `y^δ = 1` or `(x/y)^δ = 1`
  with `δ ≠ 0`, so at the real embedding `y = ±1` or `x = ±y`; then `1 + Y = 1/2` or `1 + X = 2`,
  which are not units.
* `bp_field_swap`: the same for the transposed data (`x ↔ y`, `a ↔ d`, `B ↔ C`); for `z = 0`
  this is the third boundary pair.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.Lemma223
  NahmDR.Thm221

namespace NahmDR.BP

/-! ## Division in a field -/

theorem mul_of_div_eq {F : Type*} [Field F] {a t c : F} (ht : t ≠ 0) (h : a / t = c) :
    a = c * t := by
  rw [← h, div_mul_cancel₀ a ht]

theorem eq_of_div_eq {F : Type*} [Field F] {a b t : F} (ht : t ≠ 0) (h : a / t = b / t) :
    a = b := by
  have h2 := mul_of_div_eq ht h
  rwa [div_mul_cancel₀ b ht] at h2

theorem cancel_aux {F : Type*} [Field F] {A Bd Cd : F} (hA : A ≠ 0) (hB : Bd ≠ 0)
    (h : A = Cd * (A / Bd)) : Cd = Bd := by
  have hdiv : A / Bd * Bd = A := div_mul_cancel₀ A hB
  have h2 : A * Bd = A * Cd := by linear_combination Bd * h + Cd * hdiv
  exact (mul_left_cancel₀ hA h2).symm

/-! ## The coordinates of Section 24.17 -/

/-- `u = (B − 1)/C` (`z = 0`) or `B/C + 1` (`z = −1`). -/
def uB (z : ℕ) (B C : C7) : C7 := if z = 0 then (B - 1) * C⁻¹ else B * C⁻¹ + 1

theorem uB_zero (B C : C7) : uB 0 B C = (B - 1) * C⁻¹ := if_pos rfl

theorem uB_one (B C : C7) : uB 1 B C = B * C⁻¹ + 1 := if_neg (by norm_num)

theorem ell_zero (u : C7) : ell 0 u = u := if_pos rfl

theorem ell_one (u : C7) : ell 1 u = u - 1 := if_neg (by norm_num)

theorem tauB_zero (u τ : C7) : tauB 0 u τ = τ + u := if_pos rfl

theorem tauB_one (u τ : C7) : tauB 1 u τ = u - 1 := if_neg (by norm_num)

theorem tauB_uB {z : ℕ} (hz : z = 0 ∨ z = 1) {B C : C7} (hC0 : C ≠ 0) :
    tauB z (uB z B C) C⁻¹ / C⁻¹ = B := by
  have hi : C⁻¹ ≠ 0 := inv_ne_zero hC0
  rcases hz with rfl | rfl
  · have e : C⁻¹ + (B - 1) * C⁻¹ = B * C⁻¹ := by ring
    rw [tauB_zero, uB_zero, e, mul_div_assoc, div_self hi, mul_one]
  · have e : B * C⁻¹ + 1 - 1 = B * C⁻¹ := by ring
    rw [tauB_one, uB_one, e, mul_div_assoc, div_self hi, mul_one]

theorem isRat_uB (z : ℕ) {B C : C7} (qB : IsRat B) (qC : IsRat C) : IsRat (uB z B C) := by
  unfold uB
  split_ifs
  · exact (qB.sub isRat_one).mul qC.inv
  · exact (qB.mul qC.inv).add isRat_one

theorem isRat_ell (z : ℕ) {u : C7} (qu : IsRat u) : IsRat (ell z u) := by
  unfold ell
  split_ifs
  · exact qu
  · exact qu.sub isRat_one

/-- **The four normalized equations** are `λ₁ = r`, `λ₂ = λ₃ = λ₄ = 0` in the coordinates of
Section 24.17. -/
theorem eqn_of_lam {z : ℕ} (hz : z = 0 ∨ z = 1) {a b t B C r X Y : C7} (ht0 : t ≠ 0)
    (hC0 : C ≠ 0) (hX0 : X ≠ 0) (h1 : lam a b t B C X Y 1 = r)
    (hl : ∀ j ∈ [2, 3, 4], lam a b t B C X Y j = 0) {i : ℕ} (hi : i ≤ 3) :
    Eqn z i t (uB z B C) C⁻¹ X ((X * Y - 1) / t) (a / t - ell z (uB z B C) ^ 2)
      ((b - 1) / t - ell z (uB z B C)) (t * C⁻¹ ^ 2 * r - (1 / 2 + t * C⁻¹ ^ 2 / 24)) = 0 := by
  have ea : aP z t (uB z B C) (a / t - ell z (uB z B C) ^ 2) = a := by
    unfold aP
    have e : ell z (uB z B C) ^ 2 + (a / t - ell z (uB z B C) ^ 2) = a / t := by ring
    rw [e, mul_comm, div_mul_cancel₀ a ht0]
  have eb : bP z t (uB z B C) ((b - 1) / t - ell z (uB z B C)) = b := by
    unfold bP
    have e : ell z (uB z B C) + ((b - 1) / t - ell z (uB z B C)) = (b - 1) / t := by ring
    rw [e, mul_comm, div_mul_cancel₀ (b - 1) ht0]
    ring
  have eB : tauB z (uB z B C) C⁻¹ / C⁻¹ = B := tauB_uB hz hC0
  have eC : (C⁻¹)⁻¹ = C := inv_inv C
  have eY : yP t X ((X * Y - 1) / t) = Y := by
    unfold yP
    have e : t * ((X * Y - 1) / t) = X * Y - 1 := by rw [mul_comm, div_mul_cancel₀ _ ht0]
    rw [e]
    have h := inv_mul_cancel₀ hX0
    linear_combination Y * h
  have eD : hP z t (uB z B C) X ((X * Y - 1) / t) (a / t - ell z (uB z B C) ^ 2)
      ((b - 1) / t - ell z (uB z B C)) = hessDet a b t X Y := by
    unfold hP
    rw [ea, eb, eY]
  unfold Eqn
  rw [ea, eb, eB, eC, eY, eD]
  by_cases h0 : i = 0
  · subst h0
    have hP1 : Psi a b t B C X Y (0 + 1) = hessDet a b t X Y ^ 3 * r := Asm22.Psi_one h1
    have ht1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
    rw [if_pos rfl, hP1]
    generalize hessDet a b t X Y = D
    linear_combination (-(C⁻¹ ^ 2 * X ^ 3 * D ^ 3 * r * t⁻¹ ^ 2)) * ht1
  · have hmem : i + 1 ∈ [2, 3, 4] := by
      simp
      omega
    rw [if_neg h0, Asm22.Psi_zero (hl (i + 1) hmem), mul_zero, zero_div, sub_zero]

/-! ## The places over `ℂ₇` -/

set_option maxHeartbeats 1000000 in
/-- **The places of a boundary pair in the controlled chart.** Either there is no place, or
`p = 0` (so `εa = εb = 0`, `u = 0`) and `XY = 1` at every place. -/
theorem bp_places {ι : Type*} [Fintype ι] {z : ℕ} (hz : z = 0 ∨ z = 1) {a b t B C r : C7}
    (qa : IsRat a) (qb : IsRat b) (qt : IsRat t) (qB : IsRat B) (qC : IsRat C) (qr : IsRat r)
    (ht0 : t ≠ 0) (hC0 : C ≠ 0) (Xc Yc : ι → C7) (h1 : ∀ i, lam a b t B C (Xc i) (Yc i) 1 = r)
    (hl : ∀ i, ∀ j ∈ [2, 3, 4], lam a b t B C (Xc i) (Yc i) j = 0)
    (hC : ∀ i, Chart z t (uB z B C) C⁻¹ (Xc i) ((Xc i * Yc i - 1) / t)
      (a / t - ell z (uB z B C) ^ 2) ((b - 1) / t - ell z (uB z B C))
      (t * C⁻¹ ^ 2 * r - (1 / 2 + t * C⁻¹ ^ 2 / 24)))
    (hinj : ∀ i j, Xc i = Xc j → Yc i = Yc j → i = j)
    (nX : ∏ i, Xc i = 1 ∨ ∏ i, Xc i = -1)
    (nX1 : ∏ i, (1 + Xc i) = 1 ∨ ∏ i, (1 + Xc i) = -1) :
    IsEmpty ι ∨ ((a / t - ell z (uB z B C) ^ 2 = 0 ∧ (b - 1) / t - ell z (uB z B C) = 0 ∧
      uB z B C = 0) ∧ ∀ i, Xc i * Yc i = 1) := by
  have hX0 : ∀ i, Xc i ≠ 0 := fun i h => by
    have := (hC i).hX
    rw [h, norm_zero] at this
    norm_num at this
  have hi : C⁻¹ ≠ 0 := inv_ne_zero hC0
  have hE : ∀ i k, k ≤ 3 → Eqn z k t (uB z B C) C⁻¹ (Xc i) ((Xc i * Yc i - 1) / t)
      (a / t - ell z (uB z B C) ^ 2) ((b - 1) / t - ell z (uB z B C))
      (t * C⁻¹ ^ 2 * r - (1 / 2 + t * C⁻¹ ^ 2 / 24)) = 0 := fun i k hk =>
    eqn_of_lam hz ht0 hC0 (hX0 i) (h1 i) (hl i) hk
  -- the rational parameters
  have qu : IsRat (uB z B C) := isRat_uB z qB qC
  have ql : IsRat (ell z (uB z B C)) := isRat_ell z qu
  have ra : IsRat (a / t - ell z (uB z B C) ^ 2) := by
    rw [div_eq_mul_inv]
    exact (qa.mul qt.inv).sub (ql.pow 2)
  have rb : IsRat ((b - 1) / t - ell z (uB z B C)) := by
    rw [div_eq_mul_inv]
    exact ((qb.sub isRat_one).mul qt.inv).sub ql
  have q24 : IsRat (24 : C7) := by
    refine ⟨24, ?_⟩
    simp
  have rR : IsRat (t * C⁻¹ ^ 2 * r - (1 / 2 + t * C⁻¹ ^ 2 / 24)) := by
    have e : t * C⁻¹ ^ 2 * r - (1 / 2 + t * C⁻¹ ^ 2 / 24) =
        t * C⁻¹ ^ 2 * r - (1 * (2 : C7)⁻¹ + t * C⁻¹ ^ 2 * (24 : C7)⁻¹) := by ring
    rw [e]
    exact ((qt.mul (qC.inv.pow 2)).mul qr).sub
      ((isRat_one.mul isRat_two.inv).add ((qt.mul (qC.inv.pow 2)).mul q24.inv))
  have rρ : IsRat (uB z B C * C⁻¹) := qu.mul qC.inv
  by_cases hp : a / t - ell z (uB z B C) ^ 2 ≠ 0 ∨ (b - 1) / t - ell z (uB z B C) ≠ 0 ∨
      t * C⁻¹ ^ 2 * r - (1 / 2 + t * C⁻¹ ^ 2 / 24) ≠ 0 ∨ uB z B C * C⁻¹ ≠ 0
  · left
    refine bp_core hz ra rb rR rρ hp Xc (fun i => (Xc i * Yc i - 1) / t) hC hE
      (fun i j hx hq => hinj i j hx ?_) nX nX1
    -- `Y` from `X` and `Q`
    have hq' : (Xc i * Yc i - 1) / t = (Xc j * Yc j - 1) / t := hq
    have e1 : Xc i * Yc i - 1 = Xc j * Yc j - 1 := eq_of_div_eq ht0 hq'
    have e2 : Xc i * (Yc i - Yc j) = 0 := by
      rw [← hx] at e1
      linear_combination e1
    rcases mul_eq_zero.mp e2 with h | h
    · exact absurd h (hX0 i)
    · exact sub_eq_zero.mp h
  · right
    have ha0 : a / t - ell z (uB z B C) ^ 2 = 0 := by
      by_contra h
      exact hp (Or.inl h)
    have hb0 : (b - 1) / t - ell z (uB z B C) = 0 := by
      by_contra h
      exact hp (Or.inr (Or.inl h))
    have hR0 : t * C⁻¹ ^ 2 * r - (1 / 2 + t * C⁻¹ ^ 2 / 24) = 0 := by
      by_contra h
      exact hp (Or.inr (Or.inr (Or.inl h)))
    have hρ0 : uB z B C * C⁻¹ = 0 := by
      by_contra h
      exact hp (Or.inr (Or.inr (Or.inr h)))
    have hu0 : uB z B C = 0 := (mul_eq_zero.mp hρ0).resolve_right hi
    refine ⟨⟨ha0, hb0, hu0⟩, fun i => ?_⟩
    have hQ := (hC i).Q_zero hz (hE i 0 (by norm_num)) ha0 hb0 hR0 hρ0
    have h := mul_of_div_eq ht0 hQ
    rw [zero_mul] at h
    exact sub_eq_zero.mp h

/-! ## The number field -/

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- `1/2` is not an algebraic integer. -/
theorem half_not_integral : ¬ IsIntegral ℤ ((2 : K)⁻¹) := by
  intro h
  have e : (2 : K)⁻¹ = algebraMap ℚ K ((2 : ℚ)⁻¹) := by
    rw [map_inv₀, map_ofNat]
  rw [e] at h
  have h' : IsIntegral ℤ ((2 : ℚ)⁻¹) :=
    (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp h
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h'
  have hn2 : ((n : ℤ) : ℚ) = (2 : ℚ)⁻¹ := (eq_intCast (algebraMap ℤ ℚ) n).symm.trans hn
  have h2 : (2 : ℚ) * (n : ℚ) = 1 := by
    rw [hn2]
    norm_num
  have h3 : (2 : ℤ) * n = 1 := by exact_mod_cast h2
  omega

/-- At a real embedding, `w^δ = 1` with `δ ≠ 0` gives `w = ±1`. -/
theorem pm_one_of_zpow (ρ : K →+* ℝ) {w : K} {δ : ℤ} (hδ : δ ≠ 0) (h : w ^ δ = 1) :
    w = 1 ∨ w = -1 := by
  obtain ⟨n, hw, hn0⟩ : ∃ n : ℕ, w ^ n = 1 ∧ n ≠ 0 := by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg δ
    · refine ⟨n, ?_, fun h0 => hδ (by simp [h0])⟩
      rwa [zpow_natCast] at h
    · refine ⟨n, ?_, fun h0 => hδ (by simp [h0])⟩
      rw [zpow_neg, zpow_natCast, inv_eq_one] at h
      exact h
  have hr : ρ w ^ n = 1 := by rw [← map_pow, hw, map_one]
  have habs : |ρ w| ^ n = 1 := by rw [← abs_pow, hr, abs_one]
  have h1 : |ρ w| = 1 := by
    rcases lt_trichotomy |ρ w| 1 with hlt | heq | hgt
    · exact absurd habs (pow_lt_one₀ (abs_nonneg _) hlt hn0).ne
    · exact heq
    · exact absurd habs (one_lt_pow₀ hgt hn0).ne'
  rcases (abs_eq zero_le_one).mp h1 with h2 | h2
  · left
    exact ρ.injective (by rw [h2, map_one])
  · right
    exact ρ.injective (by rw [h2, map_neg, map_one])

variable [FiniteDimensional ℚ K]

set_option maxHeartbeats 2000000 in
/-- **No number field for a boundary pair in the controlled chart** (Sections 24.18–24.19, for
`z = 0` and `z = −1`, written `z = 1`). `K = ℚ(x, y)` with the Nahm equations of the matrix
`(a b; b t) = (α/m, β/m; β/m, δ/m)`, the four global units, `λ₁ = r ∈ ℚ`, `λ₂ = λ₃ = λ₄ = 0`,
a real embedding, and every embedding into `ℚ̄₇` in the controlled chart. -/
theorem bp_field {z : ℕ} (hz : z = 0 ∨ z = 1) {m : ℕ} {α β δ : ℤ} (hm : m ≠ 0)
    (aq bq tq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : tq * m = δ)
    (ht0 : tq ≠ 0) (hC0 : Cq ≠ 0) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ α * y ^ β)
    (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hl1 : lam (aq : K) (bq : K) (tq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam (aq : K) (bq : K) (tq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (gX : IsGlobalUnit (x / (1 - x))) (gX1 : IsGlobalUnit (1 + x / (1 - x)))
    (gY : IsGlobalUnit (y / (1 - y))) (gY1 : IsGlobalUnit (1 + y / (1 - y))) (ρ : K →+* ℝ)
    (hchart : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      Chart z (tq : C7) (uB z (Bq : C7) (Cq : C7)) (Cq : C7)⁻¹ (emb σ (x / (1 - x)))
        ((emb σ (x / (1 - x)) * emb σ (y / (1 - y)) - 1) / (tq : C7))
        ((aq : C7) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7)) ^ 2)
        (((bq : C7) - 1) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7)))
        ((tq : C7) * (Cq : C7)⁻¹ ^ 2 * (rq : C7) -
          (1 / 2 + (tq : C7) * (Cq : C7)⁻¹ ^ 2 / 24))) : False := by
  classical
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  obtain ⟨X, hXd⟩ : ∃ X : K, X = x / (1 - x) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : K, Y = y / (1 - y) := ⟨_, rfl⟩
  have hl0 : ∀ j ∈ [2, 3, 4],
      lam (aq : K) (bq : K) (tq : K) (Bq : K) (Cq : K) X Y j = 0 := by
    intro j hj
    rw [hXd, hYd]
    exact hl j hj
  have hch : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      Chart z (tq : C7) (uB z (Bq : C7) (Cq : C7)) (Cq : C7)⁻¹ (emb σ X)
        ((emb σ X * emb σ Y - 1) / (tq : C7))
        ((aq : C7) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7)) ^ 2)
        (((bq : C7) - 1) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7)))
        ((tq : C7) * (Cq : C7)⁻¹ ^ 2 * (rq : C7) -
          (1 / 2 + (tq : C7) * (Cq : C7)⁻¹ ^ 2 / 24)) := by
    intro σ
    rw [hXd, hYd]
    exact hchart σ
  rw [← hXd, ← hYd] at hl1
  rw [← hXd] at gX gX1
  rw [← hYd] at gY gY1
  have hXx : X * (1 - x) = x := by
    rw [hXd]
    exact div_mul_cancel₀ x h1x
  have hYy : Y * (1 - y) = y := by
    rw [hYd]
    exact div_mul_cancel₀ y h1y
  have uX : X ≠ 0 ∧ IsIntegral ℤ X ∧ IsIntegral ℤ X⁻¹ := gX
  have uY : Y ≠ 0 ∧ IsIntegral ℤ Y ∧ IsIntegral ℤ Y⁻¹ := gY
  have uX1 : 1 + X ≠ 0 ∧ IsIntegral ℤ (1 + X) ∧ IsIntegral ℤ (1 + X)⁻¹ := gX1
  have uY1 : 1 + Y ≠ 0 ∧ IsIntegral ℤ (1 + Y) ∧ IsIntegral ℤ (1 + Y)⁻¹ := gY1
  have hx0 : x ≠ 0 := fun h => uX.1 (by rw [hXd, h, zero_div])
  have hy0 : y ≠ 0 := fun h => uY.1 (by rw [hYd, h, zero_div])
  have htC : (tq : C7) ≠ 0 := Rat.cast_ne_zero.mpr ht0
  have hCC : (Cq : C7) ≠ 0 := Rat.cast_ne_zero.mpr hC0
  -- the equations at the embeddings
  have L : ∀ (σ : K →ₐ[ℚ] PadicAlgCl 7) (j : ℕ),
      emb σ (lam (aq : K) (bq : K) (tq : K) (Bq : K) (Cq : K) X Y j) =
        lam (aq : C7) (bq : C7) (tq : C7) (Bq : C7) (Cq : C7) (emb σ X) (emb σ Y) j := by
    intro σ j
    rw [map_lam (emb σ)]
    rw [map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ),
      map_ratCast (emb σ)]
  have h1' : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      lam (aq : C7) (bq : C7) (tq : C7) (Bq : C7) (Cq : C7) (emb σ X) (emb σ Y) 1 =
        (rq : C7) := fun σ => by rw [← L, hl1, map_ratCast (emb σ)]
  have hl' : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ∀ j ∈ [2, 3, 4],
      lam (aq : C7) (bq : C7) (tq : C7) (Bq : C7) (Cq : C7) (emb σ X) (emb σ Y) j = 0 :=
    fun σ j hj => by rw [← L, hl0 j hj, map_zero (emb σ)]
  -- an embedding is determined by `X` and `Y`
  have hx_of : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ x * (1 + emb σ X) = emb σ X := by
    intro σ
    have e : x * (1 + X) = X := by linear_combination -hXx
    have e' := congrArg (emb σ) e
    rwa [map_mul (emb σ), map_add (emb σ), map_one (emb σ)] at e'
  have hy_of : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ y * (1 + emb σ Y) = emb σ Y := by
    intro σ
    have e : y * (1 + Y) = Y := by linear_combination -hYy
    have e' := congrArg (emb σ) e
    rwa [map_mul (emb σ), map_add (emb σ), map_one (emb σ)] at e'
  have h1X0 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, 1 + emb σ X ≠ 0 := fun σ h => by
    have := (hch σ).h1X
    rw [h, norm_zero] at this
    norm_num at this
  have h1Y0 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, 1 + emb σ Y ≠ 0 := fun σ h => by
    have := unit_norm_emb gY1 σ
    rw [map_add (emb σ), map_one (emb σ), h, norm_zero] at this
    norm_num at this
  have hinj : ∀ σ σ' : K →ₐ[ℚ] PadicAlgCl 7, emb σ X = emb σ' X → emb σ Y = emb σ' Y →
      σ = σ' := by
    intro σ σ' hX hY
    have ex : emb σ x = emb σ' x := by
      have h := (hx_of σ).trans (hX.trans (hx_of σ').symm)
      rw [hX] at h
      exact mul_right_cancel₀ (h1X0 σ') h
    have ey : emb σ y = emb σ' y := by
      have h := (hy_of σ).trans (hY.trans (hy_of σ').symm)
      rw [hY] at h
      exact mul_right_cancel₀ (h1Y0 σ') h
    exact embedding_ext hgen ex ey
  -- the norms
  have nX := unit_prod_emb gX
  have nX1 : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ X) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ X) = -1 := by
    have ec : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (1 + X) =
        ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ X) :=
      Finset.prod_congr rfl fun σ _ => by rw [map_add (emb σ), map_one (emb σ)]
    have h := unit_prod_emb gX1
    rw [ec] at h
    exact h
  -- there is an embedding
  have hpos : 0 < Fintype.card (K →ₐ[ℚ] PadicAlgCl 7) := by
    rw [card_embeddings]
    exact Module.finrank_pos
  obtain ⟨σ0⟩ := Fintype.card_pos_iff.mp hpos
  -- the places
  rcases bp_places hz (isRat_rat aq) (isRat_rat bq) (isRat_rat tq) (isRat_rat Bq) (isRat_rat Cq)
    (isRat_rat rq) htC hCC (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ X)
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ Y) h1' hl' hch hinj nX nX1 with hemp | ⟨hp0, hXY⟩
  · exact hemp.false σ0
  -- `p = 0`: `XY = 1`, so `x + y = 1`
  obtain ⟨ha0, hb0, hu0⟩ := hp0
  have hXYK : X * Y = 1 := by
    have h := hXY σ0
    have h' : emb σ0 (X * Y) = emb σ0 1 := by
      rw [map_mul (emb σ0), map_one (emb σ0)]
      exact h
    exact (emb σ0).injective h'
  have hxy : x + y = 1 := by
    linear_combination (1 - x) * (1 - y) * hXYK - Y * (1 - y) * hXx - x * hYy
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hδ0 : δ ≠ 0 := by
    intro h
    have h' : tq * (m : ℚ) = 0 := by rw [hdq, h, Int.cast_zero]
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact ht0 h''
    · exact hmQ h''
  rcases hz with rfl | rfl
  · -- `(a, b, d) = (0, 1, t)`: `y^δ = 1`
    rw [ell_zero, hu0] at ha0 hb0
    have hb1 : bq = 1 := by
      have h : ((bq : C7) - 1) / (tq : C7) = 0 := by linear_combination hb0
      rcases div_eq_zero_iff.mp h with h' | h'
      · have h'' : (bq : C7) = ((1 : ℚ) : C7) := by
          rw [Rat.cast_one]
          exact sub_eq_zero.mp h'
        exact Rat.cast_injective h''
      · exact absurd h' htC
    have hβ : β = (m : ℤ) := by
      have h : (β : ℚ) = (m : ℚ) := by rw [← hbq, hb1, one_mul]
      exact_mod_cast h
    have e1y : 1 - y = x := by linear_combination -hxy
    rw [e1y, hβ, zpow_natCast] at E2
    have hyδ : y ^ δ = 1 := by
      have h : x ^ m * 1 = x ^ m * y ^ δ := by rw [mul_one]; exact E2
      exact (mul_left_cancel₀ (pow_ne_zero m hx0) h).symm
    rcases pm_one_of_zpow ρ hδ0 hyδ with h | h
    · exact hy1 h
    · have e : 1 + Y = (2 : K)⁻¹ := by
        rw [hYd, h]
        norm_num
      have hint := uY1.2.1
      rw [e] at hint
      exact half_not_integral hint
  · -- `(a, b, d) = (t, 1 − t, t)`: `(x/y)^δ = 1`
    rw [ell_one, hu0] at ha0 hb0
    have hat : aq = tq := by
      have h : (aq : C7) / (tq : C7) = 1 := by linear_combination ha0
      have h' : (aq : C7) = (tq : C7) := by
        have h2 := mul_of_div_eq htC h
        rwa [one_mul] at h2
      exact Rat.cast_injective h'
    have hbt : bq = 1 - tq := by
      have h : ((bq : C7) - 1) / (tq : C7) = -1 := by linear_combination hb0
      have h' : (bq : C7) - 1 = -(tq : C7) := by
        have h2 := mul_of_div_eq htC h
        rwa [neg_one_mul] at h2
      have h'' : (bq : C7) = ((1 - tq : ℚ) : C7) := by
        rw [Rat.cast_sub, Rat.cast_one]
        linear_combination h'
      exact Rat.cast_injective h''
    have hα : α = δ := by
      have h : (α : ℚ) = (δ : ℚ) := by rw [← haq, ← hdq, hat]
      exact_mod_cast h
    have hβ : β = (m : ℤ) - δ := by
      have h : (β : ℚ) = (m : ℚ) - (δ : ℚ) := by
        rw [← hbq, ← hdq, hbt]
        ring
      exact_mod_cast h
    have e1x : 1 - x = y := by linear_combination -hxy
    rw [e1x, hα, hβ, zpow_sub₀ hy0, zpow_natCast] at E1
    have hyδ0 : y ^ δ ≠ 0 := zpow_ne_zero δ hy0
    have hxyδ : x ^ δ = y ^ δ := cancel_aux (pow_ne_zero m hy0) hyδ0 E1
    have hq : (x / y) ^ δ = 1 := by
      rw [div_zpow, hxyδ, div_self hyδ0]
    rcases pm_one_of_zpow ρ hδ0 hq with h | h
    · have exy : x = y := by
        have h2 := mul_of_div_eq hy0 h
        rwa [one_mul] at h2
      have hx2 : 2 * x = 1 := by linear_combination hxy + exy
      have e : (1 + X)⁻¹ = (2 : K)⁻¹ := by
        have e1 : (1 + X) * (1 - x) = 1 := by linear_combination hXx
        have e2 : (1 + X) = 2 := by
          have e3 : (1 + X) * (1 - x) = 2 * (1 - x) := by linear_combination e1 + hx2
          exact mul_right_cancel₀ h1x e3
        rw [e2]
      have hint := uX1.2.2
      rw [e] at hint
      exact half_not_integral hint
    · have exy : x = -y := by
        have h2 := mul_of_div_eq hy0 h
        rwa [neg_one_mul] at h2
      have h01 : (0 : K) = 1 := by linear_combination hxy - exy
      exact zero_ne_one h01

/-- **The transposed pairs** (Section 24.15: "the third follows by exchange of coordinates").
For the matrix `(t b; b d)` with a pole of `B`, exchanging the two coordinates (`x ↔ y`,
`a ↔ d`, `B ↔ C`) gives the data of `bp_field`; `λⱼ` is unchanged (`lam_swap`). The pair
`z = 0` is the third boundary pair `((1 : 0 : 0), (1 : 0))`. -/
theorem bp_field_swap {z : ℕ} (hz : z = 0 ∨ z = 1) {m : ℕ} {α β δ : ℤ} (hm : m ≠ 0)
    (tq bq dq Bq Cq rq : ℚ) (haq : tq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    (ht0 : tq ≠ 0) (hB0 : Bq ≠ 0) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ α * y ^ β)
    (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hl1 : lam (tq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam (tq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (gX : IsGlobalUnit (x / (1 - x))) (gX1 : IsGlobalUnit (1 + x / (1 - x)))
    (gY : IsGlobalUnit (y / (1 - y))) (gY1 : IsGlobalUnit (1 + y / (1 - y))) (ρ : K →+* ℝ)
    (hchart : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      Chart z (tq : C7) (uB z (Cq : C7) (Bq : C7)) (Bq : C7)⁻¹ (emb σ (y / (1 - y)))
        ((emb σ (y / (1 - y)) * emb σ (x / (1 - x)) - 1) / (tq : C7))
        ((dq : C7) / (tq : C7) - ell z (uB z (Cq : C7) (Bq : C7)) ^ 2)
        (((bq : C7) - 1) / (tq : C7) - ell z (uB z (Cq : C7) (Bq : C7)))
        ((tq : C7) * (Bq : C7)⁻¹ ^ 2 * (rq : C7) -
          (1 / 2 + (tq : C7) * (Bq : C7)⁻¹ ^ 2 / 24))) : False := by
  have hgen' : Algebra.adjoin ℚ {y, x} = ⊤ := by
    rw [Set.pair_comm]
    exact hgen
  refine bp_field hz hm dq bq tq Cq Bq rq hdq hbq haq ht0 hB0 hgen' hy1 hx1 ?_ ?_ ?_ ?_ gY gY1
    gX gX1 ρ hchart
  · rw [mul_comm]
    exact E2
  · rw [mul_comm]
    exact E1
  · rw [lam_swap]
    exact hl1
  · intro j hj
    rw [lam_swap]
    exact hl j hj

end Field

end NahmDR.BP
