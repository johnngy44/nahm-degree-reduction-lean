import NahmDR.BP24Ent

/-!
# The boundary pairs: the entry table, and the theorem without the chart hypothesis

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections
24.15–24.19.

* `chart_pt` (Section 24.16, at a place): for the matrix `(a b; b t)` with `‖t‖ < 1`, a pole of
  `C`, and the first-order coordinates `u`, `εa = a/t − ℓ²`, `εb = (b − 1)/t − ℓ` in the open
  unit disc, a point `(X, Y)` with `X, 1 + X, Y, 1 + Y` units, `λ₁ = r`, `λ₂ = λ₃ = 0` and
  `‖t‖ ≤ ‖D‖` is in the controlled chart: `‖(XY − 1)/t‖ < 1` and `‖tτ²r − (1/2 + tτ²/24)‖ < 1`.
  The rows of the entry table are `ent_unit`, `ent_mid`, `ent_R` (`BP24Ent.lean`).
* `chart_emb`: every embedding of the number field into `ℚ̄₇` is in the controlled chart; the
  hypothesis `‖t‖ ≤ ‖D‖` is the deep row `BPDeep.deep_emb` (degree at most `41`, `7 ∤ m`).
* `bp_closed`: `bp_field` without the chart hypothesis. There is no number field for the
  boundary pairs `z = 0` and `z = −1` (written `z = 1`).
* `bp_closed_swap`: the same for the transposed data; for `z = 0` this is the third boundary
  pair.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.Lemma223
  NahmDR.Thm221

namespace NahmDR.BP

/-! ## The rational conditions -/

/-- A pole: `‖1/C‖ ≤ 1/7` gives `7 ≤ ‖C‖`. -/
theorem seven_le_of_inv {C : C7} (hC0 : C ≠ 0) (h : ‖C⁻¹‖ ≤ 7⁻¹) : 7 ≤ ‖C‖ := by
  have hpos : 0 < ‖C‖ := norm_pos_iff.mpr hC0
  have e : ‖C‖ * ‖C⁻¹‖ = 1 := by rw [← norm_mul, mul_inv_cancel₀ hC0, norm_one]
  have h2 : ‖C‖ * ‖C⁻¹‖ ≤ ‖C‖ * 7⁻¹ := mul_le_mul_of_nonneg_left h hpos.le
  rw [e] at h2
  have h3 : (7 : ℝ) * 1 ≤ 7 * (‖C‖ * 7⁻¹) := mul_le_mul_of_nonneg_left h2 (by norm_num)
  have e2 : (7 : ℝ) * (‖C‖ * 7⁻¹) = ‖C‖ := by ring
  rw [e2, mul_one] at h3
  exact h3

/-- **The direction of a boundary pair**, from the first-order coordinates: `p ≡ z` and
`q ≡ −z`. -/
theorem dir_of {z : ℕ} (hz : z = 0 ∨ z = 1) {p q u : C7} (hu : ‖u‖ < 1)
    (hea : ‖p - ell z u ^ 2‖ < 1) (heb : ‖q - ell z u‖ < 1) :
    ‖p - (z : C7)‖ < 1 ∧ ‖q + (z : C7)‖ < 1 := by
  rcases hz with rfl | rfl
  · rw [ell_zero] at hea heb
    rw [Nat.cast_zero, sub_zero, add_zero]
    refine ⟨?_, ?_⟩
    · have hu2 : ‖u ^ 2‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg u) hu (by norm_num)
      have e : p = (p - u ^ 2) + u ^ 2 := by ring
      rw [e]
      exact FlatExtra.nlt_add hea hu2
    · have e : q = (q - u) + u := by ring
      rw [e]
      exact FlatExtra.nlt_add heb hu
  · rw [ell_one] at hea heb
    rw [Nat.cast_one]
    refine ⟨?_, ?_⟩
    · have i2 : ‖u - 2‖ ≤ 1 := Frob24.le_sub hu.le Cubic22.n2
      have e : p - 1 = (p - (u - 1) ^ 2) + u * (u - 2) := by ring
      rw [e]
      exact FlatExtra.nlt_add hea (lt_of_le_of_lt (Frob24.mul_small le_rfl i2) hu)
    · have e : q + 1 = (q - (u - 1)) + u := by ring
      rw [e]
      exact FlatExtra.nlt_add heb hu

/-- **The shift of a boundary pair**: `τB ≡ −z` for `τ = 1/C`. -/
theorem tauB_of {z : ℕ} (hz : z = 0 ∨ z = 1) {B C : C7} (hu : ‖uB z B C‖ < 1)
    (hτ : ‖C⁻¹‖ < 1) : ‖C⁻¹ * B + (z : C7)‖ < 1 := by
  rcases hz with rfl | rfl
  · rw [uB_zero] at hu
    have e : C⁻¹ * B + ((0 : ℕ) : C7) = (B - 1) * C⁻¹ + C⁻¹ := by
      rw [Nat.cast_zero]
      ring
    rw [e]
    exact FlatExtra.nlt_add hu hτ
  · rw [uB_one] at hu
    have e : C⁻¹ * B + ((1 : ℕ) : C7) = B * C⁻¹ + 1 := by
      rw [Nat.cast_one]
      ring
    rw [e]
    exact hu

/-! ## The entry table at a place -/

set_option maxHeartbeats 1000000 in
/-- **Every place that is not deep enters the controlled chart** (Section 24.16). -/
theorem chart_pt {z : ℕ} (hz : z = 0 ∨ z = 1) {a b t B C r X Y : C7} (ht0 : t ≠ 0)
    (hC0 : C ≠ 0) (ht : ‖t‖ < 1) (hu : ‖uB z B C‖ < 1) (hτ : ‖C⁻¹‖ < 1) (hβ : 7 ≤ ‖C‖)
    (hea : ‖a / t - ell z (uB z B C) ^ 2‖ < 1) (heb : ‖(b - 1) / t - ell z (uB z B C)‖ < 1)
    (qρ : IsRat (C⁻¹ ^ 2 * r)) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1)
    (hY1 : ‖1 + Y‖ = 1) (h1 : lam a b t B C X Y 1 = r) (h2 : lam a b t B C X Y 2 = 0)
    (h3 : lam a b t B C X Y 3 = 0) (hdeep : ‖t‖ ≤ ‖hessDet a b t X Y‖) :
    Chart z t (uB z B C) C⁻¹ X ((X * Y - 1) / t) (a / t - ell z (uB z B C) ^ 2)
      ((b - 1) / t - ell z (uB z B C)) (t * C⁻¹ ^ 2 * r - (1 / 2 + t * C⁻¹ ^ 2 / 24)) := by
  have hC : C⁻¹ * C = 1 := inv_mul_cancel₀ hC0
  obtain ⟨hp, hq⟩ := dir_of hz hu hea heb
  have hB : ‖C⁻¹ * B + (z : C7)‖ < 1 := tauB_of hz hu hτ
  obtain ⟨p, hpd⟩ : ∃ p : C7, p = a / t := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q : C7, q = (b - 1) / t := ⟨_, rfl⟩
  rw [← hpd] at hp
  rw [← hqd] at hq
  have ea : a = t * p := by
    rw [hpd, mul_comm, div_mul_cancel₀ a ht0]
  have eb : b = 1 + t * q := by
    have e : t * q = b - 1 := by
      rw [hqd, mul_comm, div_mul_cancel₀ _ ht0]
    rw [e]
    ring
  have iz : ‖(z : C7)‖ ≤ 1 := TPoint.norm_nat_le_one z
  have ip : ‖p‖ ≤ 1 := Cen22.int_of_cong hp
  have iq : ‖q‖ ≤ 1 := by
    have e : q = (q + (z : C7)) - (z : C7) := by ring
    rw [e]
    exact Frob24.le_sub hq.le iz
  have ia : ‖a‖ < 1 := by
    rw [ea]
    exact lt_of_le_of_lt (Frob24.mul_small le_rfl ip) ht
  have ib : ‖b - 1‖ < 1 := by
    have e : b - 1 = t * q := by
      rw [eb]
      ring
    rw [e]
    exact lt_of_le_of_lt (Frob24.mul_small le_rfl iq) ht
  -- the row `v(D) = 0`
  have hDlt : ‖hessDet a b t X Y‖ < 1 :=
    ent_unit hz ia ib ht hC hβ hB qρ hX hX1 hY hY1 h1 h2 h3
  -- the matrix in the form `(tp, 1 + tq; 1 + tq, t)`
  have h1' : lam (t * p) (1 + t * q) t B C X Y 1 = r := by
    rw [← ea, ← eb]
    exact h1
  have P2 : Psi (t * p) (1 + t * q) t B C X Y 2 = 0 := by
    rw [← ea, ← eb]
    exact Asm22.Psi_zero h2
  have P3 : Psi (t * p) (1 + t * q) t B C X Y 3 = 0 := by
    rw [← ea, ← eb]
    exact Asm22.Psi_zero h3
  have hlow : ‖t‖ ≤ ‖hessDet (t * p) (1 + t * q) t X Y‖ := by
    rw [← ea, ← eb]
    exact hdeep
  have hup : ‖hessDet (t * p) (1 + t * q) t X Y‖ < 1 := by
    rw [← ea, ← eb]
    exact hDlt
  -- the rows `0 < v(D) ≤ k`, and the first equation
  obtain ⟨hDt, hQ⟩ := ent_mid hz ht0 ht hC hτ hX hX1 hY hp hq hB P2 P3 hlow hup
  have hR : ‖t * C⁻¹ ^ 2 * r - 1 / 2‖ < 1 :=
    ent_R hz ht0 ht hC hτ hX hX1 hY hp hq hB h1' hDt hQ
  have h24 : ‖(24 : C7)‖ = 1 := by
    simpa using C7.norm_natCast_eq_one (N := 24) (by decide)
  refine ⟨hX, hX1, ht0, inv_ne_zero hC0, ht, hu, hτ, ?_, hea, heb, ?_⟩
  · rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr ht0)).mpr hQ
  · have e : t * C⁻¹ ^ 2 * r - (1 / 2 + t * C⁻¹ ^ 2 / 24) =
        (t * C⁻¹ ^ 2 * r - 1 / 2) - t * C⁻¹ ^ 2 / 24 := by ring
    rw [e]
    refine Frob24.lt_sub hR ?_
    rw [norm_div, h24, div_one]
    exact lt_of_le_of_lt (Frob24.mul_small le_rfl (Cubic22.i_pow hτ.le 2)) ht

/-! ## The number field -/

section Field

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 1000000 in
/-- **Every place enters the controlled chart** (Section 24.16): the chart hypothesis of
`bp_field`, at every embedding into `ℚ̄₇`. -/
theorem chart_emb {z : ℕ} (hz : z = 0 ∨ z = 1) (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ}
    {α β δ : ℤ} (hm : Nat.Coprime 7 m) (aq bq tq Bq Cq rq : ℚ) (haq : aq * m = α)
    (hbq : bq * m = β) (hdq : tq * m = δ) (ht0 : tq ≠ 0) (hC0 : Cq ≠ 0) {x y : K}
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ α * y ^ β)
    (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hl1 : lam (aq : K) (bq : K) (tq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam (aq : K) (bq : K) (tq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (gX : IsGlobalUnit (x / (1 - x))) (gX1 : IsGlobalUnit (1 + x / (1 - x)))
    (gY : IsGlobalUnit (y / (1 - y))) (gY1 : IsGlobalUnit (1 + y / (1 - y)))
    (ht : ‖(tq : C7)‖ < 1) (hu : ‖uB z (Bq : C7) (Cq : C7)‖ < 1) (hτ : ‖(Cq : C7)⁻¹‖ < 1)
    (hea : ‖(aq : C7) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7)) ^ 2‖ < 1)
    (heb : ‖((bq : C7) - 1) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7))‖ < 1)
    (σ : K →ₐ[ℚ] PadicAlgCl 7) :
    Chart z (tq : C7) (uB z (Bq : C7) (Cq : C7)) (Cq : C7)⁻¹ (emb σ (x / (1 - x)))
      ((emb σ (x / (1 - x)) * emb σ (y / (1 - y)) - 1) / (tq : C7))
      ((aq : C7) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7)) ^ 2)
      (((bq : C7) - 1) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7)))
      ((tq : C7) * (Cq : C7)⁻¹ ^ 2 * (rq : C7) -
        (1 / 2 + (tq : C7) * (Cq : C7)⁻¹ ^ 2 / 24)) := by
  have htC : (tq : C7) ≠ 0 := Rat.cast_ne_zero.mpr ht0
  have hCC : (Cq : C7) ≠ 0 := Rat.cast_ne_zero.mpr hC0
  -- units at the embedding
  have aX : ‖emb σ (x / (1 - x))‖ = 1 := unit_norm_emb gX σ
  have aX1 : ‖1 + emb σ (x / (1 - x))‖ = 1 := by
    have h := unit_norm_emb gX1 σ
    rw [map_add (emb σ), map_one (emb σ)] at h
    exact h
  have aY : ‖emb σ (y / (1 - y))‖ = 1 := unit_norm_emb gY σ
  have aY1 : ‖1 + emb σ (y / (1 - y))‖ = 1 := by
    have h := unit_norm_emb gY1 σ
    rw [map_add (emb σ), map_one (emb σ)] at h
    exact h
  -- the equations at the embedding
  have L : ∀ j : ℕ,
      emb σ (lam (aq : K) (bq : K) (tq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j) =
        lam (aq : C7) (bq : C7) (tq : C7) (Bq : C7) (Cq : C7) (emb σ (x / (1 - x)))
          (emb σ (y / (1 - y))) j := by
    intro j
    rw [map_lam (emb σ)]
    rw [map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ),
      map_ratCast (emb σ)]
  have h1 : lam (aq : C7) (bq : C7) (tq : C7) (Bq : C7) (Cq : C7) (emb σ (x / (1 - x)))
      (emb σ (y / (1 - y))) 1 = (rq : C7) := by
    rw [← L, hl1, map_ratCast (emb σ)]
  have h2 : lam (aq : C7) (bq : C7) (tq : C7) (Bq : C7) (Cq : C7) (emb σ (x / (1 - x)))
      (emb σ (y / (1 - y))) 2 = 0 := by
    rw [← L, hl 2 (by simp), map_zero (emb σ)]
  have h3 : lam (aq : C7) (bq : C7) (tq : C7) (Bq : C7) (Cq : C7) (emb σ (x / (1 - x)))
      (emb σ (y / (1 - y))) 3 = 0 := by
    rw [← L, hl 3 (by simp), map_zero (emb σ)]
  -- the pole
  have h7 : ‖(Cq : C7)⁻¹‖ ≤ 7⁻¹ := by
    have e : (Cq : C7)⁻¹ = ((Cq⁻¹ : ℚ) : C7) := (Rat.cast_inv Cq).symm
    have hτ' : ‖((Cq⁻¹ : ℚ) : C7)‖ < 1 := by
      rw [← e]
      exact hτ
    rw [e]
    exact Val7.rat_small hτ'
  have hβ : 7 ≤ ‖(Cq : C7)‖ := seven_le_of_inv hCC h7
  have qρ : IsRat ((Cq : C7)⁻¹ ^ 2 * (rq : C7)) :=
    (((isRat_rat Cq).inv).pow 2).mul (isRat_rat rq)
  -- no deep place
  obtain ⟨hp, hq⟩ := dir_of hz hu hea heb
  have hdir : (‖(aq : C7) / (tq : C7)‖ < 1 ∧ ‖((bq : C7) - 1) / (tq : C7)‖ < 1) ∨
      (‖(aq : C7) / (tq : C7) - 1‖ < 1 ∧ ‖((bq : C7) - 1) / (tq : C7) + 1‖ < 1) := by
    rcases hz with rfl | rfl
    · left
      rw [Nat.cast_zero, sub_zero] at hp
      rw [Nat.cast_zero, add_zero] at hq
      exact ⟨hp, hq⟩
    · right
      rw [Nat.cast_one] at hp hq
      exact ⟨hp, hq⟩
  have hdeep : ‖(tq : C7)‖ ≤ ‖hessDet (aq : C7) (bq : C7) (tq : C7) (emb σ (x / (1 - x)))
      (emb σ (y / (1 - y)))‖ :=
    BPDeep.deep_emb hdeg hm aq bq tq haq hbq hdq ht0 hx1 hy1 E1 E2 gX gX1 gY gY1 σ ht hdir
  exact chart_pt hz htC hCC ht hu hτ hβ hea heb qρ aX aX1 aY aY1 h1 h2 h3 hdeep

/-- **No number field for a boundary pair** (Sections 24.15–24.19, the pairs `z = 0` and
`z = −1`, written `z = 1`): `bp_field` without the chart hypothesis. `K = ℚ(x, y)` has degree
at most `41`, the matrix is `(a b; b t) = (α/m, β/m; β/m, δ/m)` with `7 ∤ m`; `‖t‖ < 1`, `C`
has a pole, and `u`, `εa = a/t − ℓ²`, `εb = (b − 1)/t − ℓ` are in the open unit disc of `ℚ₇`;
the Nahm equations, the four global units, `λ₁ = r ∈ ℚ`, `λ₂ = λ₃ = λ₄ = 0`, and a real
embedding. -/
theorem bp_closed {z : ℕ} (hz : z = 0 ∨ z = 1) (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ}
    {α β δ : ℤ} (hm : Nat.Coprime 7 m) (aq bq tq Bq Cq rq : ℚ) (haq : aq * m = α)
    (hbq : bq * m = β) (hdq : tq * m = δ) (ht0 : tq ≠ 0) (hC0 : Cq ≠ 0) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hl1 : lam (aq : K) (bq : K) (tq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam (aq : K) (bq : K) (tq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (gX : IsGlobalUnit (x / (1 - x))) (gX1 : IsGlobalUnit (1 + x / (1 - x)))
    (gY : IsGlobalUnit (y / (1 - y))) (gY1 : IsGlobalUnit (1 + y / (1 - y))) (ρ : K →+* ℝ)
    (ht : ‖(tq : C7)‖ < 1) (hu : ‖uB z (Bq : C7) (Cq : C7)‖ < 1) (hτ : ‖(Cq : C7)⁻¹‖ < 1)
    (hea : ‖(aq : C7) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7)) ^ 2‖ < 1)
    (heb : ‖((bq : C7) - 1) / (tq : C7) - ell z (uB z (Bq : C7) (Cq : C7))‖ < 1) : False := by
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    exact absurd hm (by decide)
  exact bp_field hz hm0 aq bq tq Bq Cq rq haq hbq hdq ht0 hC0 hgen hx1 hy1 E1 E2 hl1 hl gX gX1
    gY gY1 ρ fun σ => chart_emb hz hdeg hm aq bq tq Bq Cq rq haq hbq hdq ht0 hC0 hx1 hy1 E1 E2
      hl1 hl gX gX1 gY gY1 ht hu hτ hea heb σ

/-- **The transposed pairs**, without the chart hypothesis (Section 24.15: "the third follows
by exchange of coordinates"). For `z = 0` this is the third boundary pair
`((1 : 0 : 0), (1 : 0))`. -/
theorem bp_closed_swap {z : ℕ} (hz : z = 0 ∨ z = 1) (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ}
    {α β δ : ℤ} (hm : Nat.Coprime 7 m) (tq bq dq Bq Cq rq : ℚ) (haq : tq * m = α)
    (hbq : bq * m = β) (hdq : dq * m = δ) (ht0 : tq ≠ 0) (hB0 : Bq ≠ 0) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hl1 : lam (tq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam (tq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (gX : IsGlobalUnit (x / (1 - x))) (gX1 : IsGlobalUnit (1 + x / (1 - x)))
    (gY : IsGlobalUnit (y / (1 - y))) (gY1 : IsGlobalUnit (1 + y / (1 - y))) (ρ : K →+* ℝ)
    (ht : ‖(tq : C7)‖ < 1) (hu : ‖uB z (Cq : C7) (Bq : C7)‖ < 1) (hτ : ‖(Bq : C7)⁻¹‖ < 1)
    (hea : ‖(dq : C7) / (tq : C7) - ell z (uB z (Cq : C7) (Bq : C7)) ^ 2‖ < 1)
    (heb : ‖((bq : C7) - 1) / (tq : C7) - ell z (uB z (Cq : C7) (Bq : C7))‖ < 1) : False := by
  have hgen' : Algebra.adjoin ℚ {y, x} = ⊤ := by
    rw [Set.pair_comm]
    exact hgen
  refine bp_closed hz hdeg hm dq bq tq Cq Bq rq hdq hbq haq ht0 hB0 hgen' hy1 hx1 ?_ ?_ ?_ ?_
    gY gY1 gX gX1 ρ ht hu hτ hea heb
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
