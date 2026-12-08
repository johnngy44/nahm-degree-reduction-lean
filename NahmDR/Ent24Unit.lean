import NahmDR.BP24Ent

/-!
# The entry table for a shift pole at the central matrix: the row `v(D) = 0`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.3,
step 3. At the matrix residue `A₀ = (0 1; 1 0)` (`‖a‖, ‖b − 1‖, ‖d‖ < 1`) with a pole of the
rational shift `(B, C)`, a point with `X`, `1 + X`, `Y`, `1 + Y` units, `λ₁ = r ∈ ℚ` and
`λ₂ = λ₃ = 0` has `‖D‖ < 1` (`unit_row`). There is no hypothesis on the direction of the matrix
or of the shift.

Otherwise the leading forms of Section 22.4 are small at `(X, Y)` (`Cen22.chart_small`), and
none of the 56 fibres of the central matrix (the eight shift directions `(1 : v)`, `(0 : 1)`,
seven residues `ρ` of `θ²r`) has a determinant-unit point (`a0Chk8_ok`, with the fibre builder
of `Cen22Defs.lean`). For the two boundary directions this is `BP.ent_unit`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.Lemma223

namespace NahmDR.Ent24

/-- The 56 fibres of the central matrix: directions `(0 : 1)` and `(1 : v)`, `v < 7`, and
seven residues `ρ`. -/
def a0Chk8 : Bool :=
  (List.range 7).all fun (r : ℕ) =>
    BP.a0One 0 1 r && (List.range 7).all fun (v : ℕ) => BP.a0One 1 v r

theorem a0Chk8_ok : a0Chk8 = true := by native_decide

theorem one_of {u0 v0 r0 : ℕ} (huv : (u0 = 0 ∧ v0 = 1) ∨ (u0 = 1 ∧ v0 < 7)) (hr0 : r0 < 7) :
    BP.a0One u0 v0 r0 = true := by
  have h0 : a0Chk8 = true := a0Chk8_ok
  unfold a0Chk8 at h0
  have hc : (BP.a0One 0 1 r0 && (List.range 7).all fun (v : ℕ) => BP.a0One 1 v r0) = true :=
    List.all_eq_true.mp h0 r0 (List.mem_range.mpr hr0)
  rw [Bool.and_eq_true] at hc
  rcases huv with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
    exact hc.1
  · rw [e1]
    exact List.all_eq_true.mp hc.2 v0 (List.mem_range.mpr e2)

/-- **A fibre of the central matrix without a determinant-unit point** has no place. -/
theorem fibre_empty {a b d B C X Y θ r : C7} {β : ℝ} {u0 v0 r0 : ℕ}
    (hone : BP.a0One u0 v0 r0 = true) (ha : ‖a‖ < 1) (hb : ‖b - 1‖ < 1) (hd : ‖d‖ < 1)
    (hu : ‖θ * B - (u0 : C7)‖ < 1) (hv : ‖θ * C - (v0 : C7)‖ < 1)
    (hρ : ‖θ ^ 2 * r - (r0 : C7)‖ < 1)
    (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1) (hY1 : ‖1 + Y‖ = 1)
    (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β)
    (hC : ‖C‖ ≤ β) (h1 : lam a b d B C X Y 1 = r) (h2 : lam a b d B C X Y 2 = 0)
    (h3 : lam a b d B C X Y 3 = 0) : False := by
  unfold BP.a0One at hone
  rw [Bool.and_eq_true] at hone
  obtain ⟨hchk, hnone⟩ := hone
  have ha' : ‖a - ((0 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_zero, sub_zero]
    exact ha
  have hb' : ‖b - ((1 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_one]
    exact hb
  have hd' : ‖d - ((0 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_zero, sub_zero]
    exact hd
  obtain ⟨-, -, -, hiE, hi2, hi3, hiD, -⟩ := Cen22.chart_facts
  have ia := Cen22.int_of_cong ha'
  have ib := Cen22.int_of_cong hb'
  have idd := Cen22.int_of_cong hd'
  have iu := Cen22.int_of_cong hu
  have iv := Cen22.int_of_cong hv
  have iρ := Cen22.int_of_cong hρ
  obtain ⟨sE, sF2, sF3⟩ := Cen22.chart_small ia ib idd hX hY hD hβ hθ hB hC h1 h2 h3
  obtain ⟨W, hW⟩ : ∃ W : ℕ → C7, W = Cen22.wC a b d (θ * B) (θ * C) (θ ^ 2 * r) X Y :=
    ⟨_, rfl⟩
  obtain ⟨W0, hW0⟩ : ∃ W0 : ℕ → C7, W0 = Cen22.wC ((0 : ℕ) : C7) ((1 : ℕ) : C7)
      ((0 : ℕ) : C7) (u0 : C7) (v0 : C7) (r0 : C7) X Y := ⟨_, rfl⟩
  have uD : ‖eval W Cen22.Dch‖ = 1 := by rw [hW, Cen22.eval_Dch, hD]
  rw [← hW] at sE sF2 sF3
  have hWi : ∀ i, ‖W i‖ ≤ 1 := by
    rw [hW]
    exact Cen22.wC_le ia ib idd iu iv iρ hX.le hY.le
  have hW0i : ∀ i, ‖W0 i‖ ≤ 1 := by
    rw [hW0]
    exact Cen22.wC_le (TPoint.norm_nat_le_one 0) (TPoint.norm_nat_le_one 1)
      (TPoint.norm_nat_le_one 0) (TPoint.norm_nat_le_one u0) (TPoint.norm_nat_le_one v0)
      (TPoint.norm_nat_le_one r0) hX.le hY.le
  have hWd : ∀ i, ‖W i - W0 i‖ < 1 := by
    rw [hW0, hW]
    exact Cen22.wC_sub_lt ha' hb' hd' hu hv hρ
  have cong : ∀ p : QPoly, intOK p = true → ‖eval W p - eval W0 p‖ < 1 :=
    fun p hp => UCensus.norm_eval_sub_lt hWi hW0i hWd p hp
  have tE : ‖eval W0 Cen22.cE0‖ < 1 := small_of_sub sE (cong Cen22.cE0 hiE)
  have t2 : ‖eval W0 Cen22.cF2‖ < 1 := small_of_sub sF2 (cong Cen22.cF2 hi2)
  have t3 : ‖eval W0 Cen22.cF3‖ < 1 := small_of_sub sF3 (cong Cen22.cF3 hi3)
  have tD : ‖eval W0 Cen22.Dch‖ = 1 := by
    have h := cong Cen22.Dch hiD
    rw [norm_sub_rev] at h
    exact Cen22.unit_of_cong uD h
  rw [hW0] at tE t2 t3 tD
  obtain ⟨xy, hpt, -, -⟩ := Cen22.fibre_point (f := ⟨0, 1, 0, u0, v0, r0⟩) hchk hX hX1 hY hY1
    tE t2 t3 tD
  rw [hpt] at hnone
  simp at hnone

set_option maxHeartbeats 1000000 in
/-- **The row `v(D) = 0` of the entry table, for every shift pole**: at the central matrix
residue the determinant is not a unit. -/
theorem unit_row {a b d B C X Y r : C7} (ha : ‖a‖ < 1) (hb : ‖b - 1‖ < 1) (hd : ‖d‖ < 1)
    (qB : IsRat B) (qC : IsRat C) (qr : IsRat r) (hpole : 7 ≤ max ‖B‖ ‖C‖) (hX : ‖X‖ = 1)
    (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1) (hY1 : ‖1 + Y‖ = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0) :
    ‖hessDet a b d X Y‖ < 1 := by
  have ia : ‖a‖ ≤ 1 := ha.le
  have ib : ‖b‖ ≤ 1 := by
    have e : b = (b - 1) + 1 := by ring
    rw [e]
    exact FlatExtra.nle_add hb.le (le_of_eq norm_one)
  have idd : ‖d‖ ≤ 1 := hd.le
  have iD : ‖hessDet a b d X Y‖ ≤ 1 := by
    unfold hessDet
    exact Frob24.le_sub (Cubic22.i_mul (Cubic22.i_add ia hX.le) (Cubic22.i_add idd hY.le))
      (Cubic22.i_pow ib 2)
  by_contra hcon
  have hD : ‖hessDet a b d X Y‖ = 1 := le_antisymm iD (not_lt.mp hcon)
  by_cases hBC : ‖C‖ ≤ ‖B‖
  · -- `θ = 1/B`, direction `(1 : v)`
    have hβ : 7 ≤ ‖B‖ := by
      rw [max_eq_left hBC] at hpole
      exact hpole
    have hBpos : 0 < ‖B‖ := lt_of_lt_of_le (by norm_num) hβ
    have hB0 : B ≠ 0 := norm_pos_iff.mp hBpos
    obtain ⟨θ, hθd⟩ : ∃ θ : C7, θ = B⁻¹ := ⟨_, rfl⟩
    have hθB : θ * B = 1 := by
      rw [hθd]
      exact inv_mul_cancel₀ hB0
    have hθ : ‖θ‖ * ‖B‖ = 1 := by rw [← norm_mul, hθB, norm_one]
    have qθ : IsRat θ := by
      rw [hθd]
      exact qB.inv
    have iu : ‖θ * B‖ ≤ 1 := by
      rw [hθB]
      exact le_of_eq norm_one
    have iv : ‖θ * C‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hBC (norm_nonneg θ)).trans hθ.le
    obtain ⟨v0, hv0, cv⟩ := res_rat (qθ.mul qC) iv
    have hu : ‖θ * B - ((1 : ℕ) : C7)‖ < 1 := by
      rw [hθB, Nat.cast_one, sub_self, norm_zero]
      exact zero_lt_one
    have iρ : ‖θ ^ 2 * r‖ ≤ 1 := rho_int ia ib idd hX hY hD hβ hθ le_rfl hBC iu iv h1
    obtain ⟨r0, hr0, cr⟩ := res_rat ((qθ.pow 2).mul qr) iρ
    exact fibre_empty (one_of (Or.inr ⟨rfl, hv0⟩) hr0) ha hb hd hu cv cr hX hX1 hY hY1 hD hβ hθ
      le_rfl hBC h1 h2 h3
  · -- `θ = 1/C`, direction `(0 : 1)`
    have hlt : ‖B‖ < ‖C‖ := not_le.mp hBC
    have hβ : 7 ≤ ‖C‖ := by
      rw [max_eq_right hlt.le] at hpole
      exact hpole
    have hCpos : 0 < ‖C‖ := lt_of_lt_of_le (by norm_num) hβ
    have hC0 : C ≠ 0 := norm_pos_iff.mp hCpos
    obtain ⟨θ, hθd⟩ : ∃ θ : C7, θ = C⁻¹ := ⟨_, rfl⟩
    have hθC : θ * C = 1 := by
      rw [hθd]
      exact inv_mul_cancel₀ hC0
    have hθ : ‖θ‖ * ‖C‖ = 1 := by rw [← norm_mul, hθC, norm_one]
    have hθpos : 0 < ‖θ‖ := norm_pos_iff.mpr (left_ne_zero_of_mul_eq_one hθC)
    have qθ : IsRat θ := by
      rw [hθd]
      exact qC.inv
    have su : ‖θ * B‖ < 1 := by
      rw [norm_mul]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt hθpos) hθ.le
    have hu : ‖θ * B - ((0 : ℕ) : C7)‖ < 1 := by
      rw [Nat.cast_zero, sub_zero]
      exact su
    have cv : ‖θ * C - ((1 : ℕ) : C7)‖ < 1 := by
      rw [hθC, Nat.cast_one, sub_self, norm_zero]
      exact zero_lt_one
    have iv : ‖θ * C‖ ≤ 1 := by
      rw [hθC]
      exact le_of_eq norm_one
    have iρ : ‖θ ^ 2 * r‖ ≤ 1 := rho_int ia ib idd hX hY hD hβ hθ hlt.le le_rfl su.le iv h1
    obtain ⟨r0, hr0, cr⟩ := res_rat ((qθ.pow 2).mul qr) iρ
    exact fibre_empty (one_of (Or.inl ⟨rfl, rfl⟩) hr0) ha hb hd hu cv cr hX hX1 hY hY1 hD hβ hθ
      hlt.le le_rfl h1 h2 h3

end NahmDR.Ent24
