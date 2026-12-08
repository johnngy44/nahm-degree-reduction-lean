import NahmDR.EntryGen
import NahmDR.EntryExc

/-!
# Entry (Section 19.3): uniform normalization

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 19.3. A
positive definite matrix with four global units is made `7`-integral in one step:

* if `a, b, d` are `7`-integral, nothing is done;
* if `|Δ| ≥ |a|, |b|, |d|` at `7`, the inverse matrix `(d, -b; -b, a)/Δ` is `7`-integral (`I`);
* otherwise a diagonal entry has the largest norm, which is `> 1` and `> |Δ|`: if `b` alone had
  the largest norm, then `|Δ| = |b|²` would exceed it. After an exchange this entry is `a`, and
  `T₁` gives the `7`-integral entries `1 - 1/a`, `-b/a`, `Δ/a`.

`norm_case` is this case distinction; `gen_I`, `gen_T` are the two moves, followed by the finite
residue graph (`gen_route`); `gen_all` combines the cases. The hypotheses of row `R2` on the
point hold in each case: after `id` and `I` the matrix is positive definite and the point is in
`(0, 1)²`; after `T₁` the first coordinate is `1/(1 - x) > 1`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NahmDR.Entry

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap

/-- **The normalization cases** for a rational symmetric matrix at `7`. -/
theorem norm_case (a b d : ℚ) :
    (‖(a : C7)‖ ≤ 1 ∧ ‖(b : C7)‖ ≤ 1 ∧ ‖(d : C7)‖ ≤ 1) ∨
      (‖(a : C7)‖ ≤ ‖((a * d - b ^ 2 : ℚ) : C7)‖ ∧ ‖(b : C7)‖ ≤ ‖((a * d - b ^ 2 : ℚ) : C7)‖ ∧
        ‖(d : C7)‖ ≤ ‖((a * d - b ^ 2 : ℚ) : C7)‖) ∨
      (1 < ‖(a : C7)‖ ∧ ‖(b : C7)‖ ≤ ‖(a : C7)‖ ∧
        ‖((a * d - b ^ 2 : ℚ) : C7)‖ < ‖(a : C7)‖) ∨
      (1 < ‖(d : C7)‖ ∧ ‖(b : C7)‖ ≤ ‖(d : C7)‖ ∧
        ‖((a * d - b ^ 2 : ℚ) : C7)‖ < ‖(d : C7)‖) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ‖(a : C7)‖ := ⟨_, rfl⟩
  obtain ⟨Bn, hB⟩ : ∃ Bn : ℝ, Bn = ‖(b : C7)‖ := ⟨_, rfl⟩
  obtain ⟨Dn, hD⟩ : ∃ Dn : ℝ, Dn = ‖(d : C7)‖ := ⟨_, rfl⟩
  obtain ⟨Δn, hΔn⟩ : ∃ Δn : ℝ, Δn = ‖((a * d - b ^ 2 : ℚ) : C7)‖ := ⟨_, rfl⟩
  rw [← hA, ← hB, ← hD, ← hΔn]
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact norm_nonneg _
  have hD0 : 0 ≤ Dn := by
    rw [hD]
    exact norm_nonneg _
  -- `b` cannot be strictly the largest of `a, b, d, Δ` with a pole
  have key : A < Bn → Dn < Bn → Δn < Bn → 1 < Bn → False := by
    intro h1 h2 h3 h4
    have hBpos : 0 < Bn := lt_trans zero_lt_one h4
    have e : ((b : C7)) ^ 2 = (a : C7) * (d : C7) + -(((a * d - b ^ 2 : ℚ)) : C7) := by
      push_cast
      ring
    have n1 : ‖(a : C7) * (d : C7)‖ < Bn ^ 2 := by
      rw [norm_mul, ← hA, ← hD]
      calc A * Dn ≤ Bn * Dn := mul_le_mul_of_nonneg_right h1.le hD0
        _ < Bn * Bn := mul_lt_mul_of_pos_left h2 hBpos
        _ = Bn ^ 2 := (sq Bn).symm
    have n2 : ‖-(((a * d - b ^ 2 : ℚ)) : C7)‖ < Bn ^ 2 := by
      rw [norm_neg, ← hΔn]
      calc Δn < Bn := h3
        _ = Bn * 1 := (mul_one Bn).symm
        _ < Bn * Bn := mul_lt_mul_of_pos_left h4 hBpos
        _ = Bn ^ 2 := (sq Bn).symm
    have n3 := FlatExtra.nlt_add n1 n2
    rw [← e, norm_pow, ← hB] at n3
    exact lt_irrefl _ n3
  by_cases h0 : A ≤ 1 ∧ Bn ≤ 1 ∧ Dn ≤ 1
  · exact Or.inl h0
  by_cases hI : A ≤ Δn ∧ Bn ≤ Δn ∧ Dn ≤ Δn
  · exact Or.inr (Or.inl hI)
  by_cases hAm : Bn ≤ A ∧ Dn ≤ A
  · refine Or.inr (Or.inr (Or.inl ⟨?_, hAm.1, ?_⟩))
    · by_contra hn
      have hA1 : A ≤ 1 := not_lt.mp hn
      exact h0 ⟨hA1, le_trans hAm.1 hA1, le_trans hAm.2 hA1⟩
    · by_contra hn
      have hAΔ : A ≤ Δn := not_lt.mp hn
      exact hI ⟨hAΔ, le_trans hAm.1 hAΔ, le_trans hAm.2 hAΔ⟩
  by_cases hDm : Bn ≤ Dn ∧ A ≤ Dn
  · refine Or.inr (Or.inr (Or.inr ⟨?_, hDm.1, ?_⟩))
    · by_contra hn
      have hD1 : Dn ≤ 1 := not_lt.mp hn
      exact h0 ⟨le_trans hDm.2 hD1, le_trans hDm.1 hD1, hD1⟩
    · by_contra hn
      have hDΔ : Dn ≤ Δn := not_lt.mp hn
      exact hI ⟨le_trans hDm.2 hDΔ, le_trans hDm.1 hDΔ, hDΔ⟩
  -- now `b` is strictly the largest of `a, b, d`
  exfalso
  have hAB : A < Bn := by
    by_contra hn
    have h1 : Bn ≤ A := not_lt.mp hn
    have h2 : A < Dn := by
      by_contra hn2
      exact hAm ⟨h1, not_lt.mp hn2⟩
    exact hDm ⟨le_trans h1 h2.le, h2.le⟩
  have hDB : Dn < Bn := by
    by_contra hn
    have h1 : Bn ≤ Dn := not_lt.mp hn
    have h2 : Dn < A := by
      by_contra hn2
      exact hDm ⟨h1, not_lt.mp hn2⟩
    exact hAm ⟨le_trans h1 h2.le, h2.le⟩
  have hB1 : 1 < Bn := by
    by_contra hn
    have h1 : Bn ≤ 1 := not_lt.mp hn
    exact h0 ⟨le_trans hAB.le h1, h1, le_trans hDB.le h1⟩
  have hΔB : Δn < Bn := by
    by_contra hn
    have h1 : Bn ≤ Δn := not_lt.mp hn
    exact hI ⟨le_trans hAB.le h1, h1, le_trans hDB.le h1⟩
  exact key hAB hDB hΔB hB1

section Routes

variable {K : Type*} [Field K] [NumberField K]

/-- **Normalization by `T₁`**: `a` has a pole at `7` and the largest norm among `a, b, Δ`. -/
theorem gen_T (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K} (E : EData ρ a b d B C r x y)
    (U : U4 x y) (ha0 : a ≠ 0) (hx : 0 < ρ x ∧ ρ x < 1) (hy : 0 < ρ y ∧ ρ y < 1)
    (h1 : 1 < ‖(a : C7)‖) (h2 : ‖(b : C7)‖ ≤ ‖(a : C7)‖)
    (h3 : ‖((a * d - b ^ 2 : ℚ) : C7)‖ < ‖(a : C7)‖) (hdeg : Module.finrank ℚ K ≤ 24) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨B', C', r', E1⟩ := E.t1' ha0
  have hapos : 0 < ‖(a : C7)‖ := lt_trans zero_lt_one h1
  have e : (a - 1) / a = 1 - a⁻¹ := by
    rw [sub_div, div_self ha0, one_div]
  have ia : ‖(((a - 1) / a : ℚ) : C7)‖ ≤ 1 := by
    rw [e, Rat.cast_sub, Rat.cast_one, Rat.cast_inv, sub_eq_add_neg]
    refine FlatExtra.nle_add (le_of_eq norm_one) ?_
    rw [norm_neg, norm_inv]
    exact (inv_lt_one_of_one_lt₀ h1).le
  have ib : ‖((-b / a : ℚ) : C7)‖ ≤ 1 := by
    rw [Rat.cast_div, Rat.cast_neg, norm_div, norm_neg]
    exact (div_le_one hapos).mpr h2
  have id : ‖(((a * d - b ^ 2) / a : ℚ) : C7)‖ ≤ 1 := by
    rw [Rat.cast_div, norm_div]
    exact (div_le_one hapos).mpr h3.le
  have hW1 : 1 < ρ ((1 - x)⁻¹) := inv_one_sub_gt hx
  refine gen_route ρ E1 (U.t1 E.hx0 E.hx1) ia ib id ?_ ?_ hdeg
  · intro e2
    have h := congrArg ρ e2
    rw [map_mul ρ, map_sub ρ, map_sub ρ, map_one ρ] at h
    nlinarith [mul_pos (sub_pos.mpr hW1) (sub_pos.mpr hy.2)]
  · intro e2
    exfalso
    have h := congrArg ρ e2
    rw [map_add ρ, map_one ρ] at h
    linarith [hy.1]

/-- **Normalization by `I`**: `Δ` has the largest norm among `a, b, d, Δ`. -/
theorem gen_I (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K} (E : EData ρ a b d B C r x y)
    (U : U4 x y) (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) (hx : 0 < ρ x ∧ ρ x < 1)
    (hy : 0 < ρ y ∧ ρ y < 1) (h1 : ‖(a : C7)‖ ≤ ‖((a * d - b ^ 2 : ℚ) : C7)‖)
    (h2 : ‖(b : C7)‖ ≤ ‖((a * d - b ^ 2 : ℚ) : C7)‖)
    (h3 : ‖(d : C7)‖ ≤ ‖((a * d - b ^ 2 : ℚ) : C7)‖) (hdeg : Module.finrank ℚ K ≤ 24) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨B', C', r', E1⟩ := E.inv' ha.ne' rfl hΔ.ne'
  have hΔ0 : ((a * d - b ^ 2 : ℚ) : C7) ≠ 0 := Rat.cast_ne_zero.mpr hΔ.ne'
  have hΔpos : 0 < ‖((a * d - b ^ 2 : ℚ) : C7)‖ := norm_pos_iff.mpr hΔ0
  have ia : ‖((d / (a * d - b ^ 2) : ℚ) : C7)‖ ≤ 1 := by
    rw [Rat.cast_div, norm_div]
    exact (div_le_one hΔpos).mpr h3
  have ib : ‖((-b / (a * d - b ^ 2) : ℚ) : C7)‖ ≤ 1 := by
    rw [Rat.cast_div, Rat.cast_neg, norm_div, norm_neg]
    exact (div_le_one hΔpos).mpr h2
  have id : ‖((a / (a * d - b ^ 2) : ℚ) : C7)‖ ≤ 1 := by
    rw [Rat.cast_div, norm_div]
    exact (div_le_one hΔpos).mpr h1
  have hDi : (a * d - b ^ 2) * (a * d - b ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hΔ.ne'
  have edet : d / (a * d - b ^ 2) * (a / (a * d - b ^ 2)) - (-b / (a * d - b ^ 2)) ^ 2 =
      (a * d - b ^ 2)⁻¹ := by
    linear_combination ((a * d - b ^ 2)⁻¹) * hDi
  have hinv : 0 < (a * d - b ^ 2)⁻¹ := inv_pos.mpr hΔ
  refine gen_route ρ E1 U.inv ia ib id ?_ ?_ hdeg
  · intro e2
    have e3 : x * y = 1 := by linear_combination e2
    have h := congrArg ρ e3
    rw [map_mul ρ, map_one ρ] at h
    nlinarith [mul_pos hx.1 (sub_pos.mpr hy.2), hx.2]
  · intro _ e2
    have h6 : (a * d - b ^ 2)⁻¹ = -1 := edet.symm.trans e2
    linarith

/-- **Outside the five loci** (Section 19.3): a datum with a positive definite matrix, a
positive point and four global units, of degree at most `24`, has degree at most `4`. -/
theorem gen_all (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K} (E : EData ρ a b d B C r x y)
    (U : U4 x y) (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) (hx : 0 < ρ x ∧ ρ x < 1)
    (hy : 0 < ρ y ∧ ρ y < 1) (hdeg : Module.finrank ℚ K ≤ 24) : Module.finrank ℚ K ≤ 4 := by
  have hd0 : 0 < d := pd_d_pos ha hΔ
  rcases norm_case a b d with ⟨ia, ib, id⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · -- the matrix is integral
    refine gen_route ρ E U ia ib id ?_ ?_ hdeg
    · intro e
      have h := congrArg ρ e
      rw [map_mul ρ, map_sub ρ, map_sub ρ, map_one ρ] at h
      nlinarith [mul_pos hx.1 (sub_pos.mpr hy.2), hy.1]
    · intro _ e
      linarith
  · -- inversion
    exact gen_I ρ E U ha hΔ hx hy h1 h2 h3 hdeg
  · -- `T₁`
    exact gen_T ρ E U ha.ne' hx hy h1 h2 h3 hdeg
  · -- `S`, then `T₁`
    have h3' : ‖((d * a - b ^ 2 : ℚ) : C7)‖ < ‖(d : C7)‖ := by
      rw [mul_comm d a]
      exact h3
    exact gen_T ρ E.swap U.swap hd0.ne' hy hx h1 h2 h3' hdeg

end Routes

end NahmDR.Entry
