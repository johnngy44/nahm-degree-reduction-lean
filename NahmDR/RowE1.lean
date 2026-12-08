import NahmDR.NahmPoint

/-!
# Row E1a.E1 of Table 6: row sums one

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, version of
8 November 2026), Section 19.2 (p. 114) and Table 6 (cap 1, no use of the degree-24 bound).

On the E1 route with canonical `h = 1` the original matrix has `d = a`, `b = 1 - a`, so both row
sums are one. Then `(1/2, 1/2)` solves the Nahm equations, since `(1/2)^(a+b) = 1/2`, and by
uniqueness (`nahm_point_unique`) it is the distinguished point. So `K = ℚ` and `[K : ℚ] = 1`.

The statement assumes only the two row sums, not `d = a`; neither the coefficients `λⱼ` nor the
degree-24 bound are used.
-/

noncomputable section

namespace NahmDR

/-- **Row E1a.E1.** If both row sums of `A` are one, the distinguished point is `(1/2, 1/2)` and
`[K : ℚ] ≤ 1`. -/
theorem row_E1a_E1 (a b d : ℚ) (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2)
    (hrow₁ : a + b = 1) (hrow₂ : b + d = 1)
    (x y : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hN₁ : 1 - x = x ^ (a : ℝ) * y ^ (b : ℝ)) (hN₂ : 1 - y = x ^ (b : ℝ) * y ^ (d : ℝ)) :
    Module.finrank ℚ (jointField x y) ≤ 1 := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hΔR : (0 : ℝ) < (a : ℝ) * d - (b : ℝ) ^ 2 := by exact_mod_cast hΔ
  have hab : (a : ℝ) + b = 1 := by exact_mod_cast hrow₁
  have hbd : (b : ℝ) + d = 1 := by exact_mod_cast hrow₂
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have e₁ : 1 - (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (a : ℝ) * (1 / 2 : ℝ) ^ (b : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), hab, Real.rpow_one]
    norm_num
  have e₂ : 1 - (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (b : ℝ) * (1 / 2 : ℝ) ^ (d : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), hbd, Real.rpow_one]
    norm_num
  obtain ⟨hx2, hy2⟩ := nahm_point_unique haR hΔR hx hy hhalf hhalf hN₁ hN₂ e₁ e₂
  have h12 : (1 / 2 : ℝ) = algebraMap ℚ ℝ (1 / 2) := by simp
  have hbot : jointField x y = ⊥ := by
    apply le_antisymm ?_ bot_le
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz
    · rw [hz, hx2, h12]
      exact IntermediateField.algebraMap_mem _ _
    · rw [hz, hy2, h12]
      exact IntermediateField.algebraMap_mem _ _
  have h1 : Module.finrank ℚ (jointField x y) = 1 := IntermediateField.finrank_eq_one_iff.mpr hbot
  omega

end NahmDR
