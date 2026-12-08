import NahmDR.D24Count
import NahmDR.StatementDefs

/-!
# The degree of `ℚ(x, y)` from two coprime curves through the Nahm point

If `F, G ∈ ℚ[X, Y]` are nonzero, have no common factor of positive degree, and both vanish at
`(X₀, Y₀) = (x/(1 - x), y/(1 - y))`, then `K = ℚ(x, y)` is finite over `ℚ`, of degree at most
`deg_X F · deg_Y G + deg_Y F · deg_X G` (`jointField_finrank_le`).

Evaluation at `(X₀, Y₀)` vanishes on the ideal `(F, G)`, so it factors through
`ℚ[X, Y] ⧸ (F, G)`, whose dimension is bounded in `D24Count.lean`. The images of `X` and `Y` in this
finite-dimensional algebra are integral over `ℚ`, hence so are `X₀` and `Y₀`; then
`ℚ(X₀, Y₀) = ℚ[X₀, Y₀]`, which is the image of the quotient. Finally `ℚ(x, y) = ℚ(X₀, Y₀)`.
This is how the paper's count of conjugates (Corollary 4.25) enters the Lean proof.
-/

noncomputable section

namespace NahmDR.D24

open MvPolynomial

/-- `ℚ(x, y) = ℚ(X₀, Y₀)` for `X₀ = x/(1 - x)`, `Y₀ = y/(1 - y)`. -/
theorem jointField_eq_adjoin_XY {x y : ℝ} (hx1 : 1 - x ≠ 0) (hy1 : 1 - y ≠ 0) :
    jointField x y = IntermediateField.adjoin ℚ ({x / (1 - x), y / (1 - y)} : Set ℝ) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    have hX : x / (1 - x) ∈ IntermediateField.adjoin ℚ ({x / (1 - x), y / (1 - y)} : Set ℝ) :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
    have hY : y / (1 - y) ∈ IntermediateField.adjoin ℚ ({x / (1 - x), y / (1 - y)} : Set ℝ) :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rcases hz with hz | hz
    · rw [hz]
      have hmem := div_mem hX (add_mem (one_mem _) hX)
      have h' : x / (1 - x) / (1 + x / (1 - x)) = x := by
        first
        | (field_simp; done)
        | (field_simp; ring)
      rwa [h'] at hmem
    · rw [hz]
      have hmem := div_mem hY (add_mem (one_mem _) hY)
      have h' : y / (1 - y) / (1 + y / (1 - y)) = y := by
        first
        | (field_simp; done)
        | (field_simp; ring)
      rwa [h'] at hmem
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    have hx : x ∈ jointField x y := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
    have hy : y ∈ jointField x y :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rcases hz with hz | hz
    · rw [hz]
      exact div_mem hx (sub_mem (one_mem _) hx)
    · rw [hz]
      exact div_mem hy (sub_mem (one_mem _) hy)

/-- **Degree bound from two coprime curves through the Nahm point.** -/
theorem jointField_finrank_le {F G : MvPolynomial (Fin 2) ℚ} (hF : F ≠ 0) (hG : G ≠ 0)
    (hFG : IsRelPrime F G) {x y : ℝ} (hx1 : 1 - x ≠ 0) (hy1 : 1 - y ≠ 0)
    (hFz : aeval ![x / (1 - x), y / (1 - y)] F = 0)
    (hGz : aeval ![x / (1 - x), y / (1 - y)] G = 0) :
    FiniteDimensional ℚ (jointField x y) ∧
      Module.finrank ℚ (jointField x y) ≤
        degreeOf 0 F * degreeOf 1 G + degreeOf 1 F * degreeOf 0 G := by
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℝ, X₀ = x / (1 - x) := ⟨_, rfl⟩
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀ : ℝ, Y₀ = y / (1 - y) := ⟨_, rfl⟩
  rw [← hX₀, ← hY₀] at hFz hGz
  have hJ : jointField x y = IntermediateField.adjoin ℚ ({X₀, Y₀} : Set ℝ) := by
    rw [jointField_eq_adjoin_XY hx1 hy1, hX₀, hY₀]
  obtain ⟨hfinQ, hdimQ⟩ := finrank_quot_le hF hG hFG
  -- evaluation at `(X₀, Y₀)` kills `(F, G)`
  have hsub : ({F, G} : Set (MvPolynomial (Fin 2) ℚ)) ⊆
      RingHom.ker (aeval ![X₀, Y₀] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℝ) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hz with hz | hz
    · rw [hz]
      exact hFz
    · rw [hz]
      exact hGz
  have hker : ∀ a : MvPolynomial (Fin 2) ℚ, a ∈ Ideal.span ({F, G} : Set (MvPolynomial (Fin 2) ℚ)) →
      aeval ![X₀, Y₀] a = 0 :=
    fun a ha => RingHom.mem_ker.1 (Ideal.span_le.2 hsub ha)
  let ψ := Ideal.Quotient.liftₐ (Ideal.span ({F, G} : Set (MvPolynomial (Fin 2) ℚ)))
    (aeval ![X₀, Y₀]) hker
  have hψ : ∀ a : MvPolynomial (Fin 2) ℚ,
      ψ (Ideal.Quotient.mk (Ideal.span ({F, G} : Set (MvPolynomial (Fin 2) ℚ))) a) =
        aeval ![X₀, Y₀] a := fun a => rfl
  have hψX : ψ (Ideal.Quotient.mk (Ideal.span ({F, G} : Set (MvPolynomial (Fin 2) ℚ))) (X 0)) = X₀ := by
    rw [hψ]
    simp
  have hψY : ψ (Ideal.Quotient.mk (Ideal.span ({F, G} : Set (MvPolynomial (Fin 2) ℚ))) (X 1)) = Y₀ := by
    rw [hψ]
    simp
  -- `X₀` and `Y₀` are integral over `ℚ`
  have hX0int : IsIntegral ℚ X₀ := by
    have h := (IsIntegral.of_finite ℚ
      (Ideal.Quotient.mk (Ideal.span ({F, G} : Set (MvPolynomial (Fin 2) ℚ))) (X 0))).map ψ
    rwa [hψX] at h
  have hY0int : IsIntegral ℚ Y₀ := by
    have h := (IsIntegral.of_finite ℚ
      (Ideal.Quotient.mk (Ideal.span ({F, G} : Set (MvPolynomial (Fin 2) ℚ))) (X 1))).map ψ
    rwa [hψY] at h
  have halg : ∀ z ∈ ({X₀, Y₀} : Set ℝ), IsAlgebraic ℚ z := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz
    · rw [hz]
      exact hX0int.isAlgebraic
    · rw [hz]
      exact hY0int.isAlgebraic
  -- `ℚ[X₀, Y₀]` lies in the image of the quotient
  have hle : Algebra.adjoin ℚ ({X₀, Y₀} : Set ℝ) ≤ ψ.range := by
    apply Algebra.adjoin_le
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz
    · rw [hz, ← hψX]
      exact AlgHom.mem_range_self ψ _
    · rw [hz, ← hψY]
      exact AlgHom.mem_range_self ψ _
  have hrange : Subalgebra.toSubmodule ψ.range = LinearMap.range ψ.toLinearMap := by
    ext z
    simp [Subalgebra.mem_toSubmodule, AlgHom.mem_range, LinearMap.mem_range]
  have hle' : Subalgebra.toSubmodule (Algebra.adjoin ℚ ({X₀, Y₀} : Set ℝ)) ≤
      LinearMap.range ψ.toLinearMap := by
    rw [← hrange]
    exact Subalgebra.toSubmodule.monotone hle
  refine ⟨?_, ?_⟩
  · rw [hJ]
    exact IntermediateField.finiteDimensional_adjoin_pair hX0int hY0int
  · rw [hJ, ← IntermediateField.finrank_eq_finrank_subalgebra,
      IntermediateField.adjoin_algebraic_toSubalgebra halg, ← Subalgebra.finrank_toSubmodule]
    calc Module.finrank ℚ (Subalgebra.toSubmodule (Algebra.adjoin ℚ ({X₀, Y₀} : Set ℝ)))
        ≤ Module.finrank ℚ (LinearMap.range ψ.toLinearMap) := Submodule.finrank_mono hle'
      _ ≤ Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸
            Ideal.span ({F, G} : Set (MvPolynomial (Fin 2) ℚ))) := LinearMap.finrank_range_le _
      _ ≤ degreeOf 0 F * degreeOf 1 G + degreeOf 1 F * degreeOf 0 G := hdimQ

end NahmDR.D24
