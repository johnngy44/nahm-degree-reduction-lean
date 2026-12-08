import NahmDR.Conj24

/-!
# A second embedding with the same norms

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.3.
`Conj24.two_conj_val` gives, for `w ∈ K` of valuation `1/7` at an embedding `σ₀ : K → ℚ̄₇`, a
second embedding `σ₁` with `σ₁ w ≠ σ₀ w` and `‖σ₁ w‖ = ‖σ₀ w‖`. For the isolated points the
second embedding has to be at a place of the same kind: every norm condition at `σ₀` must hold
at `σ₁`. Here `σ₁ = g ∘ σ₀` for a homomorphism `g : ℚ̄₇ → ℚ̄₇` over `ℚ₇` that moves `σ₀ w`
(`exists_isom_move`), and `g` preserves the norm: the norm of `ℚ̄₇` is the spectral norm, a
function of the minimal polynomial over `ℚ₇`, which `g` does not change. So

  `‖σ₁ z‖ = ‖σ₀ z‖` for every `z ∈ K`

(`two_conj_isom`, `two_conj_isom_val`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Polynomial NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Val7

namespace NahmDR.Conj24

/-- A homomorphism of `ℚ̄₇` over `ℚ₇` that moves `y ∉ ℚ₇`. It preserves the norm. -/
theorem exists_isom_move {y : PadicAlgCl 7}
    (hy : y ∉ (algebraMap ℚ_[7] (PadicAlgCl 7)).range) :
    ∃ g : PadicAlgCl 7 →ₐ[ℚ_[7]] PadicAlgCl 7, g y ≠ y ∧ ∀ z : PadicAlgCl 7, ‖g z‖ = ‖z‖ := by
  obtain ⟨y', hne, -, hmin⟩ := exists_conj_root hy
  have hroot : aeval y' (minpoly ℚ_[7] y) = 0 := by
    rw [← hmin]
    exact minpoly.aeval ℚ_[7] y'
  have hK' : ∀ s : PadicAlgCl 7, IsIntegral ℚ_[7] s ∧
      Splits (algebraMap ℚ_[7] (PadicAlgCl 7)) (minpoly ℚ_[7] s) := fun s =>
    ⟨((PadicAlgCl.isAlgebraic 7).isAlgebraic s).isIntegral, IsAlgClosed.splits_codomain _⟩
  obtain ⟨g, hg⟩ := IntermediateField.exists_algHom_of_splits_of_aeval hK' hroot
  have hinj : Function.Injective g := g.toRingHom.injective
  have e : ∀ z : PadicAlgCl 7, ‖z‖ = spectralValue (minpoly ℚ_[7] z) := fun z => rfl
  refine ⟨g, ?_, fun z => ?_⟩
  · rw [hg]
    exact hne
  · rw [e (g z), e z, minpoly.algHom_eq g hinj z]

section Field

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- **A second embedding with the same norms**: if `σ₀ w` is not in `ℚ₇`, another embedding
`σ₁` moves `w`, and `‖σ₁ z‖ = ‖σ₀ z‖` for every `z ∈ K`. -/
theorem two_conj_isom (σ₀ : K →ₐ[ℚ] PadicAlgCl 7) (w : K)
    (hy : σ₀ w ∉ (algebraMap ℚ_[7] (PadicAlgCl 7)).range) :
    ∃ σ₁ : K →ₐ[ℚ] PadicAlgCl 7, σ₁ w ≠ σ₀ w ∧ ∀ z : K, ‖σ₁ z‖ = ‖σ₀ z‖ := by
  obtain ⟨g, hne, hnorm⟩ := exists_isom_move hy
  have happ : ∀ z : K, (g.toRingHom.comp σ₀.toRingHom).toRatAlgHom z = g (σ₀ z) :=
    fun z => rfl
  refine ⟨(g.toRingHom.comp σ₀.toRingHom).toRatAlgHom, ?_, fun z => ?_⟩
  · rw [happ]
    exact hne
  · rw [happ]
    exact hnorm (σ₀ z)

/-- An element of valuation `1/7` at an embedding is not in `ℚ₇`. -/
theorem not_padic_of_val (σ₀ : K →ₐ[ℚ] PadicAlgCl 7) (w : K) (hv : val (emb σ₀ w) = 1 / 7) :
    σ₀ w ∉ (algebraMap ℚ_[7] (PadicAlgCl 7)).range := by
  rintro ⟨z, hz⟩
  by_cases h0 : z = 0
  · rw [emb_apply, ← hz, h0, map_zero, map_zero] at hv
    unfold val at hv
    rw [norm_zero, Real.logb_zero, neg_zero] at hv
    norm_num at hv
  · have h := val_padic h0
    rw [hz, ← emb_apply, hv] at h
    have h7 : (7 : ℝ) * (z.valuation : ℝ) = 1 := by
      rw [← h]
      norm_num
    have h7' : (7 : ℤ) * z.valuation = 1 := by exact_mod_cast h7
    omega

/-- **A second embedding with the same norms, at an element of valuation `1/7`.** -/
theorem two_conj_isom_val (σ₀ : K →ₐ[ℚ] PadicAlgCl 7) (w : K) (hv : val (emb σ₀ w) = 1 / 7) :
    ∃ σ₁ : K →ₐ[ℚ] PadicAlgCl 7, emb σ₁ w ≠ emb σ₀ w ∧ ∀ z : K, ‖emb σ₁ z‖ = ‖emb σ₀ z‖ := by
  obtain ⟨σ₁, hne, hnorm⟩ := two_conj_isom σ₀ w (not_padic_of_val σ₀ w hv)
  refine ⟨σ₁, ?_, fun z => ?_⟩
  · rw [emb_apply, emb_apply]
    exact fun h => hne (ιA.injective h)
  · rw [emb_apply, emb_apply, norm_ιA, norm_ιA]
    exact hnorm z

end Field

end NahmDR.Conj24
