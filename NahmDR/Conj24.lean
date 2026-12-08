import NahmDR.Ram24

/-!
# A second embedding of the same norm

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.3: "The
excluded nonflat points have unique unramified lifts … At an equal-depth place the power lemma
forces ramification divisible by seven. Thus these points cannot occur."

The paper compares an unramified lift with a ramified place. Here the same contradiction is
reached with two embeddings. If `w ∈ K` has valuation `1/7` at an embedding `σ₀ : K → ℚ̄₇`
(Lemma 24.2 at an equal-depth place), then `σ₀ w ∉ ℚ₇`, so its minimal polynomial over `ℚ₇` has
a second root `y'`. The norm of `ℚ̄₇` is the spectral norm, which depends only on the minimal
polynomial over `ℚ₇`, so `‖y'‖ = ‖σ₀ w‖`; and `y'` is a root of the minimal polynomial of `w`
over `ℚ`, so `y' = σ₁ w` for an embedding `σ₁` (`two_conj`, `two_conj_val`). The embedding `σ₁`
is again at an equal-depth place; uniqueness of the point over a residue point then gives
`σ₁ w = σ₀ w`.

No Hensel lift and no Galois group is used.
-/

noncomputable section

open Polynomial NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Val7

namespace NahmDR.Conj24

/-- A second root of the minimal polynomial over `ℚ₇`; it has the same norm. -/
theorem exists_conj_root {y : PadicAlgCl 7}
    (hy : y ∉ (algebraMap ℚ_[7] (PadicAlgCl 7)).range) :
    ∃ y' : PadicAlgCl 7, y' ≠ y ∧ ‖y'‖ = ‖y‖ ∧ minpoly ℚ_[7] y' = minpoly ℚ_[7] y := by
  have hint : IsIntegral ℚ_[7] y := ((PadicAlgCl.isAlgebraic 7).isAlgebraic y).isIntegral
  have hirr : Irreducible (minpoly ℚ_[7] y) := minpoly.irreducible hint
  have hsep : (minpoly ℚ_[7] y).Separable := hirr.separable
  have hsplit : Splits (algebraMap ℚ_[7] (PadicAlgCl 7)) (minpoly ℚ_[7] y) :=
    IsAlgClosed.splits_codomain _
  have hcard : Fintype.card ((minpoly ℚ_[7] y).rootSet (PadicAlgCl 7)) =
      (minpoly ℚ_[7] y).natDegree := card_rootSet_eq_natDegree hsep hsplit
  have hpos : 0 < (minpoly ℚ_[7] y).natDegree := minpoly.natDegree_pos hint
  have hne1 : (minpoly ℚ_[7] y).natDegree ≠ 1 := fun h =>
    hy (minpoly.natDegree_eq_one_iff.mp h)
  have h2 : 1 < Fintype.card ((minpoly ℚ_[7] y).rootSet (PadicAlgCl 7)) := by
    rw [hcard]
    omega
  have hmem : y ∈ (minpoly ℚ_[7] y).rootSet (PadicAlgCl 7) :=
    mem_rootSet.mpr ⟨minpoly.ne_zero hint, minpoly.aeval ℚ_[7] y⟩
  obtain ⟨⟨y', hy'⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card h2 ⟨y, hmem⟩
  have hroot : aeval y' (minpoly ℚ_[7] y) = 0 := (mem_rootSet.mp hy').2
  have hmin : minpoly ℚ_[7] y = minpoly ℚ_[7] y' :=
    minpoly.eq_of_irreducible_of_monic hirr hroot (minpoly.monic hint)
  have e : ∀ z : PadicAlgCl 7, ‖z‖ = spectralValue (minpoly ℚ_[7] z) := fun z => rfl
  refine ⟨y', fun h => hne (Subtype.ext h), ?_, hmin.symm⟩
  rw [e y', e y, hmin]

section Field

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- **A second embedding with the same norm**: if `σ₀ w` is not in `ℚ₇`, another embedding
takes `w` to a different element of the same norm. -/
theorem two_conj (σ₀ : K →ₐ[ℚ] PadicAlgCl 7) (w : K)
    (hy : σ₀ w ∉ (algebraMap ℚ_[7] (PadicAlgCl 7)).range) :
    ∃ σ₁ : K →ₐ[ℚ] PadicAlgCl 7, σ₁ w ≠ σ₀ w ∧ ‖σ₁ w‖ = ‖σ₀ w‖ := by
  obtain ⟨y', hne, hnorm, hmin⟩ := exists_conj_root hy
  have ecomp : (algebraMap ℚ_[7] (PadicAlgCl 7)).comp (algebraMap ℚ ℚ_[7]) =
      algebraMap ℚ (PadicAlgCl 7) := RingHom.ext_rat _ _
  -- `σ₀ w` is a root of the minimal polynomial of `w` over `ℚ`
  have h0 : aeval (σ₀ w) (minpoly ℚ w) = 0 := by
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hdvd : minpoly ℚ_[7] (σ₀ w) ∣ (minpoly ℚ w).map (algebraMap ℚ ℚ_[7]) := by
    refine minpoly.dvd ℚ_[7] (σ₀ w) ?_
    rw [aeval_def, eval₂_map, ecomp, ← aeval_def]
    exact h0
  -- so is `y'`
  have h1 : aeval y' (minpoly ℚ w) = 0 := by
    obtain ⟨c, hc⟩ := hdvd
    have hy'0 : aeval y' (minpoly ℚ_[7] (σ₀ w)) = 0 := by
      rw [← hmin]
      exact minpoly.aeval ℚ_[7] y'
    have h2 : aeval y' ((minpoly ℚ w).map (algebraMap ℚ ℚ_[7])) = 0 := by
      rw [hc, map_mul, hy'0, zero_mul]
    rw [aeval_def, eval₂_map, ecomp, ← aeval_def] at h2
    exact h2
  have hK' : ∀ s : K, IsIntegral ℚ s ∧
      Splits (algebraMap ℚ (PadicAlgCl 7)) (minpoly ℚ s) := fun s =>
    ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits_codomain _⟩
  obtain ⟨σ₁, hσ₁⟩ := IntermediateField.exists_algHom_of_splits_of_aeval hK' h1
  refine ⟨σ₁, ?_, ?_⟩
  · rw [hσ₁]
    exact hne
  · rw [hσ₁]
    exact hnorm

/-- The valuation of a nonzero element of `ℚ₇` is an integer. -/
theorem val_padic {z : ℚ_[7]} (hz : z ≠ 0) :
    val (ιA (algebraMap ℚ_[7] (PadicAlgCl 7) z)) = (z.valuation : ℝ) := by
  have e1 : ‖z‖ = ((7 : ℕ) : ℝ) ^ (-z.valuation) := Padic.norm_eq_zpow_neg_valuation hz
  have e2 : ((7 : ℕ) : ℝ) = 7 := by norm_num
  have hn : ‖ιA (algebraMap ℚ_[7] (PadicAlgCl 7) z)‖ = ‖(7 : C7) ^ z.valuation‖ := by
    rw [norm_ιA, PadicAlgCl.norm_extends, e1, e2, norm_zpow, C7.norm_seven, inv_zpow']
  rw [val_eq_of_norm_eq hn, val_zpow, val_seven, mul_one]

/-- **A second embedding of the same norm, at an element of valuation `1/7`.** -/
theorem two_conj_val (σ₀ : K →ₐ[ℚ] PadicAlgCl 7) (w : K) (hv : val (emb σ₀ w) = 1 / 7) :
    ∃ σ₁ : K →ₐ[ℚ] PadicAlgCl 7, emb σ₁ w ≠ emb σ₀ w ∧ ‖emb σ₁ w‖ = ‖emb σ₀ w‖ := by
  have hy : σ₀ w ∉ (algebraMap ℚ_[7] (PadicAlgCl 7)).range := by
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
  obtain ⟨σ₁, hne, hnorm⟩ := two_conj σ₀ w hy
  refine ⟨σ₁, ?_, ?_⟩
  · rw [emb_apply, emb_apply]
    exact fun h => hne (ιA.injective h)
  · rw [emb_apply, emb_apply, norm_ιA, norm_ιA]
    exact hnorm

end Field

end NahmDR.Conj24
