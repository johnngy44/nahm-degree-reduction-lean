import NahmDR.EntryData
import NahmDR.NahmPoint

/-!
# Entry: from the hypotheses of Theorem 2.2 to a datum

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 19.1. The
frozen statement `NahmDR.degree_reduction` is about the subfield `K = ℚ(x, y)` of `ℝ`
(`jointField x y`), the real Nahm equations with real powers, and the coefficients `λ_j`
evaluated in `ℝ`. The rows are stated for an abstract field `K` with two generators and a real
embedding. This file is the bridge.

* `ratModule`, `module_eq`, `numberField_of_finite`, `finrank_le_generic`, `finrank_generic_le`:
  the `ℚ`-vector space structure of a field of characteristic zero is unique, so finiteness and
  the degree do not depend on the instance used to state them.
* `gen_of_real`: if every element of `K` lies in `ℚ(ρ(x), ρ(y)) ⊆ ℝ`, then `x, y` generate `K` as
  a `ℚ`-algebra. `mem_joint_of_gen`: the converse.
* `base_data`: the datum (`Entry.EData`) of a positive definite matrix at its positive point.
* `EData.rpow1`, `EData.rpow2`, `EData.lamAt_one`, `EData.lamAt_zero`: the real form of a datum
  with a positive point, as in the frozen statement.
* `joint_eq_of_gen`: two pairs of generators of `K` have the same joint field in `ℝ`.
* `gx`, `gy`, `ρ0`: the generators and the inclusion of `jointField x y`; `bridge`: the frozen
  statement follows from a statement about data over number fields.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NahmDR.Entry

/-! ## The `ℚ`-structure of a field -/

/-- The `ℚ`-vector space structure of a field of characteristic zero. -/
abbrev ratModule (K : Type*) [Field K] [CharZero K] : Module ℚ K := inferInstance

/-- A field of characteristic zero has only one `ℚ`-vector space structure. -/
theorem module_eq (K : Type*) [Field K] [CharZero K] (m : Module ℚ K) : m = ratModule K :=
  Subsingleton.elim _ _

/-- A field of characteristic zero that is finite over `ℚ` (for any `ℚ`-module structure) is a
number field. -/
theorem numberField_of_finite {K : Type*} [Field K] [CharZero K] (m : Module ℚ K)
    (h : @Module.Finite ℚ K _ _ m) : NumberField K := by
  have e : m = ratModule K := module_eq K m
  subst e
  exact { to_charZero := inferInstance, to_finiteDimensional := h }

/-- The degree does not depend on the `ℚ`-module structure. -/
theorem finrank_le_generic {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (h : Module.finrank ℚ K ≤ n) (m : Module ℚ K) : @Module.finrank ℚ K _ _ m ≤ n := by
  have e : m = ratModule K := module_eq K m
  subst e
  exact h

/-- The degree does not depend on the `ℚ`-module structure. -/
theorem finrank_generic_le {K : Type*} [Field K] [CharZero K] {n : ℕ} (m : Module ℚ K)
    (h : @Module.finrank ℚ K _ _ m ≤ n) : @Module.finrank ℚ K _ _ (ratModule K) ≤ n := by
  have e : m = ratModule K := module_eq K m
  subst e
  exact h

/-! ## Generators -/

section Abstract

variable {K : Type*} [Field K] [CharZero K]

/-- `λ_j` of the frozen statement at a real point is the image of `λ_j` in `K`. -/
theorem lamAt_map (ρ : K →+* ℝ) (a b d B C : ℚ) (x y : K) (j : ℕ) :
    lamAt a b d B C (ρ x) (ρ y) j =
      ρ (lam (a : K) (b : K) (d : K) (B : K) (C : K) (x / (1 - x)) (y / (1 - y)) j) := by
  have h := map_lam ρ (a : K) (b : K) (d : K) (B : K) (C : K) (x / (1 - x)) (y / (1 - y)) j
  rw [map_ratCast ρ, map_ratCast ρ, map_ratCast ρ, map_ratCast ρ, map_ratCast ρ, map_div₀ ρ,
    map_div₀ ρ, map_sub ρ, map_sub ρ, map_one ρ] at h
  exact h.symm

namespace EData

variable {ρ : K →+* ℝ} {a b d B C r : ℚ} {x y : K}

/-- `λ₁` of the frozen statement at the real point of a datum. -/
theorem lamAt_one (E : EData ρ a b d B C r x y) : lamAt a b d B C (ρ x) (ρ y) 1 = (r : ℝ) := by
  rw [lamAt_map ρ a b d B C x y 1, E.hl1, map_ratCast ρ]

/-- `λ₂, …, λ₅` of the frozen statement at the real point of a datum. -/
theorem lamAt_zero (E : EData ρ a b d B C r x y) {j : ℕ} (hj : j ∈ [2, 3, 4, 5]) :
    lamAt a b d B C (ρ x) (ρ y) j = 0 := by
  rw [lamAt_map ρ a b d B C x y j, E.hl j hj, map_zero ρ]

/-- **The first real Nahm equation** of a datum with a positive point. -/
theorem rpow1 (E : EData ρ a b d B C r x y) (hx : 0 < ρ x) (hx1 : ρ x < 1) (hy : 0 < ρ y) :
    1 - ρ x = ρ x ^ (a : ℝ) * ρ y ^ (b : ℝ) := by
  have h1 : 0 < 1 - ρ x := by linarith
  have L := E.L1
  unfold lg at L
  rw [map_sub ρ, map_one ρ] at L
  have hpos : 0 < ρ x ^ (a : ℝ) * ρ y ^ (b : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)
  have e : Real.log (ρ x ^ (a : ℝ) * ρ y ^ (b : ℝ)) =
      (a : ℝ) * Real.log (ρ x) + (b : ℝ) * Real.log (ρ y) := log_nahm hx hy rfl
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr h1) (Set.mem_Ioi.mpr hpos) (L.trans e.symm)

/-- **The second real Nahm equation** of a datum with a positive point. -/
theorem rpow2 (E : EData ρ a b d B C r x y) (hx : 0 < ρ x) (hy : 0 < ρ y) (hy1 : ρ y < 1) :
    1 - ρ y = ρ x ^ (b : ℝ) * ρ y ^ (d : ℝ) := by
  have h1 : 0 < 1 - ρ y := by linarith
  have L := E.L2
  unfold lg at L
  rw [map_sub ρ, map_one ρ] at L
  have hpos : 0 < ρ x ^ (b : ℝ) * ρ y ^ (d : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)
  have e : Real.log (ρ x ^ (b : ℝ) * ρ y ^ (d : ℝ)) =
      (b : ℝ) * Real.log (ρ x) + (d : ℝ) * Real.log (ρ y) := log_nahm hx hy rfl
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr h1) (Set.mem_Ioi.mpr hpos) (L.trans e.symm)

end EData

/-- If every element of `K` lies in `ℚ(ρ(x), ρ(y))`, then `x` and `y` generate `K`. -/
theorem gen_of_real [FiniteDimensional ℚ K] (ρ : K →+* ℝ) (x y : K)
    (h : ∀ k : K, ρ k ∈ jointField (ρ x) (ρ y)) : Algebra.adjoin ℚ {x, y} = ⊤ := by
  obtain ⟨A, hA⟩ : ∃ A : Subalgebra ℚ K, A = Algebra.adjoin ℚ {x, y} := ⟨_, rfl⟩
  rw [← hA]
  have hxA : x ∈ A := by
    rw [hA]
    exact Algebra.subset_adjoin (Set.mem_insert _ _)
  have hyA : y ∈ A := by
    rw [hA]
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have key : ∀ z : ℝ, z ∈ jointField (ρ x) (ρ y) → ∃ k : K, k ∈ A ∧ ρ k = z := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem z hz =>
      rcases Set.mem_insert_iff.mp hz with h1 | h1
      · exact ⟨x, hxA, h1.symm⟩
      · exact ⟨y, hyA, (Set.mem_singleton_iff.mp h1).symm⟩
    | algebraMap q =>
      refine ⟨algebraMap ℚ K q, A.algebraMap_mem q, ?_⟩
      rw [eq_ratCast, eq_ratCast, map_ratCast]
    | add z w hz hw pz pw =>
      obtain ⟨k1, hk1, e1⟩ := pz
      obtain ⟨k2, hk2, e2⟩ := pw
      exact ⟨k1 + k2, A.add_mem hk1 hk2, by rw [map_add, e1, e2]⟩
    | inv z hz pz =>
      obtain ⟨k1, hk1, e1⟩ := pz
      have hinv : k1⁻¹ ∈ A :=
        A.inv_mem_of_algebraic (x := ⟨k1, hk1⟩) (IsAlgebraic.of_finite ℚ _)
      exact ⟨k1⁻¹, hinv, by rw [map_inv₀, e1]⟩
    | mul z w hz hw pz pw =>
      obtain ⟨k1, hk1, e1⟩ := pz
      obtain ⟨k2, hk2, e2⟩ := pw
      exact ⟨k1 * k2, A.mul_mem hk1 hk2, by rw [map_mul, e1, e2]⟩
  rw [Algebra.eq_top_iff]
  intro k
  obtain ⟨k', hk', e⟩ := key (ρ k) (h k)
  have hkk : k' = k := ρ.injective e
  rw [← hkk]
  exact hk'

/-- If `x` and `y` generate `K`, every element of `K` lies in `ℚ(ρ(x), ρ(y))`. -/
theorem mem_joint_of_gen (ρ : K →+* ℝ) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (k : K) :
    ρ k ∈ jointField (ρ x) (ρ y) := by
  have hk : k ∈ Algebra.adjoin ℚ ({x, y} : Set K) := by
    rw [hgen]
    exact Algebra.mem_top
  induction hk using Algebra.adjoin_induction with
  | mem z hz =>
    rcases Set.mem_insert_iff.mp hz with h1 | h1
    · rw [h1]
      exact IntermediateField.subset_adjoin ℚ ({ρ x, ρ y} : Set ℝ) (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.mp h1]
      exact IntermediateField.subset_adjoin ℚ ({ρ x, ρ y} : Set ℝ)
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  | algebraMap q =>
    have e : ρ (algebraMap ℚ K q) = algebraMap ℚ ℝ q := by
      rw [eq_ratCast, eq_ratCast, map_ratCast]
    rw [e]
    exact IntermediateField.algebraMap_mem _ q
  | add z w hz hw pz pw =>
    rw [map_add]
    exact add_mem pz pw
  | mul z w hz hw pz pw =>
    rw [map_mul]
    exact mul_mem pz pw

/-- **The datum of a positive definite matrix at its positive point**: the hypotheses of
Theorem 2.2 for a field `K` with two generators and a real embedding. -/
theorem base_data (ρ : K →+* ℝ) {a b d B C r : ℚ} (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2)
    {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx : ρ x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : ρ y ∈ Set.Ioo (0 : ℝ) 1) (hN₁ : 1 - ρ x = ρ x ^ (a : ℝ) * ρ y ^ (b : ℝ))
    (hN₂ : 1 - ρ y = ρ x ^ (b : ℝ) * ρ y ^ (d : ℝ))
    (hl1 : lamAt a b d B C (ρ x) (ρ y) 1 = (r : ℝ))
    (hl : ∀ j ∈ ({2, 3, 4, 5} : Finset ℕ), lamAt a b d B C (ρ x) (ρ y) j = 0) :
    EData ρ a b d B C r x y := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero ρ] at hx
    exact lt_irrefl _ hx.1
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero ρ] at hy
    exact lt_irrefl _ hy.1
  have hx1 : x ≠ 1 := by
    intro h
    rw [h, map_one ρ] at hx
    exact lt_irrefl _ hx.2
  have hy1 : y ≠ 1 := by
    intro h
    rw [h, map_one ρ] at hy
    exact lt_irrefl _ hy.2
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hΔR : (0 : ℝ) < (a : ℝ) * (d : ℝ) - (b : ℝ) ^ 2 := by exact_mod_cast hΔ
  have hdR : (0 : ℝ) < (d : ℝ) := by
    by_contra hn
    have hd' : (d : ℝ) ≤ 0 := not_lt.mp hn
    nlinarith [sq_nonneg (b : ℝ), mul_nonneg haR.le (neg_nonneg.mpr hd')]
  refine ⟨hx0, hy0, hx1, hy1, hgen, ?_, ?_, ?_, ?_, ?_⟩
  · unfold lg
    rw [map_sub ρ, map_one ρ]
    exact log_nahm hx.1 hy.1 hN₁
  · unfold lg
    rw [map_sub ρ, map_one ρ]
    exact log_nahm hx.1 hy.1 hN₂
  · intro h0
    have h := congrArg ρ h0
    rw [Ncap.map_hessDet ρ, map_ratCast ρ, map_ratCast ρ, map_ratCast ρ, map_div₀ ρ, map_div₀ ρ,
      map_sub ρ, map_sub ρ, map_one ρ, map_zero ρ] at h
    have hX : 0 < ρ x / (1 - ρ x) := div_pos hx.1 (by linarith [hx.2])
    have hY : 0 < ρ y / (1 - ρ y) := div_pos hy.1 (by linarith [hy.2])
    unfold hessDet at h
    nlinarith [mul_pos haR hY, mul_pos hX hdR, mul_pos hX hY]
  · apply ρ.injective
    rw [← lamAt_map ρ a b d B C x y 1, map_ratCast ρ]
    exact hl1
  · intro j hj
    apply ρ.injective
    rw [← lamAt_map ρ a b d B C x y j, map_zero ρ]
    refine hl j ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> first | decide | simp

end Abstract

/-! ## The joint field -/

/-- The first generator of `ℚ(x, y)`. -/
abbrev gx (x y : ℝ) : jointField x y :=
  ⟨x, IntermediateField.subset_adjoin ℚ ({x, y} : Set ℝ) (Set.mem_insert _ _)⟩

/-- The second generator of `ℚ(x, y)`. -/
abbrev gy (x y : ℝ) : jointField x y :=
  ⟨y, IntermediateField.subset_adjoin ℚ ({x, y} : Set ℝ)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

/-- The inclusion of `ℚ(x, y)` in `ℝ`. -/
def ρ0 (x y : ℝ) : jointField x y →+* ℝ := (jointField x y).val.toRingHom

theorem ρ0_apply (x y : ℝ) (k : jointField x y) : ρ0 x y k = (k : ℝ) := rfl

/-- `ℚ(x, y)` has characteristic zero. -/
theorem charZero_joint (x y : ℝ) : CharZero (jointField x y) :=
  ⟨fun m n hmn => by
    have h := congrArg (ρ0 x y) hmn
    rw [map_natCast, map_natCast] at h
    exact Nat.cast_injective h⟩

/-- Two pairs of generators of `K` have the same joint field in `ℝ`. -/
theorem joint_eq_of_gen {K : Type*} [Field K] [CharZero K] (ρ : K →+* ℝ) {x y u v : K}
    (hxy : Algebra.adjoin ℚ {x, y} = ⊤) (huv : Algebra.adjoin ℚ {u, v} = ⊤) :
    jointField (ρ u) (ρ v) = jointField (ρ x) (ρ y) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with h1 | h1
    · rw [h1]
      exact mem_joint_of_gen ρ hxy u
    · rw [Set.mem_singleton_iff.mp h1]
      exact mem_joint_of_gen ρ hxy v
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with h1 | h1
    · rw [h1]
      exact mem_joint_of_gen ρ huv x
    · rw [Set.mem_singleton_iff.mp h1]
      exact mem_joint_of_gen ρ huv y

/-- **The bridge.** Theorem 2.2 for `ℚ(x, y) ⊆ ℝ` follows from the statement for a datum over
a number field with a real embedding at a positive point. -/
theorem bridge (a b d B C : ℚ) (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2)
    (x y : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hN₁ : 1 - x = x ^ (a : ℝ) * y ^ (b : ℝ))
    (hN₂ : 1 - y = x ^ (b : ℝ) * y ^ (d : ℝ))
    (hfin : FiniteDimensional ℚ (jointField x y))
    (h24 : Module.finrank ℚ (jointField x y) ≤ 24)
    (hlam₁ : ∃ r : ℚ, lamAt a b d B C x y 1 = (r : ℝ))
    (hlam : ∀ j ∈ ({2, 3, 4, 5} : Finset ℕ), lamAt a b d B C x y j = 0)
    (P : ∀ (K : Type) [Field K] [NumberField K] (ρ : K →+* ℝ) (u v : K) (r : ℚ),
      EData ρ a b d B C r u v → ρ u ∈ Set.Ioo (0 : ℝ) 1 → ρ v ∈ Set.Ioo (0 : ℝ) 1 →
      Module.finrank ℚ K ≤ 24 → Module.finrank ℚ K ≤ 4) :
    Module.finrank ℚ (jointField x y) ≤ 4 := by
  obtain ⟨r, hr⟩ := hlam₁
  haveI hC0 : CharZero (jointField x y) := charZero_joint x y
  haveI hNF : NumberField (jointField x y) := numberField_of_finite _ hfin
  haveI hFD := hNF.to_finiteDimensional
  have hgen := gen_of_real (ρ0 x y) (gx x y) (gy x y) (fun k => k.2)
  have E := base_data (ρ0 x y) ha hΔ hgen hx hy hN₁ hN₂ hr hlam
  have h24' := finrank_generic_le _ h24
  exact finrank_le_generic (P (jointField x y) (ρ0 x y) (gx x y) (gy x y) r E hx hy h24') _

end NahmDR.Entry
