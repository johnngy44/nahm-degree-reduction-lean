import NahmDR.StrassmannC

/-!
# Principal branches and the count of embeddings

The second layer of the 7-adic analysis (Section 10.1, Proposition 11.1 and Section 11.20).

* **`N`-th roots of principal units are unique** when `‖N‖ = 1` (`eq_of_pow_eq_pow`): if
  `‖u − 1‖ < 1`, `‖u' − 1‖ < 1` and `uᴺ = u'ᴺ` then `u = u'`. In `ℂ₇` this applies to every
  `N` prime to 7 (`C7.norm_natCast_eq_one`).
* **The principal branch** `(1 + ξ)ʰ` for `h ∈ ℤ₇` and `‖ξ‖ < 1` is the value at `ξ` of Mathlib's
  binomial series (`br`). Evaluation is a ring homomorphism, so `Nh = M` gives
  `(1 + ξ)ʰᴺ = (1 + ξ)ᴹ` (`br_pow`); the value is a principal unit (`norm_br_sub_one_le`) and is
  the sum of the series (`coe_eval₂Hom_eq_ev`, the bridge to `StrassmannC`).
  So if `(−X)ᴺ = yᴹ` holds in `K` and `σ(−X)` is a principal unit, then `σ(−X)` is the branch
  value at `σ(y) − 1` for every embedding `σ`: the paper's "principal branch expresses the other
  coordinate uniquely".
* **Counting embeddings.** `K →ₐ[ℚ] ℚ̄₇` has `[K : ℚ]` elements (`card_embeddings`), and when
  `K = ℚ(x, y)` an embedding is determined by the images of `x` and `y` (`embedding_ext`). This turns
  a bound on the number of zeros of a series into a bound on `[K : ℚ]` (`finrank_le_card`).
-/

open PowerSeries

namespace NahmDR.Branch7

open NahmDR.Strassmann

/-! ## Roots of principal units -/

section Roots

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem norm_eq_one_of_norm_sub_one_lt {u : F} (hu : ‖u - 1‖ < 1) : ‖u‖ = 1 := by
  have hne : ‖u - 1‖ ≠ ‖(1 : F)‖ := by rw [norm_one]; exact hu.ne
  have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
  rwa [sub_add_cancel, norm_one, max_eq_right hu.le] at h

theorem norm_pow_sub_one_le {ζ : F} (hζ : ‖ζ - 1‖ < 1) (i : ℕ) : ‖ζ ^ i - 1‖ ≤ ‖ζ - 1‖ := by
  have hz : ‖ζ‖ = 1 := norm_eq_one_of_norm_sub_one_lt hζ
  induction i with
  | zero => simp
  | succ i ih =>
    have e : ζ ^ (i + 1) - 1 = ζ * (ζ ^ i - 1) + (ζ - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul, hz, one_mul]
    exact ih

/-- **Principal units have unique `N`-th roots** when `‖N‖ = 1`. -/
theorem eq_of_pow_eq_pow {N : ℕ} (hN : ‖(N : F)‖ = 1) {u u' : F} (hu : ‖u - 1‖ < 1)
    (hu' : ‖u' - 1‖ < 1) (h : u ^ N = u' ^ N) : u = u' := by
  have hu'0 : u' ≠ 0 := fun h0 => by
    rw [h0, zero_sub, norm_neg, norm_one] at hu'
    exact lt_irrefl _ hu'
  obtain ⟨ζ, hζdef⟩ : ∃ ζ, ζ = u / u' := ⟨_, rfl⟩
  have hζ : ‖ζ - 1‖ < 1 := by
    have e1 : ζ - 1 = (u - u') / u' := by rw [hζdef, sub_div, div_self hu'0]
    have e2 : u - u' = (u - 1) - (u' - 1) := by ring
    rw [e1, norm_div, norm_eq_one_of_norm_sub_one_lt hu', div_one, e2, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt ?_
    rw [norm_neg]
    exact max_lt hu hu'
  have hζN : ζ ^ N = 1 := by rw [hζdef, div_pow, h, div_self (pow_ne_zero _ hu'0)]
  have hG : ‖(∑ i ∈ Finset.range N, ζ ^ i) - N‖ ≤ ‖ζ - 1‖ := by
    have e : (∑ i ∈ Finset.range N, ζ ^ i) - N = ∑ i ∈ Finset.range N, (ζ ^ i - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [e]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun i _ => norm_pow_sub_one_le hζ i
  have hGlt : ‖(∑ i ∈ Finset.range N, ζ ^ i) - N‖ < ‖(N : F)‖ := by
    rw [hN]; exact hG.trans_lt hζ
  have hGn : ‖∑ i ∈ Finset.range N, ζ ^ i‖ = 1 := by
    have h1 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hGlt.ne'
    have e : (N : F) + ((∑ i ∈ Finset.range N, ζ ^ i) - N) = ∑ i ∈ Finset.range N, ζ ^ i := by
      ring
    rwa [e, max_eq_left hGlt.le, hN] at h1
  have hG0 : ∑ i ∈ Finset.range N, ζ ^ i ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hGn
    exact zero_ne_one hGn
  have hmul : (∑ i ∈ Finset.range N, ζ ^ i) * (ζ - 1) = 0 := by
    rw [geom_sum_mul, hζN, sub_self]
  have hz1 : ζ = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hG0)
  rw [hζdef] at hz1
  exact (div_eq_one_iff_eq hu'0).mp hz1

end Roots

/-- In `ℂ₇`, `‖N‖ = 1` for every `N` prime to 7. -/
theorem C7.norm_natCast_eq_one {N : ℕ} (hN : Nat.Coprime 7 N) : ‖(N : C7)‖ = 1 := by
  rw [← map_natCast ιQ N, norm_ιQ, Padic.norm_natCast_eq_one_iff.mpr hN]

/-! ## The principal branch -/

section Branch

theorem binomialSeries_pow (h : ℤ_[7]) (N : ℕ) :
    binomialSeries ℤ_[7] h ^ N = binomialSeries ℤ_[7] ((N : ℤ_[7]) * h) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, ih, ← binomialSeries_add]
    congr 1
    push_cast
    ring

/-- The principal branch `(1 + ξ)ʰ` at a point of the open unit disc. -/
noncomputable def br (h : ℤ_[7]) {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) : O7 :=
  PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ) (binomialSeries ℤ_[7] h)

theorem eval₂Hom_X {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) :
    PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ) X = ξ := by
  rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

/-- If `N h = M` then `((1 + ξ)ʰ)ᴺ = (1 + ξ)ᴹ`. -/
theorem br_pow (h : ℤ_[7]) {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) {N M : ℕ}
    (hNM : (N : ℤ_[7]) * h = M) : br h hξ ^ N = (1 + ξ) ^ M := by
  rw [br, ← map_pow, binomialSeries_pow, hNM, binomialSeries_nat, map_pow, map_add, map_one,
    eval₂Hom_X hξ]

/-- The branch value is a principal unit: `‖(1 + ξ)ʰ − 1‖ ≤ ‖ξ‖`. -/
theorem norm_br_sub_one_le (h : ℤ_[7]) {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) :
    ‖((br h hξ : O7) : C7) - 1‖ ≤ ‖(ξ : C7)‖ := by
  obtain ⟨Q, hQ⟩ : X ∣ binomialSeries ℤ_[7] h - 1 := by
    rw [X_dvd_iff, map_sub, binomialSeries_constantCoeff, map_one, sub_self]
  have h1 : br h hξ - 1 = ξ * PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ) Q := by
    rw [br, ← map_one (PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ)), ← map_sub, hQ,
      map_mul, eval₂Hom_X hξ]
  have h2 : ((br h hξ : O7) : C7) - 1 =
      (ξ : C7) * ((PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ) Q : O7) : C7) := by
    have := congrArg (fun z : O7 => (z : C7)) h1
    simpa using this
  rw [h2, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (mem_O7.mp (PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ) Q).2)

theorem norm_br_sub_one_lt (h : ℤ_[7]) {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) :
    ‖((br h hξ : O7) : C7) - 1‖ < 1 :=
  (norm_br_sub_one_le h hξ).trans_lt hξ

/-- **Uniqueness of the principal branch.** A principal unit `u` with `uᴺ = (1 + ξ)ᴹ`, where
`7 ∤ N` and `N h = M`, is the branch value `(1 + ξ)ʰ`. -/
theorem eq_br (h : ℤ_[7]) {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) {N M : ℕ} (hN : Nat.Coprime 7 N)
    (hNM : (N : ℤ_[7]) * h = M) {u : C7} (hu : ‖u - 1‖ < 1) (huN : u ^ N = (1 + (ξ : C7)) ^ M) :
    u = ((br h hξ : O7) : C7) := by
  refine eq_of_pow_eq_pow (C7.norm_natCast_eq_one hN) hu (norm_br_sub_one_lt h hξ) ?_
  rw [huN]
  have := congrArg (fun z : O7 => (z : C7)) (br_pow h hξ hNM)
  simpa using this.symm

/-- **The value of a series over `ℤ₇` is the sum of its terms**, in the form used by
`StrassmannC`. -/
theorem coe_eval₂Hom_eq_ev (g : PowerSeries ℤ_[7]) {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) :
    ((PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 hξ) g : O7) : C7) =
      StrassmannC.ev (fun n => ιC (PowerSeries.coeff n g)) (ξ : C7) := by
  have hs := PowerSeries.hasSum_eval₂ continuous_ιZ (hasEval_O7 hξ) g
  have hf : (fun n => ιC (PowerSeries.coeff n g) * (ξ : C7) ^ n) =
      ⇑O7.subtype ∘ fun d => ιZ (PowerSeries.coeff d g) * ξ ^ d := by
    funext n
    simp only [Function.comp_apply, map_mul, map_pow]
    rfl
  have h2 : HasSum (fun n => ιC (PowerSeries.coeff n g) * (ξ : C7) ^ n)
      ((PowerSeries.eval₂ ιZ ξ g : O7) : C7) := by
    rw [hf]
    exact hs.map O7.subtype continuous_subtype_val
  rw [PowerSeries.coe_eval₂Hom]
  exact h2.tsum_eq.symm

end Branch

/-! ## Counting embeddings -/

section Embeddings

/-- `ℚ̄₇ → ℂ₇`. -/
noncomputable def ιA : PadicAlgCl 7 →+* C7 := algebraMap (PadicAlgCl 7) ℂ_[7]

theorem norm_ιA (x : PadicAlgCl 7) : ‖ιA x‖ = ‖x‖ := PadicComplex.norm_extends 7 x

theorem ιA_injective : Function.Injective ιA := ιA.injective

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- A number field has `[K : ℚ]` embeddings into `ℚ̄₇`. -/
theorem card_embeddings : Fintype.card (K →ₐ[ℚ] PadicAlgCl 7) = Module.finrank ℚ K :=
  AlgHom.card ℚ K (PadicAlgCl 7)

omit [FiniteDimensional ℚ K] in
/-- If `K = ℚ(x, y)`, an embedding is determined by the images of `x` and `y`. -/
theorem embedding_ext {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    {σ τ : K →ₐ[ℚ] PadicAlgCl 7} (hx : ιA (σ x) = ιA (τ x)) (hy : ιA (σ y) = ιA (τ y)) :
    σ = τ := by
  refine AlgHom.ext_of_adjoin_eq_top hgen fun z hz => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact ιA_injective hx
  · exact ιA_injective hy

/-- **From zeros to degree.** If `P` holds for every embedding and the embeddings satisfying `P`
inject into a finite set `S`, then they number at most `|S|`. -/
theorem card_filter_le {P : (K →ₐ[ℚ] PadicAlgCl 7) → Prop} [DecidablePred P] {α : Type*}
    (f : (K →ₐ[ℚ] PadicAlgCl 7) → α) (hf : ∀ σ τ, P σ → P τ → f σ = f τ → σ = τ)
    (S : Finset α) (hS : ∀ σ, P σ → f σ ∈ S) :
    (Finset.univ.filter P).card ≤ S.card := by
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro σ hσ
    have hPσ : P σ := by simpa using hσ
    simpa using hS σ hPσ
  · intro σ hσ τ hτ hst
    exact hf σ τ (by simpa using hσ) (by simpa using hτ) hst

/-- The case where `P` holds for all embeddings: `[K : ℚ] ≤ |S|`. -/
theorem finrank_le_card {α : Type*} (f : (K →ₐ[ℚ] PadicAlgCl 7) → α)
    (hf : Function.Injective f) (S : Finset α) (hS : ∀ σ, f σ ∈ S) :
    Module.finrank ℚ K ≤ S.card := by
  classical
  rw [← card_embeddings, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro σ _
    simpa using hS σ
  · intro σ _ τ _ h
    exact hf h

end Embeddings

end NahmDR.Branch7
