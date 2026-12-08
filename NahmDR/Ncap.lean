import NahmDR.Thm1114
import NahmDR.Lemma11
import NahmDR.Naturality

/-!
# The total nonunit contribution: `n_N ≤ 2`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), the lemma
"The total nonunit contribution" (`v₇(h) > 0`, `τ ∈ ℤ₇`), which combines Theorem 11.14 with
Lemma 11.11.

**Setting.** `K = ℚ(x, y)` is a number field, `X = x/(1 - x)`, `Y = y/(1 - y)`. The canonical data
are `h = M/N` with `M = 7ˢ M₀`, `s ≥ 1`, `7 ∤ M₀ N`, `τ ∈ ℤ₇`, rational shifts `B, C` and a
rational scalar `r`. In `K` assume

* the principal-branch relation `(-X)ᴺ = yᴹ`;
* `D = (1 + X)(τ + Y) - h² ≠ 0` and `λ₁(1, -h, τ; B, C; X, Y) = r`;

and, at every embedding `σ : K → ℚ̄₇` with `‖1 + σX‖ < 1`, the valuation relation
`‖1 - σy‖ᴺ = ‖1 + σX‖ᴹ`, that is `N w = M u` (from the proposition on canonical units, a
hypothesis here).

**Statement (`nonunit_embeddings_le_two`).** At most two embeddings `σ : K → ℚ̄₇` have
`‖1 + σX‖ < 1`. A place `𝔓 | 7` of `K` accounts for `e_𝔓 f_𝔓` such embeddings, so this is the
bound `n_N ≤ 2` on the total local degree of the nonunit places.

**Proof.** Send `σ` to `v = σ(1 - y) ∈ ℂ₇`. Theorem 11.14 (`seven_mul_norm_pow_six_lt`) gives
`7‖v‖⁶ < 1`, and the other hypotheses of `Lemma11.nonunit_card_le_two` are the images of the
equations in `K` (`map_lam`, `map_hessDet`). So at most two values `v` occur. Two embeddings with
the same `v` agree on `y`, then on `X` (the `N`-th root of `yᴹ` near `-1` is unique,
`eq_of_pow_eq_pow`), then on `x = X/(1 + X)`, so they are equal (`embedding_ext`).
-/

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Depth11 NahmDR.Shift11
  NahmDR.Chart1 NahmDR.Lemma11 NahmDR.Thm1114

namespace NahmDR.Ncap

theorem exists_rpow7 {a : ℝ} (ha : 0 < a) : ∃ t : ℝ, a = (7 : ℝ) ^ (-t) :=
  ⟨-Real.logb 7 a, by rw [neg_neg, Real.rpow_logb (by norm_num) (by norm_num) ha]⟩

theorem map_hessDet {F L : Type*} [Field F] [Field L] (φ : F →+* L) (a b d X Y : F) :
    φ (hessDet a b d X Y) = hessDet (φ a) (φ b) (φ d) (φ X) (φ Y) := by
  simp only [hessDet, map_sub, map_mul, map_add, map_pow]

variable {K : Type*} [Field K] [CharZero K]

/-- An embedding `K → ℚ̄₇`, followed by `ℚ̄₇ → ℂ₇`. -/
noncomputable def emb (σ : K →ₐ[ℚ] PadicAlgCl 7) : K →+* C7 := ιA.comp σ.toRingHom

theorem emb_apply (σ : K →ₐ[ℚ] PadicAlgCl 7) (a : K) : emb σ a = ιA (σ a) := rfl

variable [FiniteDimensional ℚ K]

/-- **The total nonunit contribution is at most two.** -/
theorem nonunit_embeddings_le_two {s M0 N M : ℕ} (hs : 1 ≤ s) (hM0 : Nat.Coprime 7 M0)
    (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hq τq Bq Cq rq : ℚ) (h τ : ℤ_[7])
    (hh : (h : ℚ_[7]) = (hq : ℚ_[7])) (hτ : (τ : ℚ_[7]) = (τq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * h = M) {x y X : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hx1 : x ≠ 1) (hX : X = x / (1 - x)) (hy1 : y ≠ 1) (hbr : (-X) ^ N = y ^ M)
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hrel : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖1 + ιA (σ X)‖ < 1 →
      ‖1 - ιA (σ y)‖ ^ N = ‖1 + ιA (σ X)‖ ^ M) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1).card ≤ 2 := by
  classical
  -- facts in `K`
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : X * (1 - x) = x := by
    rw [hX]
    exact div_mul_cancel₀ x h1x
  have h1X : (1 : K) + X ≠ 0 := by
    intro h0
    have e : (1 + X) * (1 - x) = 1 := by linear_combination hXx
    rw [h0, zero_mul] at e
    exact zero_ne_one e
  -- the parameters in `ℂ₇`
  have hιh : ιC h = (hq : C7) := by
    show ιQ (h : ℚ_[7]) = _
    rw [hh, map_ratCast]
  have hιτ : ιC τ = (τq : C7) := by
    show ιQ (τ : ℚ_[7]) = _
    rw [hτ, map_ratCast]
  have hnh := norm_h_eq hM0 hN hM hNM
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hhlt : ‖h‖ < 1 := by
    rw [← norm_ιC, hnh]
    exact rpow7_lt_one hs'
  have hh0 : h ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero] at hnh
    linarith [rpow7_pos (-(s : ℝ))]
  have hM0' : M0 ≠ 0 := by
    rintro rfl
    exact absurd hM0 (by decide)
  have hMne : M ≠ 0 := by
    rw [hM]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hM0'
  have hNn : ‖(N : C7)‖ = 1 := C7.norm_natCast_eq_one hN
  -- facts at one embedding
  have hbrσ : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, (-emb σ X) ^ N = (emb σ y) ^ M := fun σ => by
    rw [← map_neg (emb σ), ← map_pow (emb σ), ← map_pow (emb σ), hbr]
  have h1Xσ : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, 1 + emb σ X ≠ 0 := fun σ => by
    rw [← map_one (emb σ), ← map_add (emb σ)]
    exact (map_ne_zero (emb σ)).mpr h1X
  have hv1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, 1 - emb σ (1 - y) = emb σ y := fun σ => by
    rw [map_sub (emb σ), map_one (emb σ)]
    ring
  -- distinct embeddings give distinct `v`
  have hf : ∀ σ σ' : K →ₐ[ℚ] PadicAlgCl 7, ‖1 + ιA (σ X)‖ < 1 → ‖1 + ιA (σ' X)‖ < 1 →
      emb σ (1 - y) = emb σ' (1 - y) → σ = σ' := by
    intro σ σ' hσ hσ' hfeq
    have hy' : emb σ y = emb σ' y := by
      rw [← hv1 σ, ← hv1 σ', hfeq]
    have hu1 : ‖-emb σ X - 1‖ < 1 := by
      rw [show -emb σ X - 1 = -(1 + emb σ X) by ring, norm_neg]
      exact hσ
    have hu2 : ‖-emb σ' X - 1‖ < 1 := by
      rw [show -emb σ' X - 1 = -(1 + emb σ' X) by ring, norm_neg]
      exact hσ'
    have hpow : (-emb σ X) ^ N = (-emb σ' X) ^ N := by rw [hbrσ σ, hbrσ σ', hy']
    have hX' : emb σ X = emb σ' X := neg_injective (eq_of_pow_eq_pow hNn hu1 hu2 hpow)
    have k : ∀ ρ : K →ₐ[ℚ] PadicAlgCl 7, emb ρ x * (1 + emb ρ X) = emb ρ X := fun ρ => by
      have e := congrArg (emb ρ) hXx
      rw [map_mul (emb ρ), map_sub (emb ρ), map_one (emb ρ)] at e
      linear_combination (-1 : C7) * e
    have hx' : emb σ x = emb σ' x := by
      have k1 := k σ
      have k2 := k σ'
      rw [hX'] at k1
      exact mul_right_cancel₀ (h1Xσ σ') (k1.trans k2.symm)
    exact embedding_ext hgen hx' hy'
  -- the set of values `v`
  obtain ⟨S, hSdef⟩ : ∃ S : Finset C7, S = (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 =>
      ‖1 + ιA (σ X)‖ < 1).image fun σ => emb σ (1 - y) := ⟨_, rfl⟩
  have hmem : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖1 + ιA (σ X)‖ < 1 → emb σ (1 - y) ∈ S := by
    intro σ hσ
    rw [hSdef]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩)
  have hcard := card_filter_le (P := fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1)
    (fun σ => emb σ (1 - y)) hf S hmem
  refine hcard.trans (nonunit_card_le_two h τ hhlt hh0 hN hNM (Bq : ℚ_[7]) (Cq : ℚ_[7])
    (rq : ℚ_[7]) S ?_)
  -- each value satisfies the hypotheses of Lemma 11.11
  intro v hv
  rw [hSdef] at hv
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hv
  have hP : ‖1 + emb σ X‖ < 1 := (Finset.mem_filter.mp hσ).2
  have hv0 : emb σ (1 - y) ≠ 0 := (map_ne_zero (emb σ)).mpr h1y
  have hY : (1 - emb σ (1 - y)) / emb σ (1 - y) = emb σ (y / (1 - y)) := by
    rw [hv1 σ, map_div₀ (emb σ)]
  have hdetσ : hessDet 1 (-ιC h) (ιC τ) (emb σ X)
      ((1 - emb σ (1 - y)) / emb σ (1 - y)) ≠ 0 := by
    rw [hY, hιh, hιτ]
    have e := (map_ne_zero (emb σ)).mpr hdet
    rwa [map_hessDet (emb σ), map_one (emb σ), map_neg (emb σ), map_ratCast (emb σ),
      map_ratCast (emb σ)] at e
  have hlamσ : lam 1 (-ιC h) (ιC τ) (ιQ (Bq : ℚ_[7])) (ιQ (Cq : ℚ_[7])) (emb σ X)
      ((1 - emb σ (1 - y)) / emb σ (1 - y)) 1 = ιQ (rq : ℚ_[7]) := by
    rw [hY, hιh, hιτ, map_ratCast ιQ, map_ratCast ιQ, map_ratCast ιQ]
    have e := congrArg (emb σ) hlam
    rwa [map_lam (emb σ), map_one (emb σ), map_neg (emb σ), map_ratCast (emb σ),
      map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ)] at e
  have hbrv : (-emb σ X) ^ N = (1 - emb σ (1 - y)) ^ M := by
    rw [hv1 σ]
    exact hbrσ σ
  -- the valuations `w = v(v)`, `u = v(1 + X)` and Theorem 11.14
  obtain ⟨w, hw⟩ := exists_rpow7 (norm_pos_iff.mpr hv0)
  obtain ⟨u, hu⟩ := exists_rpow7 (norm_pos_iff.mpr (h1Xσ σ))
  have hrelσ : ‖emb σ (1 - y)‖ ^ N = ‖1 + emb σ X‖ ^ M := by
    have e : ‖1 - emb σ y‖ ^ N = ‖1 + emb σ X‖ ^ M := hrel σ hP
    rw [map_sub (emb σ), map_one (emb σ)]
    exact e
  have hNw : (N : ℝ) * w = M * u := by
    have e := hrelσ
    rw [hw, hu, rpow7_npow, rpow7_npow] at e
    have := rpow7_inj e
    linarith
  have hvlt : ‖emb σ (1 - y)‖ < 1 := by
    by_contra hge
    push_neg at hge
    have h1 : 1 ≤ ‖emb σ (1 - y)‖ ^ N := one_le_pow₀ hge
    have h2 : ‖1 + emb σ X‖ ^ M < 1 := pow_lt_one₀ (norm_nonneg _) hP hMne
    linarith
  have hw0 : 0 < w := by
    by_contra hw'
    push_neg at hw'
    have h1 : (1 : ℝ) ≤ 7 ^ (-w) := Real.one_le_rpow (by norm_num) (by linarith)
    rw [hw] at hvlt
    linarith
  have h7 := seven_mul_norm_pow_six_lt hs hM0 hN hM h τ hNM (Bq : ℚ_[7]) (Cq : ℚ_[7])
    (rq : ℚ_[7]) hv0 hw hu hw0 hP hbrv hNw hdetσ hlamσ
  exact ⟨hv0, h7, emb σ X, hP, hbrv, hdetσ, hlamσ⟩

end NahmDR.Ncap
