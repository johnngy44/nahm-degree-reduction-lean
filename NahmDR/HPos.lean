import NahmDR.NUInt
import NahmDR.TPlace

/-!
# Theorem (i) when `v₇(h) > 0`, given the unit-place cap

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Theorem 2.2 (i)
in the case `v₇(h) > 0`: `[K : ℚ] ≤ 2`.

**The three kinds of place** (`place_trichotomy`). By `Units7.norm_rel_of_eqs`, at every
embedding `σ` we have `‖y‖ = 1`, `‖x‖ ≥ 1` and `‖1 - y‖ᴺ ‖1 - x‖ᴹ = 1`. Either
`‖1 + X‖ < 1` (a nonunit place, `N`), or all four letters `x, 1 - x, y, 1 - y` are units and
then `‖D‖ ≤ 1`; then `‖D‖ < 1` (a `T` place) or `‖D‖ = 1` (a `U` place).

**The count** (`finrank_le_two_of_ucap`).
* If there is a `T` place, there is no `N` place (`TPlace.no_nonunit_of_tplace`) and no `U`
  place (`TPlace.no_unit_of_tplace`), so all places are `T` and there are at most two
  (`TPlace.t_embeddings_le_two`).
* Otherwise, if there is a `U` place, there is no `N` place: by
  `UPlace.no_nonunit_of_unit_place` when a shift has a pole, and by
  `NUInt.no_nonunit_of_unit_place_int` when both shifts are integral. So all places are `U`,
  and the hypothesis `hUcap` (at most two `U` places) gives the bound.
* Otherwise all places are `N`, and there are at most two
  (`Units7.nonunit_embeddings_le_two'`).

The hypothesis `hUcap` is what remains of Proposition `canx:up:prop:unitpart` of the paper
(which proves at most one `U` place); it is not yet formalized.
-/

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Depth11 NahmDR.Shift11
  NahmDR.Chart1 NahmDR.Thm1114 NahmDR.Ncap NahmDR.Units7 NahmDR.Excl7

namespace NahmDR.HPos

variable {K : Type*} [Field K] [CharZero K]

/-- **Every place is `N`, `T` or `U`.** -/
theorem place_trichotomy {N M d : ℕ} {n : ℤ} (hN0 : 0 < N) (hMpos : 0 < M) (hd : 0 < d)
    (hτ1 : n ≠ d) (hτh : n * N ^ 2 ≠ M ^ 2 * d) {hq τq : ℚ} (hh' : ‖(hq : C7)‖ < 1)
    (hτ' : ‖(τq : C7)‖ ≤ 1) {x y X : K} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (σ : K →ₐ[ℚ] PadicAlgCl 7) :
    ‖1 + ιA (σ X)‖ < 1 ∨
      (‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
        ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ ≤ 1) := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hXx : X * (1 - x) = x := by
    rw [hX]
    exact div_mul_cancel₀ x h1x
  have h1X1 : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have E1σ : (1 - emb σ x) ^ (2 * N) * emb σ y ^ (2 * M) = emb σ x ^ (2 * N) := by
    have e := congrArg (emb σ) E1
    simpa only [map_mul, map_pow, map_sub, map_one] using e
  have E2σ : (1 - emb σ y) ^ (2 * N * d) * emb σ x ^ (2 * M * d) =
      emb σ y ^ (2 * n * N) := by
    have e := congrArg (emb σ) E2
    simpa only [map_mul, map_pow, map_sub, map_one, map_zpow₀] using e
  obtain ⟨hb, hr, ha⟩ := norm_rel_of_eqs hN0 hMpos hd hτ1 hτh
    ((map_ne_zero (emb σ)).mpr hx0) ((map_ne_zero (emb σ)).mpr hy0)
    (fun h1 => hx1 ((emb σ).injective (by rw [h1, map_one])))
    (fun h1 => hy1 ((emb σ).injective (by rw [h1, map_one]))) E1σ E2σ
  have htc : ‖1 + emb σ X‖ * ‖1 - emb σ x‖ = 1 := by
    rw [← norm_mul]
    have e := congrArg (emb σ) h1X1
    simp only [map_mul, map_add, map_sub, map_one] at e
    rw [e, norm_one]
  by_cases hlt : ‖1 + emb σ X‖ < 1
  · exact Or.inl hlt
  right
  have hge : 1 ≤ ‖1 + emb σ X‖ := not_lt.mp hlt
  -- `‖1 - x‖ ≤ 1` and `‖1 - y‖ ≤ 1`, so both are `1`
  have h1a : ‖1 - emb σ x‖ ≤ 1 := by
    by_contra hc
    have hc' : 1 < ‖1 - emb σ x‖ := not_le.mp hc
    have hm := mul_le_mul_of_nonneg_right hge (norm_nonneg (1 - emb σ x))
    rw [htc, one_mul] at hm
    linarith
  have h1b : ‖1 - emb σ y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact ultra_add_le (le_of_eq norm_one) (by rw [norm_neg, hb])
  have hpa : ‖1 - emb σ x‖ = 1 := by
    by_contra hne
    have hlt' : ‖1 - emb σ x‖ < 1 := lt_of_le_of_ne h1a hne
    have p1 : ‖1 - emb σ x‖ ^ M < 1 := pow_lt_one₀ (norm_nonneg _) hlt' hMpos.ne'
    have p2 : ‖1 - emb σ y‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg _) h1b
    have hp : ‖1 - emb σ y‖ ^ N * ‖1 - emb σ x‖ ^ M < 1 :=
      calc ‖1 - emb σ y‖ ^ N * ‖1 - emb σ x‖ ^ M ≤ 1 * ‖1 - emb σ x‖ ^ M :=
            mul_le_mul_of_nonneg_right p2 (by positivity)
        _ < 1 := by rw [one_mul]; exact p1
    rw [hr] at hp
    exact lt_irrefl _ hp
  have hpb : ‖1 - emb σ y‖ = 1 := by
    by_contra hne
    have hlt' : ‖1 - emb σ y‖ < 1 := lt_of_le_of_ne h1b hne
    have p1 : ‖1 - emb σ y‖ ^ N < 1 := pow_lt_one₀ (norm_nonneg _) hlt' hN0.ne'
    have hp : ‖1 - emb σ y‖ ^ N * ‖1 - emb σ x‖ ^ M < 1 := by
      rw [hpa, one_pow, mul_one]
      exact p1
    rw [hr] at hp
    exact lt_irrefl _ hp
  have hxa : ‖emb σ x‖ = 1 := by
    refine le_antisymm ?_ ha
    have e : emb σ x = 1 + -(1 - emb σ x) := by ring
    rw [e]
    exact ultra_add_le (le_of_eq norm_one) (by rw [norm_neg, hpa])
  have h1X : ‖1 + emb σ X‖ = 1 := by
    rw [hpa, mul_one] at htc
    exact htc
  have nY : ‖emb σ (y / (1 - y))‖ = 1 := by
    rw [map_div₀, map_sub, map_one, norm_div, hb, hpb, div_one]
  -- `‖D‖ ≤ 1`
  have hDσ : emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y))) =
      hessDet 1 (-(hq : C7)) (τq : C7) (emb σ X) (emb σ (y / (1 - y))) := by
    rw [map_hessDet (emb σ), map_one (emb σ), map_neg (emb σ), map_ratCast (emb σ),
      map_ratCast (emb σ)]
  have eD : hessDet 1 (-(hq : C7)) (τq : C7) (emb σ X) (emb σ (y / (1 - y))) =
      (1 + emb σ X) * ((τq : C7) + emb σ (y / (1 - y))) + -((hq : C7) ^ 2) := by
    rw [hessDet]
    ring
  have hD : ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ ≤ 1 := by
    rw [hDσ, eD]
    refine ultra_add_le ?_ ?_
    · rw [norm_mul]
      exact mul_le_one₀ h1X.le (norm_nonneg _) (ultra_add_le hτ' nY.le)
    · rw [norm_neg, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hh'.le
  refine ⟨hxa, ?_, hb, ?_, hD⟩
  · rw [map_sub, map_one]
    exact hpa
  · rw [map_sub, map_one]
    exact hpb

variable [FiniteDimensional ℚ K]

/-- **Theorem (i) for `v₇(h) > 0`: `[K : ℚ] ≤ 2`**, given that there are at most two `U`
places (`hUcap`). -/
theorem finrank_le_two_of_ucap {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s)
    (hM0 : Nat.Coprime 7 M0) (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hd : 0 < d)
    (hd7 : Nat.Coprime 7 d) (hτ1 : n ≠ d) (hτh : n * N ^ 2 ≠ M ^ 2 * d)
    (hq τq Bq Cq rq : ℚ) (hτq : τq = n / d)
    (h τ : ℤ_[7]) (hh : (h : ℚ_[7]) = (hq : ℚ_[7])) (hτ : (τ : ℚ_[7]) = (τq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * h = M) {x y X : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam1 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hlam3 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 3 = 0)
    (hUcap : (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖emb σ x‖ = 1 ∧
      ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
      ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1).card ≤ 2) :
    Module.finrank ℚ K ≤ 2 := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hN (by decide))
  have hM0' : 0 < M0 := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hM0 (by decide))
  have hMpos : 0 < M := by
    rw [hM]
    exact mul_pos (pow_pos (by norm_num) s) hM0'
  have hh' : ‖(hq : C7)‖ < 1 := TPlace.norm_hq_lt hs hM0 hN hM hh hNM
  have hιτ : ιC τ = (τq : C7) := by
    show ιQ (τ : ℚ_[7]) = _
    rw [hτ, map_ratCast]
  have hτ' : ‖(τq : C7)‖ ≤ 1 := by
    rw [← hιτ, norm_ιC]
    exact PadicInt.norm_le_one τ
  have tri := fun σ => place_trichotomy hN0 hMpos hd hτ1 hτh hh' hτ' hx0 hy0 hx1 hy1 hX E1 E2 σ
  rw [← card_embeddings, ← Finset.card_univ]
  by_cases hT : ∃ σT : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σT x‖ = 1 ∧ ‖emb σT (1 - x)‖ = 1 ∧
      ‖emb σT y‖ = 1 ∧ ‖emb σT (1 - y)‖ = 1 ∧
      ‖emb σT (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ < 1
  · -- all places are `T`
    obtain ⟨σT, hTx, hT1x, hTy, hT1y, hTD⟩ := hT
    refine le_trans (Finset.card_le_card ?_)
      (TPlace.t_embeddings_le_two hs hM0 hN hM hd hd7 hq τq Bq Cq rq hτq h hh hNM hgen hy0 hx1
        hy1 hX E1 E2 hdet hlam1 hlam2 hlam3)
    intro σ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases tri σ with hNσ | ⟨h1, h2, h3, h4, h5⟩
    · exact absurd hNσ (TPlace.no_nonunit_of_tplace hs hM0 hN hM hd hτ1 hτh hq τq Bq Cq rq h τ
        hh hτ hNM hx0 hy0 hx1 hy1 hX E1 E2 hdet hlam1 hlam2 hlam3 σT hTx hT1x hTy hT1y hTD σ)
    · refine ⟨h1, h2, h3, h4, lt_of_le_of_ne h5 fun hU => ?_⟩
      exact TPlace.no_unit_of_tplace hs hM0 hN hM hq τq Bq Cq rq h hh hNM hy0 hx1 hy1 hX E1 E2
        hdet hlam1 hlam2 hlam3 σT hTx hT1x hTy hT1y hTD σ h1 h3 h2 h4 hU
  by_cases hU : ∃ σU : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σU x‖ = 1 ∧ ‖emb σU (1 - x)‖ = 1 ∧
      ‖emb σU y‖ = 1 ∧ ‖emb σU (1 - y)‖ = 1 ∧
      ‖emb σU (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1
  · -- all places are `U`
    obtain ⟨σU, hUx, hU1x, hUy, hU1y, hUD⟩ := hU
    refine le_trans (Finset.card_le_card ?_) hUcap
    intro σ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases tri σ with hNσ | ⟨h1, h2, h3, h4, h5⟩
    · exfalso
      rcases le_or_gt (max ‖(Bq : ℚ_[7])‖ ‖(Cq : ℚ_[7])‖) 1 with hk | hk
      · exact NUInt.no_nonunit_of_unit_place_int hs hM0 hN hM hd hτ1 hτh hq τq Bq Cq rq h τ hh
          hτ hNM hx0 hy0 hx1 hy1 hX E1 E2 hdet hlam1 ((le_max_left _ _).trans hk)
          ((le_max_right _ _).trans hk) σU hUx hUy hU1x hU1y hUD σ hNσ
      · exact UPlace.no_nonunit_of_unit_place hs hM0 hN hM hd hτ1 hτh hq τq Bq Cq rq h τ hh hτ
          hNM hx0 hy0 hx1 hy1 hX E1 E2 hdet hlam1 hlam2 hk σU hUx hUy hU1x hU1y hUD σ hNσ
    · exact ⟨h1, h2, h3, h4, le_antisymm h5 (not_lt.mp fun hlt => hT ⟨σ, h1, h2, h3, h4, hlt⟩)⟩
  · -- all places are `N`
    refine le_trans (Finset.card_le_card ?_)
      (nonunit_embeddings_le_two' hs hM0 hN hM hd hτ1 hτh hq τq Bq Cq rq hτq h τ hh hτ hNM hgen
        hx0 hy0 hx1 hy1 hX E1 E2 hdet hlam1)
    intro σ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases tri σ with hNσ | ⟨h1, h2, h3, h4, h5⟩
    · exact hNσ
    · exfalso
      rcases lt_or_eq_of_le h5 with hlt | heq
      · exact hT ⟨σ, h1, h2, h3, h4, hlt⟩
      · exact hU ⟨σ, h1, h2, h3, h4, heq⟩

end NahmDR.HPos
