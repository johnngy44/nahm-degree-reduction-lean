import NahmDR.Gauss7

/-!
# Series on the rescaled nonunit disc (part 2 of Lemma 11.11)

After rescaling the disc `v(v) ≥ ρ` to `‖t‖ ≤ 1` by `v = c t`, the factors `U`, `L`, `D₀` of the first
coefficient become power series over the closed unit disc `O7` of `ℂ₇` whose non-constant
coefficients have norm `< 1`. This file gives the bookkeeping for such series and the form of
Strassmann's theorem used in Lemma 11.11.

* `smallIdeal`: the series all of whose coefficients have norm `< 1`, an ideal of `O7⟦X⟧`. A series
  congruent to a constant modulo it has "small non-constant part"; sums and products of such series
  are again of this form because the quotient map is a ring homomorphism.
* `evO`: evaluation at a point of the open unit disc, a ring homomorphism `O7⟦X⟧ → O7`, equal to
  the sum of the series (`coe_evO_eq_ev`).
* `Useries`: `U(c t)` over `O7` when `7‖c‖⁶ < 1`; `Useries − 1 ∈ smallIdeal`
  (`Useries_sub_one_mem`), and its value at `t` is `U(c t)` (`coe_evO_Useries`).
* `card_zeros_le_of_principal`: if the coefficients are `pₙ + eₙ`, where `p` vanishes beyond `d`,
  `‖eₙ‖ < M` for all `n` and `M = maxₙ ‖pₙ‖`, then there are at most `d` zeros with `‖t‖ ≤ 1`.
  In Lemma 11.11, `d = 2` and the principal terms are `F_B`, `−r h v`, `h C² v² / 2`.
-/

open PowerSeries

namespace NahmDR.Gauss7

open NahmDR.Strassmann NahmDR.Branch7

/-! ## Series with small coefficients -/

/-- Power series over `O7` all of whose coefficients have norm `< 1`. -/
noncomputable def smallIdeal : Ideal (PowerSeries O7) where
  carrier := {g | ∀ n, ‖((coeff n g : O7) : C7)‖ < 1}
  add_mem' {f g} hf hg n := by
    have h1 : ‖((coeff n f : O7) : C7)‖ < 1 := hf n
    have h2 : ‖((coeff n g : O7) : C7)‖ < 1 := hg n
    show ‖((coeff n (f + g) : O7) : C7)‖ < 1
    rw [map_add, AddMemClass.coe_add]
    exact (C7.isNonarchimedean _ _).trans_lt (max_lt h1 h2)
  zero_mem' n := by
    show ‖((coeff n (0 : PowerSeries O7) : O7) : C7)‖ < 1
    simp
  smul_mem' c {g} hg n := by
    show ‖((coeff n (c * g) : O7) : C7)‖ < 1
    have e : ((coeff n (c * g) : O7) : C7) =
        ∑ p ∈ Finset.antidiagonal n, ((coeff p.1 c : O7) : C7) * ((coeff p.2 g : O7) : C7) := by
      rw [coeff_mul]
      exact (map_sum O7.subtype _ _).trans (Finset.sum_congr rfl fun p _ => map_mul O7.subtype _ _)
    obtain ⟨p, -, hle⟩ := IsUltrametricDist.exists_norm_finset_sum_le_of_nonempty
      (⟨(0, n), by simp⟩ : (Finset.antidiagonal n).Nonempty)
      (fun p : ℕ × ℕ => ((coeff p.1 c : O7) : C7) * ((coeff p.2 g : O7) : C7))
    rw [e]
    refine hle.trans_lt ?_
    show ‖((coeff p.1 c : O7) : C7) * ((coeff p.2 g : O7) : C7)‖ < 1
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (mem_O7.mp (coeff p.1 c).2) (norm_nonneg _) (hg p.2)

theorem mem_smallIdeal {g : PowerSeries O7} :
    g ∈ smallIdeal ↔ ∀ n, ‖((coeff n g : O7) : C7)‖ < 1 := Iff.rfl

theorem C_mem_smallIdeal {a : O7} (ha : ‖(a : C7)‖ < 1) : C a ∈ smallIdeal := by
  rw [mem_smallIdeal]
  intro n
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

/-! ## Evaluation on the open unit disc -/

/-- Evaluation of a series over `O7` at a point of the open unit disc, as a ring map. -/
noncomputable def evO (t : O7) (ht : ‖(t : C7)‖ < 1) : PowerSeries O7 →+* O7 :=
  PowerSeries.eval₂Hom (φ := RingHom.id O7) continuous_id (hasEval_O7 ht)

/-- The value of a series over `O7` is the sum of its terms. -/
theorem coe_evO_eq_ev (f : PowerSeries O7) {t : O7} (ht : ‖(t : C7)‖ < 1) :
    ((evO t ht f : O7) : C7) = StrassmannC.ev (fun n => ((coeff n f : O7) : C7)) (t : C7) := by
  have hs := PowerSeries.hasSum_eval₂ (φ := RingHom.id O7) continuous_id (hasEval_O7 ht) f
  have hf : (fun n => ((coeff n f : O7) : C7) * (t : C7) ^ n) =
      ⇑O7.subtype ∘ fun d => (RingHom.id O7) (coeff d f) * t ^ d := by
    funext n
    simp only [Function.comp_apply, map_mul, map_pow, RingHom.id_apply]
    rfl
  have h2 : HasSum (fun n => ((coeff n f : O7) : C7) * (t : C7) ^ n)
      ((PowerSeries.eval₂ (RingHom.id O7) t f : O7) : C7) := by
    rw [hf]
    exact hs.map O7.subtype continuous_subtype_val
  rw [evO, PowerSeries.coe_eval₂Hom]
  exact h2.tsum_eq.symm

/-! ## The series `U(c t)` -/

/-- `U(c t)` as a series over `O7`, for a disc with `7‖c‖⁶ < 1`. -/
noncomputable def Useries (h : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) : PowerSeries O7 :=
  PowerSeries.mk fun n => ⟨ιQ (uCoeff h n) * c ^ n, by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact mem_O7.mpr (by simp [uCoeff_zero])
    · exact mem_O7.mpr (norm_uCoeff_mul_lt h hc (by omega)).le⟩

/-- `U(c t) − 1` has small coefficients. -/
theorem Useries_sub_one_mem (h : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) :
    Useries h hc - 1 ∈ smallIdeal := by
  rw [mem_smallIdeal]
  intro n
  rw [map_sub, AddSubgroupClass.coe_sub, Useries, coeff_mk, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [uCoeff_zero]
  · rw [if_neg (show n ≠ 0 by omega), ZeroMemClass.coe_zero, sub_zero]
    exact norm_uCoeff_mul_lt h hc (by omega)

/-- The value of `Useries` at `t` is `U(c t)`. -/
theorem coe_evO_Useries (h : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) {t : O7}
    (ht : ‖(t : C7)‖ < 1) :
    ((evO t ht (Useries h hc) : O7) : C7) =
      StrassmannC.ev (fun n => ιQ (uCoeff h n)) (c * (t : C7)) := by
  rw [coe_evO_eq_ev _ ht, StrassmannC.ev, StrassmannC.ev]
  refine tsum_congr fun n => ?_
  rw [Useries, coeff_mk]
  show ιQ (uCoeff h n) * c ^ n * (t : C7) ^ n = ιQ (uCoeff h n) * (c * (t : C7)) ^ n
  ring

/-! ## Strassmann with principal terms -/

/-- **Principal terms.** If the coefficients are `pₙ + eₙ`, where `p` vanishes beyond `d`,
`‖eₙ‖ < M` for every `n` and the largest `‖pₙ‖` is `M`, then `∑ aₙ tⁿ` has at most `d` zeros with
`‖t‖ ≤ 1`. -/
theorem card_zeros_le_of_principal {a p e : ℕ → C7} (hape : ∀ n, a n = p n + e n) (d : ℕ)
    (hp : ∀ n, d < n → p n = 0) {M : ℝ} (hM : ∃ n ≤ d, ‖p n‖ = M) (hpM : ∀ n, ‖p n‖ ≤ M)
    (he : ∀ n, ‖e n‖ < M) (ha : StrassmannC.Null a) (S : Finset C7)
    (hS : ∀ x ∈ S, ‖x‖ ≤ 1 ∧ StrassmannC.ev a x = 0) : S.card ≤ d := by
  classical
  obtain ⟨m, hm, hpm⟩ := hM
  have hN : ‖p (Nat.findGreatest (fun n => ‖p n‖ = M) d)‖ = M :=
    Nat.findGreatest_spec (P := fun n => ‖p n‖ = M) hm hpm
  have hNd : Nat.findGreatest (fun n => ‖p n‖ = M) d ≤ d := Nat.findGreatest_le d
  have haN : ‖a (Nat.findGreatest (fun n => ‖p n‖ = M) d)‖ = M := by
    have hne : ‖p (Nat.findGreatest (fun n => ‖p n‖ = M) d)‖ ≠
        ‖e (Nat.findGreatest (fun n => ‖p n‖ = M) d)‖ := by
      rw [hN]; exact (he _).ne'
    rw [hape, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, hN, max_eq_left (he _).le]
  refine (StrassmannC.card_zeros_le (Nat.findGreatest (fun n => ‖p n‖ = M) d) a ha (fun n => ?_)
    (fun n hn => ?_) S hS).trans hNd
  · rw [haN, hape]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hpM n) (he n).le)
  · rw [haN, hape]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (he n))
    rcases le_or_gt n d with hnd | hnd
    · exact lt_of_le_of_ne (hpM n) (Nat.findGreatest_is_greatest hn hnd)
    · rw [hp n hnd, norm_zero]
      exact (norm_nonneg _).trans_lt (he n)

end NahmDR.Gauss7
