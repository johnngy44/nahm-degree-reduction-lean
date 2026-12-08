import NahmDR.EntryCanB
import NahmDR.RowNegI
import NahmDR.RowNegT2

/-!
# Entry (Section 19.2): a canonical datum with `v₇(h) < 0`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 19.2,
rows `E1b.neg->n.*` of Table 6. For the canonical matrix `(1, -h; -h, τ)` with `h = M/N`,
`N = 7ˢ N₀`, `s ≥ 1`, the reciprocal datum has `h* = 1/h` and
`τ* = 1 + (1 - τ)/h² = T/(M² d)`, `T = N² d + M² d - n N²`. Write `d = 7ᵗ d₀`.

* `7ᵗ ∣ T` (`τ*` integral): rows `E1b.neg->n.int` (`RowNeg.finrank_le_four_neg_int`) and
  `E1b.neg->n.pole` (`RowNeg.finrank_le_two_neg_pole`), according to the reciprocal shifts.
* otherwise (`τ*` has a pole): rows `E1b.neg->n.tpole` (`RowNeg.finrank_le_four_neg_tpole'`),
  with `T = 7ʷ nₛ`, `w < t`, and the inverse shift variables of the reciprocal datum.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NahmDR.Entry

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap

/-- `7` does not divide `M² d₀`. -/
theorem not_dvd_sq_mul {M d0 : ℕ} (hM7 : ¬ 7 ∣ M) (hd07 : ¬ 7 ∣ d0) : ¬ 7 ∣ M ^ 2 * d0 := by
  intro h7
  rcases (Nat.Prime.dvd_mul Nat.prime_seven).mp h7 with h1 | h1
  · rw [pow_two] at h1
    rcases (Nat.Prime.dvd_mul Nat.prime_seven).mp h1 with h2 | h2
    · exact hM7 h2
    · exact hM7 h2
  · exact hd07 h1

/-- A nonzero integer is `7ʷ nₛ` with `nₛ` prime to `7`. -/
theorem int_seven_part {T : ℤ} (hT0 : T ≠ 0) :
    ∃ (w k : ℕ) (ns : ℤ), ¬ 7 ∣ k ∧ T.natAbs = 7 ^ w * k ∧ ns * 7 ^ w = T ∧ ¬ 7 ∣ ns.natAbs := by
  have hT0n : T.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hT0
  obtain ⟨w, k, hk7, hkw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hT0n 7 (by norm_num)
  have hdw : ((7 ^ w : ℕ) : ℤ) ∣ T := Int.ofNat_dvd_left.mpr ⟨k, hkw⟩
  obtain ⟨ns, hns0⟩ := hdw
  have hnsT : ns * 7 ^ w = T := by
    rw [hns0]
    push_cast
    ring
  refine ⟨w, k, ns, hk7, hkw, hnsT, ?_⟩
  intro h7
  have h7z : ((7 : ℕ) : ℤ) ∣ ns := Int.ofNat_dvd_left.mpr h7
  obtain ⟨c, hc⟩ := h7z
  have h2 : ((7 ^ (w + 1) : ℕ) : ℤ) ∣ T := by
    refine ⟨c, ?_⟩
    rw [hns0, hc]
    push_cast
    ring
  have h3 : 7 ^ (w + 1) ∣ T.natAbs := Int.ofNat_dvd_left.mp h2
  rw [hkw, pow_succ] at h3
  obtain ⟨c2, hc2⟩ := h3
  have h7w : (7 : ℕ) ^ w ≠ 0 := pow_ne_zero w (by norm_num)
  have hc3 : 7 ^ w * k = 7 ^ w * (7 * c2) := by rw [hc2, mul_assoc]
  have hk : k = 7 * c2 := mul_left_cancel₀ h7w hc3
  exact hk7 ⟨c2, hk⟩

/-- **A canonical datum with `v₇(h) < 0`** has degree at most four. -/
theorem can_Neg {K : Type*} [Field K] [NumberField K] (ρ : K →+* ℝ) {h τ B C r : ℚ}
    {x y : K} (E : EData ρ 1 (-h) τ B C r x y) {M N d : ℕ} {n : ℤ} (hM : 0 < M) (hN : 0 < N)
    (hd : 0 < d) (hhN : h * (N : ℚ) = (M : ℚ)) (hτd : τ * (d : ℚ) = (n : ℚ))
    (hM7 : ¬ 7 ∣ M) (hN7 : 7 ∣ N) (hh1 : h ≠ 1) (hτ1 : τ ≠ 1) (hτh : τ ≠ h ^ 2)
    (hρx : 0 < ρ x ∧ ρ x < 1) (hdeg : Module.finrank ℚ K ≤ 24) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨hMN, hnd, hτh'⟩ := can_facts hN hd hhN hτd hh1 hτ1 hτh
  obtain ⟨E1, E2⟩ := can_eqs E hhN hτd
  obtain ⟨hD, hl1, hl⟩ := can_lam E
  have hl2 := hl 2 (by simp)
  have hl3 := hl 3 (by simp)
  have hl4 := hl 4 (by simp)
  have hl5 := hl 5 (by simp)
  have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hh0 : h ≠ 0 := by
    intro e
    have h1 := hhN
    rw [e, zero_mul] at h1
    exact hMq h1.symm
  have hhq : h = (M : ℚ) / (N : ℚ) := eq_div_of_mul_eq hNq hhN
  have hτq : τ = (n : ℚ) / (d : ℚ) := eq_div_of_mul_eq hdq hτd
  have hinv : h⁻¹ * (M : ℚ) = (N : ℚ) := by
    rw [← hhN, ← mul_assoc, inv_mul_cancel₀ hh0, one_mul]
  -- `N = 7ˢ N₀`, `d = 7ᵗ d₀`
  obtain ⟨s, N0, hN0, hNs⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' 7 (by norm_num)
  have hs : 1 ≤ s := by
    by_contra hn
    have hs0 : s = 0 := by omega
    have h1 := hNs
    rw [hs0, pow_zero, one_mul] at h1
    rw [h1] at hN7
    exact hN0 hN7
  obtain ⟨t, d0, hd07, hdt⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' 7 (by norm_num)
  have hd0pos : 0 < d0 := by
    rcases Nat.eq_zero_or_pos d0 with h0 | h0
    · exfalso
      have h1 := hdt
      rw [h0, mul_zero] at h1
      exact hd.ne' h1
    · exact h0
  have cN0 : Nat.Coprime 7 N0 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hN0
  have cM : Nat.Coprime 7 M := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hM7
  have cd0 : Nat.Coprime 7 d0 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hd07
  -- `1/h` in `ℤ₇`
  have nhi : ‖((h⁻¹ : ℚ) : C7)‖ ≤ 1 := le_of_mul_nat hinv hM7
  obtain ⟨hsz, hhs⟩ := exists_zint nhi
  have hMN' : (M : ℤ_[7]) * hsz = (N : ℤ_[7]) := zmul_nat hhs hinv
  obtain ⟨T, hT⟩ : ∃ T : ℤ,
      T = (N : ℤ) ^ 2 * (d : ℤ) + (M : ℤ) ^ 2 * (d : ℤ) - n * (N : ℤ) ^ 2 := ⟨_, rfl⟩
  by_cases hTd : ((7 ^ t : ℕ) : ℤ) ∣ T
  · -- `τ*` is integral
    obtain ⟨ns, hns0⟩ := hTd
    have hnsT : ns * 7 ^ t = T := by
      rw [hns0]
      push_cast
      ring
    have hns : ns * 7 ^ t = (N : ℤ) ^ 2 * (d : ℤ) + (M : ℤ) ^ 2 * (d : ℤ) - n * (N : ℤ) ^ 2 :=
      hnsT.trans hT
    have hnsq : (ns : ℚ) * (7 : ℚ) ^ t =
        (N : ℚ) ^ 2 * (d : ℚ) + (M : ℚ) ^ 2 * (d : ℚ) - (n : ℚ) * (N : ℚ) ^ 2 := by
      exact_mod_cast hns
    have hdP : (d : ℚ) = (7 : ℚ) ^ t * (d0 : ℚ) := by exact_mod_cast hdt
    have hP : ((7 : ℚ) ^ t) ≠ 0 := pow_ne_zero t (by norm_num)
    have eT : Recip.tauS h τ * ((M ^ 2 * d0 : ℕ) : ℚ) = (ns : ℚ) := by
      apply mul_right_cancel₀ hP
      unfold Recip.tauS
      push_cast
      linear_combination ((1 - τ) * (h⁻¹ * (M : ℚ) + (N : ℚ)) * ((7 : ℚ) ^ t * (d0 : ℚ))) * hinv -
        ((N : ℚ) ^ 2) * hτd - ((M : ℚ) ^ 2 + (1 - τ) * (N : ℚ) ^ 2) * hdP - hnsq
    have hτsI : ‖((Recip.tauS h τ : ℚ) : C7)‖ ≤ 1 :=
      le_of_mul_int eT (not_dvd_sq_mul hM7 hd07)
    obtain ⟨τsz, hτs⟩ := exists_zint hτsI
    by_cases hBC : ‖((Recip.BS h B : ℚ) : C7)‖ ≤ 1 ∧ ‖((Recip.CS h τ B C : ℚ) : C7)‖ ≤ 1
    · -- row `E1b.neg->n.int`
      exact RowNeg.finrank_le_four_neg_int hs cN0 cM hNs hN hM hd0pos cd0 hdt hns hnd hτh' h τ B
        C r hhq hτq hsz τsz hhs hτs hMN' (tors_of_real ρ) E.hgen E.hx0 E.hy0 E.hx1 E.hy1 rfl E1
        E2 hD hl1 hl2 hl3 hl4 hl5 (normQ_le hBC.1) (normQ_le hBC.2) ρ
    · -- row `E1b.neg->n.pole`
      have h2 : Module.finrank ℚ K ≤ 2 :=
        RowNeg.finrank_le_two_neg_pole hs cN0 cM hNs hN hM hd0pos cd0 hdt hns hnd hτh' h τ B C r
          hhq hτq hsz τsz hhs hτs hMN' (tors_of_real ρ) E.hgen E.hx0 E.hy0 E.hx1 E.hy1 rfl E1 E2
          hD hl1 hl2 hl3 hl4 (one_lt_maxQ hBC)
      exact le_trans h2 (by norm_num)
  · -- `τ*` has a pole: rows `E1b.neg->n.tpole`
    obtain ⟨gX, gy, i1X, i1y, ix⟩ :=
      can_units hN hM hd E.hx0 E.hy0 E.hx1 E.hy1 E1 E2 hnd hτh'
    have hT0 : T ≠ 0 := by
      intro e
      apply hTd
      rw [e]
      exact dvd_zero _
    obtain ⟨w, k, ns, hk7, hkw, hnsT, hns7⟩ := int_seven_part hT0
    have hns : ns * 7 ^ w = (N : ℤ) ^ 2 * (d : ℤ) + (M : ℤ) ^ 2 * (d : ℤ) - n * (N : ℤ) ^ 2 :=
      hnsT.trans hT
    have cns : Nat.Coprime 7 ns.natAbs :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hns7
    have hwt : w < t := by
      by_contra hn
      have hle : t ≤ w := not_lt.mp hn
      apply hTd
      apply Int.ofNat_dvd_left.mpr
      rw [hkw]
      exact Dvd.dvd.mul_right (pow_dvd_pow 7 hle) k
    have e7 : 7 ^ t = 7 ^ (t - w) * 7 ^ w := by
      rw [← pow_add, Nat.sub_add_cancel hwt.le]
    obtain ⟨ds, hdsdef⟩ : ∃ ds : ℕ, ds = 7 ^ (t - w) * (M ^ 2 * d0) := ⟨_, rfl⟩
    have hds : ds * 7 ^ w = M ^ 2 * d := by
      rw [hdsdef, hdt, e7]
      ring
    have h7ds : 7 ∣ ds := by
      rw [hdsdef]
      exact Dvd.dvd.mul_right (dvd_pow_self 7 (by omega)) _
    have hQ : ((7 : ℚ) ^ w) ≠ 0 := pow_ne_zero w (by norm_num)
    have hdsq : (ds : ℚ) * (7 : ℚ) ^ w = (M : ℚ) ^ 2 * (d : ℚ) := by exact_mod_cast hds
    have hnsq : (ns : ℚ) * (7 : ℚ) ^ w =
        (N : ℚ) ^ 2 * (d : ℚ) + (M : ℚ) ^ 2 * (d : ℚ) - (n : ℚ) * (N : ℚ) ^ 2 := by
      exact_mod_cast hns
    have eT : Recip.tauS h τ * (ds : ℚ) = (ns : ℚ) := by
      apply mul_right_cancel₀ hQ
      unfold Recip.tauS
      linear_combination (1 + (1 - τ) * h⁻¹ ^ 2) * hdsq +
        ((1 - τ) * (h⁻¹ * (M : ℚ) + (N : ℚ)) * (d : ℚ)) * hinv - ((N : ℚ) ^ 2) * hτd - hnsq
    have hτs : 1 < ‖((Recip.tauS h τ : ℚ) : C7)‖ := pole_of_mul_int eT h7ds hns7
    obtain ⟨Js, Ks, Rs, hBs, hCs, hrs⟩ :=
      inv_shift (h := h⁻¹) (τ := Recip.tauS h τ) (B := Recip.BS h B) (C := Recip.CS h τ B C)
        (r := Recip.kappa h τ B C - r) (tauS_ne hh0 hτh)
    exact RowNeg.finrank_le_four_neg_tpole' hs cN0 cM hNs hN hM hd hds hns cns hnd hτh' h τ B C r
      Js Ks Rs hhq hτq hsz hhs hMN' hτs hBs hCs hrs (tors_of_real ρ) hdeg E.hgen E.hx0 E.hy0
      E.hx1 E.hy1 rfl E1 E2 hD hl1 hl2 hl3 hl4 hl5 gX gy ρ hρx

end NahmDR.Entry
