import NahmDR.TPoleEmb
import NahmDR.TPoleInv

/-!
# Rows `E1b.n.tpole` with a pole of `J`, `K_sh` or `R` (Corollary 11.17, Theorem 11.21)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 11.26 to
11.28. The canonical matrix is `(1, -h; -h, τ)` with `v₇(h) > 0` and a pole of `τ`; `J, K_sh, R`
are the inverse shifts and the inverse scalar, and at least one of them has a pole.

Every embedding into `ℚ̄₇` is a nonunit place (`1 + X` small) or a unit place (the four letters
are units; then the determinant of the inverse datum is a unit, `TPoleInv.InvDatum.hDu`).

* The nonunit places: `TPoleEmb.Datum.nonunit_summary`. At most three; or at most four with
  `‖R‖ > 1, ‖J‖², ‖K‖²`; or at most four with `‖K‖ > 1, ‖J‖`.
* The unit places, in the inverse chart at the residue `(1, 0, 0)`:
  - with a pole of `J` or `K_sh` there is at most one (`Lemma238.det_unit_embeddings_le_one23`);
  - if `‖R‖ > max(1, ‖J‖, ‖K‖)²` there is none: `λ₁ = R` is bounded by the square of the shifts
    (`Lemma223.rho_int`), by `1` for integral shifts (`Int14.int_vals`);
  - if `‖K‖ > 1, ‖J‖` there is none: the leading census in the direction `(0 : 1)` has no
    point (`lead100`; Lemma 11.19 for `(j̄ : k̄) = (0 : 1)`).

So `[K : ℚ] ≤ 3 + 1` or `≤ 4 + 0` (`tpole_pole_finrank`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap NahmDR.InvI NahmDR.Asm22 NahmDR.Kap14
  NahmDR.CanT NahmDR.TPoleEmb NahmDR.TPoleInv NahmDR.Shift11

namespace NahmDR.TPoleRow

/-! ## The leading census in the direction `(0 : 1)` -/

/-- At `(1, 0, 0)` in the direction `(0 : 1)` there is no curve fibre and no leading point. -/
def lead100OK : Bool :=
  (List.range 7).all fun (r0 : ℕ) =>
    !Cen23.isCurve23 ⟨1, 0, 0, 0, 1, r0⟩ &&
      (Cen23.buildW23 Cen22.cp0 ⟨1, 0, 0, 0, 1, r0⟩).pt.isNone

theorem lead100OK_ok : lead100OK = true := by native_decide

theorem lead100 {r0 : ℕ} (hr0 : r0 < 7) :
    Cen23.isCurve23 ⟨1, 0, 0, 0, 1, r0⟩ = false ∧
      (Cen23.buildW23 Cen22.cp0 ⟨1, 0, 0, 0, 1, r0⟩).pt = none := by
  have h := List.all_eq_true.mp lead100OK_ok r0 (List.mem_range.mpr hr0)
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  exact h

/-! ## The row -/

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- **Rows `E1b.n.tpole` with a pole of `J`, `K_sh` or `R`**: `[K : ℚ] ≤ 4`. The data are those
of `TPoleEmb.Datum` with `τ = n/d` a pole, `λ₂ = … = λ₅ = 0`, and a real embedding with
`0 < x < 1`, `y < 1`. -/
theorem tpole_pole_finrank {s M0 N M d : ℕ} {n : ℤ} {hq τq Bq Cq rq Jq Kq Rq : ℚ} {hp : ℤ_[7]}
    {x y X : K} (D : Datum K s M0 N M d n hq τq Bq Cq rq Jq Kq Rq hp x y X)
    (hτq : τq = n / d) (hτn : 1 < ‖(τq : C7)‖)
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hlam3 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 3 = 0)
    (hlam4 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 4 = 0)
    (hlam5 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 5 = 0)
    (ρ : K →+* ℝ) (hρx : 0 < ρ x ∧ ρ x < 1) (hρy : ρ y < 1)
    (hpole : 1 < ‖(Jq : C7)‖ ∨ 1 < ‖(Kq : C7)‖ ∨ 1 < ‖(Rq : C7)‖) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  have hs := D.hs
  have hM0 := D.hM0
  have hN := D.hN
  have hM := D.hM
  have hd := D.hd
  have hx0 := D.hx0
  have hy0 := D.hy0
  have hx1 := D.hx1
  have hy1 := D.hy1
  have hX := D.hX
  have E1 := D.E1
  have E2 := D.E2
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hN (by decide))
  have hM0' : 0 < M0 := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hM0 (by decide))
  have hMpos : 0 < M := by
    rw [hM]
    exact mul_pos (pow_pos (by norm_num) s) hM0'
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hιh : ιC hp = (hq : C7) := by
    show ιQ (hp : ℚ_[7]) = _
    rw [D.hh, map_ratCast]
  have hh' : ‖(hq : C7)‖ < 1 := by
    rw [← hιh, Thm1114.norm_h_eq hM0 hN hM D.hNM]
    exact Chart1.rpow7_lt_one (by exact_mod_cast (show 0 < s by omega))
  -- the pole of `τ`
  have hτ0 : τq ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, norm_zero] at hτn
    linarith
  obtain ⟨k, hk⟩ := Val7.val_rat hτ0
  have nτ : ‖(τq : C7)‖ = (7 : ℝ) ^ (-(k : ℝ)) := by
    rw [TPoleVal.norm_eq_rpow_val (Val7.rat_ne_zero hτ0), hk]
  have hkneg : (k : ℝ) < 0 := by
    by_contra hge
    push_neg at hge
    have h1 : (7 : ℝ) ^ (-(k : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    rw [nτ] at hτn
    linarith
  have hT : (1 : ℝ) ≤ -(k : ℝ) := by
    have h1 : k < 0 := by exact_mod_cast hkneg
    have h2 : k ≤ -1 := by omega
    have h3 : (k : ℝ) ≤ -1 := by exact_mod_cast h2
    linarith
  have hτ : ‖(τq : C7)‖ = (7 : ℝ) ^ (-(-(-(k : ℝ)))) := by
    rw [neg_neg]
    exact nτ
  -- the data in the form of `inv_datum`
  have c1 : ((1 : ℚ) : K) = 1 := Rat.cast_one
  have cb : ((-hq : ℚ) : K) = -(hq : K) := Rat.cast_neg hq
  have hDK : hessDet ((1 : ℚ) : K) ((-hq : ℚ) : K) (τq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0 := by
    rw [c1, cb, ← hX]
    exact D.hdet
  have hl1K : lam ((1 : ℚ) : K) ((-hq : ℚ) : K) (τq : K) (Bq : K) (Cq : K) (x / (1 - x))
      (y / (1 - y)) 1 = (rq : K) := by
    rw [c1, cb, ← hX]
    exact D.hlam
  have hlK : ∀ j ∈ [2, 3, 4, 5], lam ((1 : ℚ) : K) ((-hq : ℚ) : K) (τq : K) (Bq : K) (Cq : K)
      (x / (1 - x)) (y / (1 - y)) j = 0 := by
    intro j hj
    rw [c1, cb, ← hX]
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact hlam2
    · exact hlam3
    · exact hlam4
    · exact hlam5
  have hqN : (N : ℚ) * hq = M := by
    have e := congrArg (fun z : ℤ_[7] => (z : ℚ_[7])) D.hNM
    simp only [PadicInt.coe_mul, PadicInt.coe_natCast, D.hh] at e
    exact_mod_cast e
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hτd : τq * d = n := by
    rw [hτq]
    exact div_mul_cancel₀ (n : ℚ) hdq
  have hq0 : hq ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hqN
    have h1 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
    exact h1 hqN.symm
  have hq1 : hq ≠ 1 := by
    intro h0
    rw [h0, Rat.cast_one, norm_one] at hh'
    exact lt_irrefl _ hh'
  have N1 : (1 - x) ^ (2 * N * d) = x ^ (((2 * N * d : ℕ) : ℤ)) *
      y ^ (-((2 * M * d : ℕ) : ℤ)) := by
    have e : (1 - x) ^ (2 * N * d) * y ^ (2 * M * d) = x ^ (2 * N * d) := by
      rw [pow_mul (1 - x) (2 * N) d, pow_mul y (2 * M) d, pow_mul x (2 * N) d, ← mul_pow, E1]
    rw [zpow_neg, zpow_natCast, zpow_natCast, ← e, mul_assoc ((1 - x) ^ (2 * N * d)),
      mul_inv_cancel₀ (pow_ne_zero _ hy0), mul_one]
  have N2 : (1 - y) ^ (2 * N * d) = x ^ (-((2 * M * d : ℕ) : ℤ)) * y ^ (2 * n * N) := by
    rw [zpow_neg, zpow_natCast, ← E2, mul_comm ((1 - y) ^ (2 * N * d)), ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hx0), one_mul]
  have ha' : (1 : ℚ) * ((2 * N * d : ℕ) : ℚ) = ((((2 * N * d : ℕ) : ℤ)) : ℚ) := by
    first
      | (push_cast; ring)
      | push_cast
  have hb' : (-hq) * ((2 * N * d : ℕ) : ℚ) = ((-((2 * M * d : ℕ) : ℤ) : ℤ) : ℚ) := by
    push_cast
    linear_combination (-2 * (d : ℚ)) * hqN
  have hd' : τq * ((2 * N * d : ℕ) : ℚ) = ((2 * n * N : ℤ) : ℚ) := by
    push_cast
    linear_combination (2 * (N : ℚ)) * hτd
  have hm0 : 2 * N * d ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) hN0.ne') hd.ne'
  have hbu : ‖((-hq : ℚ) : C7)‖ ≤ 1 := by
    rw [Rat.cast_neg, norm_neg]
    exact hh'.le
  -- the inverse datum
  obtain ⟨aI, bI, dI, BI, CI, rI, Dn, αI, βI, δI, haI, hbI, hdI, hBI, hCI, hrI, I⟩ :=
    inv_datum hm0 (-hq) τq Bq Cq rq ha' hb' hd' hbu hτn hx0 hy0 hx1 hy1 N1 N2 hDK hl1K hlK ρ
  have nΔ := nΔ_eq' hbu hτn
  have hΔq : τq - (-hq) ^ 2 ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, norm_zero] at nΔ
    linarith
  have hc : (τq - (-hq) ^ 2) * (τq - (-hq) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hΔq
  have hΔ1 : (1 : ℚ) * τq - (-hq) ^ 2 ≠ 0 := by
    rw [one_mul]
    exact hΔq
  -- the inverse shifts and scalar are `J`, `K`, `R`
  have eJ : BI = Jq := by
    rw [hBI, D.hB, D.hC]
    unfold iB
    rw [div_eq_iff hΔ1]
    ring
  have eK : CI = Kq := by
    rw [hCI, D.hB, D.hC]
    unfold iC
    rw [div_eq_iff hΔ1]
    ring
  have eR : rI = Rq := by
    have h2Δ : (2 : ℚ) * (1 * τq - (-hq) ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hΔ1
    have key : (τq * Bq ^ 2 - 2 * (-hq) * Bq * Cq + 1 * Cq ^ 2) / (2 * (1 * τq - (-hq) ^ 2)) =
        (Jq ^ 2 - 2 * hq * Jq * Kq + τq * Kq ^ 2) / 2 := by
      rw [D.hB, D.hC, div_eq_div_iff h2Δ two_ne_zero]
      ring
    rw [hrI, key, D.hr]
    unfold Rscalar
    ring
  rw [eJ, eK, eR] at I
  have iaI : ‖(aI : C7)‖ ≤ 1 := Cen22.int_of_cong I.ca
  have ibI : ‖(bI : C7)‖ ≤ 1 := Cen22.int_of_cong I.cb
  have idI : ‖(dI : C7)‖ ≤ 1 := Cen22.int_of_cong I.cd
  have hgen' := adjoin_one_sub D.hgen
  have hx1' : (1 : K) - x ≠ 1 := fun h => hx0 (by linear_combination -h)
  have hy1' : (1 : K) - y ≠ 1 := fun h => hy0 (by linear_combination -h)
  -- every embedding is a nonunit place or a unit place
  have hcover : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖1 + ιA (σ X)‖ < 1 ∨
      (‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ (1 - (1 - x))‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
        ‖emb σ (1 - (1 - y))‖ = 1 ∧
        ‖emb σ (hessDet (aI : K) (bI : K) (dI : K) ((1 - x) / (1 - (1 - x)))
          ((1 - y) / (1 - (1 - y))))‖ = 1) := by
    intro σ
    by_cases hNσ : ‖1 + emb σ X‖ < 1
    · exact Or.inl hNσ
    right
    push_neg at hNσ
    have E1σ : (1 - emb σ x) ^ (2 * N) * emb σ y ^ (2 * M) = emb σ x ^ (2 * N) := by
      have e := congrArg (emb σ) E1
      simpa only [map_mul, map_pow, map_sub, map_one] using e
    have E2σ : (1 - emb σ y) ^ (2 * N * d) * emb σ x ^ (2 * M * d) =
        emb σ y ^ (2 * n * N) := by
      have e := congrArg (emb σ) E2
      simpa only [map_mul, map_pow, map_sub, map_one, map_zpow₀] using e
    obtain ⟨hyn, hprod, hxge⟩ := Units7.norm_rel_of_eqs hN0 hMpos hd D.hτ1 D.hτh
      ((map_ne_zero (emb σ)).mpr hx0) ((map_ne_zero (emb σ)).mpr hy0)
      (fun h1 => hx1 ((emb σ).injective (by rw [h1, map_one])))
      (fun h1 => hy1 ((emb σ).injective (by rw [h1, map_one]))) E1σ E2σ
    -- `‖1 - σx‖ ≤ 1`
    have hXx : X * (1 - x) = x := by
      rw [hX]
      exact div_mul_cancel₀ x h1x
    have h1X1 : (1 + X) * (1 - x) = 1 := by linear_combination hXx
    have htc : ‖1 + emb σ X‖ * ‖1 - emb σ x‖ = 1 := by
      rw [← norm_mul]
      have e := congrArg (emb σ) h1X1
      simp only [map_mul, map_add, map_sub, map_one] at e
      rw [e, norm_one]
    have hq1' : ‖1 - emb σ x‖ ≤ 1 := by
      by_contra hgt
      push_neg at hgt
      have h1 : 1 * 1 < ‖1 + emb σ X‖ * ‖1 - emb σ x‖ :=
        mul_lt_mul' hNσ hgt zero_le_one (lt_of_lt_of_le one_pos hNσ)
      rw [htc, one_mul] at h1
      exact lt_irrefl _ h1
    have hp1' : ‖1 - emb σ y‖ ≤ 1 := Units7.norm_one_sub_le hyn
    have hpN : ‖1 - emb σ y‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg _) hp1'
    have hqM : ‖1 - emb σ x‖ ^ M ≤ 1 := pow_le_one₀ (norm_nonneg _) hq1'
    have hpN1 : ‖1 - emb σ y‖ ^ N = 1 := by
      have h1 : ‖1 - emb σ y‖ ^ N * ‖1 - emb σ x‖ ^ M ≤ ‖1 - emb σ y‖ ^ N * 1 :=
        mul_le_mul_of_nonneg_left hqM (pow_nonneg (norm_nonneg _) _)
      rw [hprod, mul_one] at h1
      exact le_antisymm hpN h1
    have hqM1 : ‖1 - emb σ x‖ ^ M = 1 := by
      rw [hpN1, one_mul] at hprod
      exact hprod
    have u1y : ‖1 - emb σ y‖ = 1 := by
      by_contra hne
      have hlt : ‖1 - emb σ y‖ < 1 := lt_of_le_of_ne hp1' hne
      have h1 := pow_lt_one₀ (norm_nonneg _) hlt hN0.ne'
      rw [hpN1] at h1
      exact lt_irrefl _ h1
    have u1x : ‖1 - emb σ x‖ = 1 := by
      by_contra hne
      have hlt : ‖1 - emb σ x‖ < 1 := lt_of_le_of_ne hq1' hne
      have h1 := pow_lt_one₀ (norm_nonneg _) hlt hMpos.ne'
      rw [hqM1] at h1
      exact lt_irrefl _ h1
    have ux : ‖emb σ x‖ = 1 := by
      refine le_antisymm ?_ hxge
      have e : emb σ x = 1 + -(1 - emb σ x) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_of_eq norm_one) ?_)
      rw [norm_neg]
      exact u1x.le
    have v1 : ‖emb σ (1 - x)‖ = 1 := by
      rw [map_sub (emb σ), map_one (emb σ)]
      exact u1x
    have v3 : ‖emb σ (1 - y)‖ = 1 := by
      rw [map_sub (emb σ), map_one (emb σ)]
      exact u1y
    have v2 : ‖emb σ (1 - (1 - x))‖ = 1 := by
      rw [sub_sub_cancel]
      exact ux
    have v4 : ‖emb σ (1 - (1 - y))‖ = 1 := by
      rw [sub_sub_cancel]
      exact hyn
    exact ⟨v1, v2, v3, v4, I.hDu σ ux v1 hyn v3⟩
  -- the letters of the inverse point at a unit place
  have hcardK := card_embeddings (K := K)
  have hposK : 0 < Fintype.card (K →ₐ[ℚ] PadicAlgCl 7) := by
    rw [hcardK]
    exact Module.finrank_pos
  obtain ⟨σ0⟩ := Fintype.card_pos_iff.mp hposK
  -- no unit place when the scalar dominates the shifts
  have noU_R : 1 < ‖(Jq : C7)‖ ∨ 1 < ‖(Kq : C7)‖ ∨ 1 < ‖(Rq : C7)‖ → 1 < ‖(Rq : C7)‖ →
      ‖(Jq : C7)‖ ^ 2 < ‖(Rq : C7)‖ → ‖(Kq : C7)‖ ^ 2 < ‖(Rq : C7)‖ →
      ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
        ¬ (‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ (1 - (1 - x))‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
          ‖emb σ (1 - (1 - y))‖ = 1 ∧
          ‖emb σ (hessDet (aI : K) (bI : K) (dI : K) ((1 - x) / (1 - (1 - x)))
            ((1 - y) / (1 - (1 - y))))‖ = 1) := by
    intro _ hR1 hRJ hRK σ hσ
    have P := Lemma223.place_of aI bI dI Jq Kq Rq hx1' hy1' I.hl1 I.hl σ hσ
    rcases le_or_gt (max ‖(Jq : C7)‖ ‖(Kq : C7)‖) 1 with hsh | hsh
    · -- integral shifts: `λ₁ = R` is integral
      have nB : ‖(Jq : C7)‖ ≤ 1 := le_trans (le_max_left _ _) hsh
      have nC : ‖(Kq : C7)‖ ≤ 1 := le_trans (le_max_right _ _) hsh
      have hD0 : hessDet (aI : C7) (bI : C7) (dI : C7) (emb σ ((1 - x) / (1 - (1 - x))))
          (emb σ ((1 - y) / (1 - (1 - y)))) ≠ 0 := by
        intro h0
        have hD := P.hD
        rw [h0, norm_zero] at hD
        exact zero_ne_one hD
      obtain ⟨iR, -, -⟩ := Int14.int_vals iaI ibI idI nB nC P.hX.le P.hY.le
      have e := (Psi_one P.h1).symm.trans (Div14.psi_one _ _ _ _ _ _ _ hD0)
      have h := congrArg norm e
      rw [norm_mul, norm_pow, P.hD, one_pow, one_mul] at h
      rw [← h] at iR
      linarith
    · -- a pole of the shifts: `‖R‖ ≤ max(‖J‖, ‖K‖)²`
      by_cases hBC : ‖(Kq : C7)‖ ≤ ‖(Jq : C7)‖
      · have hβ1 : 1 < ‖(Jq : C7)‖ := by
          rw [max_eq_left hBC] at hsh
          exact hsh
        have hβ : 7 ≤ ‖(Jq : C7)‖ := by
          rcases Asm24.rat_le_one_or_seven_le Jq with h' | h'
          · linarith
          · exact h'
        have hBpos : 0 < ‖(Jq : C7)‖ := lt_trans one_pos hβ1
        have hB0 : (Jq : C7) ≠ 0 := norm_pos_iff.mp hBpos
        have hθB : (Jq : C7)⁻¹ * (Jq : C7) = 1 := inv_mul_cancel₀ hB0
        have hθ : ‖(Jq : C7)⁻¹‖ * ‖(Jq : C7)‖ = 1 := by rw [← norm_mul, hθB, norm_one]
        have iu : ‖(Jq : C7)⁻¹ * (Jq : C7)‖ ≤ 1 := by
          rw [hθB]
          exact le_of_eq norm_one
        have iv : ‖(Jq : C7)⁻¹ * (Kq : C7)‖ ≤ 1 := by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left hBC (norm_nonneg _)).trans hθ.le
        have iρ := Lemma223.rho_int iaI ibI idI P.hX P.hY P.hD hβ hθ le_rfl hBC iu iv P.h1
        rw [norm_mul, norm_pow] at iρ
        have h1 : ‖(Jq : C7)⁻¹‖ ^ 2 * ‖(Jq : C7)‖ ^ 2 = 1 := by rw [← mul_pow, hθ, one_pow]
        have h2 : ‖(Jq : C7)⁻¹‖ ^ 2 * ‖(Jq : C7)‖ ^ 2 < ‖(Jq : C7)⁻¹‖ ^ 2 * ‖(Rq : C7)‖ :=
          mul_lt_mul_of_pos_left hRJ (pow_pos (norm_pos_iff.mpr (inv_ne_zero hB0)) 2)
        linarith
      · have hlt : ‖(Jq : C7)‖ < ‖(Kq : C7)‖ := not_le.mp hBC
        have hβ1 : 1 < ‖(Kq : C7)‖ := by
          rw [max_eq_right hlt.le] at hsh
          exact hsh
        have hβ : 7 ≤ ‖(Kq : C7)‖ := by
          rcases Asm24.rat_le_one_or_seven_le Kq with h' | h'
          · linarith
          · exact h'
        have hCpos : 0 < ‖(Kq : C7)‖ := lt_trans one_pos hβ1
        have hC0 : (Kq : C7) ≠ 0 := norm_pos_iff.mp hCpos
        have hθC : (Kq : C7)⁻¹ * (Kq : C7) = 1 := inv_mul_cancel₀ hC0
        have hθ : ‖(Kq : C7)⁻¹‖ * ‖(Kq : C7)‖ = 1 := by rw [← norm_mul, hθC, norm_one]
        have iv : ‖(Kq : C7)⁻¹ * (Kq : C7)‖ ≤ 1 := by
          rw [hθC]
          exact le_of_eq norm_one
        have iu : ‖(Kq : C7)⁻¹ * (Jq : C7)‖ ≤ 1 := by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)).trans hθ.le
        have iρ := Lemma223.rho_int iaI ibI idI P.hX P.hY P.hD hβ hθ hlt.le le_rfl iu iv P.h1
        rw [norm_mul, norm_pow] at iρ
        have h1 : ‖(Kq : C7)⁻¹‖ ^ 2 * ‖(Kq : C7)‖ ^ 2 = 1 := by rw [← mul_pow, hθ, one_pow]
        have h2 : ‖(Kq : C7)⁻¹‖ ^ 2 * ‖(Kq : C7)‖ ^ 2 < ‖(Kq : C7)⁻¹‖ ^ 2 * ‖(Rq : C7)‖ :=
          mul_lt_mul_of_pos_left hRK (pow_pos (norm_pos_iff.mpr (inv_ne_zero hC0)) 2)
        linarith
  -- no unit place when `K` dominates: the leading census in the direction `(0 : 1)`
  have noU_K : 1 < ‖(Kq : C7)‖ → ‖(Jq : C7)‖ < ‖(Kq : C7)‖ →
      ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
        ¬ (‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ (1 - (1 - x))‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
          ‖emb σ (1 - (1 - y))‖ = 1 ∧
          ‖emb σ (hessDet (aI : K) (bI : K) (dI : K) ((1 - x) / (1 - (1 - x)))
            ((1 - y) / (1 - (1 - y))))‖ = 1) := by
    intro hβ1 hlt σ hσ
    have P := Lemma223.place_of aI bI dI Jq Kq Rq hx1' hy1' I.hl1 I.hl σ hσ
    have hβ : 7 ≤ ‖(Kq : C7)‖ := by
      rcases Asm24.rat_le_one_or_seven_le Kq with h' | h'
      · linarith
      · exact h'
    have hCpos : 0 < ‖(Kq : C7)‖ := lt_trans one_pos hβ1
    have hC0 : (Kq : C7) ≠ 0 := norm_pos_iff.mp hCpos
    have hθC : (Kq : C7)⁻¹ * (Kq : C7) = 1 := inv_mul_cancel₀ hC0
    have hθ : ‖(Kq : C7)⁻¹‖ * ‖(Kq : C7)‖ = 1 := by rw [← norm_mul, hθC, norm_one]
    have hθpos : 0 < ‖(Kq : C7)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hC0)
    have iv : ‖(Kq : C7)⁻¹ * (Kq : C7)‖ ≤ 1 := by
      rw [hθC]
      exact le_of_eq norm_one
    have hu : ‖(Kq : C7)⁻¹ * (Jq : C7) - ((0 : ℕ) : C7)‖ < 1 := by
      rw [Nat.cast_zero, sub_zero, norm_mul]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt hθpos) hθ.le
    have cv : ‖(Kq : C7)⁻¹ * (Kq : C7) - ((1 : ℕ) : C7)‖ < 1 := by
      rw [hθC, Nat.cast_one, sub_self, norm_zero]
      exact zero_lt_one
    have iρ := Lemma223.rho_int iaI ibI idI P.hX P.hY P.hD hβ hθ hlt.le le_rfl
      (Cen22.int_of_cong hu) iv P.h1
    -- the residue of `θ² R`
    have eρ : (Kq : C7)⁻¹ ^ 2 * (Rq : C7) = (((Kq⁻¹) ^ 2 * Rq : ℚ) : C7) := by
      rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_inv]
    rw [eρ] at iρ
    obtain ⟨r0, hr0, cr⟩ := UCap.exists_res iρ
    rw [← eρ] at cr
    obtain ⟨hnc, hnone⟩ := lead100 hr0
    obtain ⟨xy, hpt, -, -⟩ := Cen23.leading_point23 (a0 := 1) (b0 := 0) (d0 := 0) (u0 := 0)
      (v0 := 1) (r0 := r0) (by norm_num) (by norm_num) (by norm_num) Lemma223.dirs_zero hr0
      inM100 hnc I.ca I.cb I.cd hu cv cr P.hX P.hX1 P.hY P.hY1 P.hD hβ hθ hlt.le le_rfl P.h1
      P.h2 P.h3
    rw [hnone] at hpt
    exact Option.noConfusion hpt
  -- the count
  rw [← hcardK, ← Finset.card_univ]
  rcases D.nonunit_summary hT hτ with h3 | ⟨h4, hR1, hRJ, hRK⟩ | ⟨h4, hK1, hJK⟩
  · by_cases hsh : 1 < max ‖(Jq : C7)‖ ‖(Kq : C7)‖
    · -- three nonunit places and at most one unit place (Lemma 23.8 at `(1, 0, 0)`)
      have hpole7 : 7 ≤ max ‖(Jq : C7)‖ ‖(Kq : C7)‖ := by
        rcases Asm24.rat_le_one_or_seven_le Jq with h' | h'
        · rcases Asm24.rat_le_one_or_seven_le Kq with h'' | h''
          · exfalso
            have := max_le h' h''
            linarith
          · exact le_max_of_le_right h''
        · exact le_max_of_le_left h'
      have hΔ' : aI * dI - bI ^ 2 ≠ -1 := by
        intro h0
        have e : aI * dI - bI ^ 2 = 1 / (τq - (-hq) ^ 2) := by
          rw [haI, hdI, hbI]
          unfold ia idd ib
          linear_combination (τq - (-hq) ^ 2)⁻¹ * hc
        rw [e] at h0
        have h2 : τq - (-hq) ^ 2 = -1 := by
          have h3 : (τq - (-hq) ^ 2) * (1 / (τq - (-hq) ^ 2)) = 1 := mul_one_div_cancel hΔq
          rw [h0] at h3
          linarith
        rw [h2] at nΔ
        rw [Rat.cast_neg, Rat.cast_one, norm_neg, norm_one] at nΔ
        linarith
      have hxy' : (1 - x) * (1 - y) ≠ 1 := by
        intro h0
        refine CanU.exact_noneC hm0 (-hq) τq ha' hb' hd' (neg_ne_zero.mpr hq0) hx0 hy0 hx1 hy1 N1
          N2 ρ hρx hρy (fun h => hq1 (by linarith)) (fun _ h2 => ?_) σ0 ?_
        · rw [h2] at nΔ
          rw [Rat.cast_neg, Rat.cast_one, norm_neg, norm_one] at nΔ
          linarith
        · unfold Lemma238.ExactCurve
          right
          left
          have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
          have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
          have e3 : (1 + x / (1 - x)) * (1 + y / (1 - y)) * ((1 - x) * (1 - y)) = 1 := by
            linear_combination ((1 - y) + y / (1 - y) * (1 - y)) * hXx + hYy
          rw [h0, mul_one] at e3
          have e4 := congrArg (emb σ0) e3
          rw [map_mul, map_add, map_add, map_one] at e4
          exact e4
      have hdual' : (1 - (1 - x)) * (1 - (1 - y)) ≠ 1 := by
        rw [sub_sub_cancel, sub_sub_cancel]
        intro h0
        have hr : ρ x * ρ y = 1 := by rw [← map_mul, h0, map_one]
        nlinarith [mul_pos hρx.1 (sub_pos.mpr hρy), hρx.2]
      have hhalf' : (1 - x) + (1 - y) = 1 → bI = 1 - aI → dI = aI →
          1 - x = 1 / 2 ∧ 1 - y = 1 / 2 := by
        intro _ _ hda
        exfalso
        have e : τq = 1 := by
          rw [hdI, haI] at hda
          unfold idd ia at hda
          rw [one_mul] at hda
          have h2 : (1 : ℚ) / (τq - (-hq) ^ 2) * (τq - (-hq) ^ 2) =
              τq / (τq - (-hq) ^ 2) * (τq - (-hq) ^ 2) := by
            rw [hda]
          rw [div_mul_cancel₀ _ hΔq, div_mul_cancel₀ _ hΔq] at h2
          linarith
        rw [e, Rat.cast_one, norm_one] at hτn
        exact lt_irrefl _ hτn
      have hle := Lemma238.det_unit_embeddings_le_one23 I.hm aI bI dI Jq Kq Rq I.ha I.hb I.hd
        (a0 := 1) (b0 := 0) (d0 := 0) (by norm_num) (by norm_num) (by norm_num) I.ca I.cb I.cd
        inM100 hpole7 hgen' hx1' hy1' I.E1 I.E2 I.hl1 I.hl hΔ' hxy' hdual' hhalf'
      have h5 : (Finset.univ : Finset (K →ₐ[ℚ] PadicAlgCl 7)).card ≤ 3 + 1 := by
        refine le_trans (Finset.card_le_card ?_)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add h3 hle))
        intro σ _
        rcases hcover σ with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact le_trans h5 (by norm_num)
    · -- integral shifts and a pole of the scalar: no unit place
      push_neg at hsh
      have nB : ‖(Jq : C7)‖ ≤ 1 := le_trans (le_max_left _ _) hsh
      have nC : ‖(Kq : C7)‖ ≤ 1 := le_trans (le_max_right _ _) hsh
      have hR1 : 1 < ‖(Rq : C7)‖ := by
        rcases hpole with h | h | h
        · linarith
        · linarith
        · exact h
      have hRJ : ‖(Jq : C7)‖ ^ 2 < ‖(Rq : C7)‖ :=
        lt_of_le_of_lt (pow_le_one₀ (norm_nonneg _) nB) hR1
      have hRK : ‖(Kq : C7)‖ ^ 2 < ‖(Rq : C7)‖ :=
        lt_of_le_of_lt (pow_le_one₀ (norm_nonneg _) nC) hR1
      refine le_trans (le_trans (Finset.card_le_card ?_) h3) (by norm_num)
      intro σ _
      rcases hcover σ with h | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      · exact absurd h (noU_R hpole hR1 hRJ hRK σ)
  · -- the scalar dominates: no unit place
    refine le_trans (Finset.card_le_card ?_) h4
    intro σ _
    rcases hcover σ with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · exact absurd h (noU_R hpole hR1 hRJ hRK σ)
  · -- `K` dominates: no unit place
    refine le_trans (Finset.card_le_card ?_) h4
    intro σ _
    rcases hcover σ with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · exact absurd h (noU_K hK1 hJK σ)

end NahmDR.TPoleRow
