import NahmDR.TPoleRowP
import NahmDR.TPoleUnitI
import NahmDR.TPoleTeich
import NahmDR.Lem162
import NahmDR.SemTr14

/-!
# Row `E1b.n.tpole` with integral `J`, `K_sh`, `R` (Sections 11.24 to 11.26, Theorem 11.16)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 11.24 to
11.26. The canonical matrix is `(1, -h; -h, τ)` with `v₇(h) = s > 0` and a pole of `τ = n/d`
(`d = 7ᵀ d₁`, `T ≥ 1`, `n` prime to `7`); the inverse shifts `J, K_sh` and the inverse scalar
`R` are `7`-integral.

Every embedding into `ℚ̄₇` is a nonunit place (`1 + X` small) or a unit place.

* The nonunit places: at most three (`TPoleEmb.Datum.nonunit_le_three_int`).
* The unit places, in the inverse chart at the residue `(1, 0, 0)`: at most one
  (`TPoleUnit.unit_card_int`). Its inputs are
  - the inverse datum (`TPoleInv.inv_datum`): `a_I = 1 + h² d_I`, `b_I = h d_I`,
    `‖d_I‖ = 7^{-T}`;
  - the norms of the global units `X_I = 1/X` and `1 + Y_I = 1/y` on the unit places
    (`TPoleNorm.unit_part_prod`): at a nonunit place `X ≡ -1` and `y ≡ 1`;
  - Lemma 11.15 (b) on the curve `X_I + Y_I + 1 = 0`, that is `X + y = 0`
    (`TPoleTeich.curve_congr`): `‖X + y‖ ≤ 7^{-(T+1)} < ‖d_I‖`, with a common Frobenius period
    of `X` and `y` (`Lem162.frob_common`).

So `[K : ℚ] ≤ 3 + 1` (`tpole_int_finrank`). Together with the rows with a pole of `J`, `K_sh` or
`R` (`tpole_pole_finrank`) this is the whole row `E1b.n.tpole` (`tpole_finrank`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap NahmDR.InvI NahmDR.Asm22 NahmDR.Kap14
  NahmDR.CanT NahmDR.TPoleEmb NahmDR.TPoleInv NahmDR.Shift11

namespace NahmDR.TPoleRow

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- **Row `E1b.n.tpole` with integral `J`, `K_sh`, `R`**: `[K : ℚ] ≤ 4`. The data are those of
`TPoleEmb.Datum` with `τ = n/d` a pole, `n` prime to `7`, `λ₂ = … = λ₅ = 0`; `X = x/(1 - x)`
and `y` are global units (the two global units of the canonical branch). -/
theorem tpole_int_finrank {s M0 N M d : ℕ} {n : ℤ} {hq τq Bq Cq rq Jq Kq Rq : ℚ} {hp : ℤ_[7]}
    {x y X : K} (D : Datum K s M0 N M d n hq τq Bq Cq rq Jq Kq Rq hp x y X)
    (hτq : τq = n / d) (hn7 : Nat.Coprime 7 n.natAbs) (hτn : 1 < ‖(τq : C7)‖)
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hlam3 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 3 = 0)
    (hlam4 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 4 = 0)
    (hlam5 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 5 = 0)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gy : Thm221.IsGlobalUnit y) (ρ : K →+* ℝ)
    (hJi : ‖(Jq : C7)‖ ≤ 1) (hKi : ‖(Kq : C7)‖ ≤ 1) (hRi : ‖(Rq : C7)‖ ≤ 1) :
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
  -- the pole of `τ`: `d = 7ᵀ d₁` with `d₁` prime to `7`, and `T ≥ 1`
  obtain ⟨T, d1, hd1, hde⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' 7 (by norm_num)
  have hd1c : Nat.Coprime 7 d1 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hd1
  have hdn : ‖(d : C7)‖ = (7⁻¹ : ℝ) ^ T := by
    rw [hde]
    push_cast
    rw [norm_mul, norm_pow, Gauss7.C7.norm_seven, Branch7.C7.norm_natCast_eq_one hd1c, mul_one]
  have hnn : ‖(n : C7)‖ = 1 := SemTr14.norm_int_eq_one hn7
  have hτC : (τq : C7) * (d : C7) = (n : C7) := by
    have h := congrArg (fun q : ℚ => (q : C7)) hτd
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hτnorm : ‖(τq : C7)‖ * (7⁻¹ : ℝ) ^ T = 1 := by
    rw [← hdn, ← norm_mul, hτC, hnn]
  have hT1 : 1 ≤ T := by
    by_contra h0
    have hT0 : T = 0 := by omega
    rw [hT0, pow_zero, mul_one] at hτnorm
    rw [hτnorm] at hτn
    exact lt_irrefl _ hτn
  have h7T : (7 : ℝ) ^ T * (7⁻¹ : ℝ) ^ T = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (7 : ℝ) ≠ 0), one_pow]
  have hτT : ‖(τq : C7)‖ = (7 : ℝ) ^ T :=
    mul_right_cancel₀ (pow_ne_zero T (by norm_num : (7⁻¹ : ℝ) ≠ 0)) (hτnorm.trans h7T.symm)
  have hTr : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hτ : ‖(τq : C7)‖ = (7 : ℝ) ^ (-(-(T : ℝ))) := by
    rw [neg_neg, Real.rpow_natCast]
    exact hτT
  -- at most three nonunit places
  have h3 := D.nonunit_le_three_int hTr hτ hJi hKi hRi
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
  -- the inverse matrix: `a_I = 1 + h² d_I`, `b_I = h d_I`, `‖d_I‖ = 7^{-T}`
  have hbId : bI = hq * dI := by
    rw [hbI, hdI]
    unfold ib idd
    ring
  have haId : aI = 1 + hq * hq * dI := by
    rw [haI, hdI]
    unfold ia idd
    linear_combination hc
  have hdIΔ : dI * (τq - (-hq) ^ 2) = 1 := by
    rw [hdI]
    unfold idd
    linear_combination hc
  have haC : (aI : C7) = 1 + (hq : C7) * (hq : C7) * (dI : C7) := by exact_mod_cast haId
  have hbC : (bI : C7) = (hq : C7) * (dI : C7) := by exact_mod_cast hbId
  have hdIC : (dI : C7) * ((τq - (-hq) ^ 2 : ℚ) : C7) = 1 := by
    rw [← Rat.cast_mul, hdIΔ, Rat.cast_one]
  have hdIn : ‖(dI : C7)‖ * ‖(τq : C7)‖ = 1 := by
    rw [← nΔ, ← norm_mul, hdIC, norm_one]
  have hdIT : ‖(dI : C7)‖ = (7⁻¹ : ℝ) ^ T := by
    calc ‖(dI : C7)‖ = ‖(dI : C7)‖ * (‖(τq : C7)‖ * (7⁻¹ : ℝ) ^ T) := by rw [hτnorm, mul_one]
      _ = ‖(dI : C7)‖ * ‖(τq : C7)‖ * (7⁻¹ : ℝ) ^ T := by ring
      _ = (7⁻¹ : ℝ) ^ T := by rw [hdIn, one_mul]
  have hdI0 : (dI : C7) ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_mul] at hdIn
    exact zero_ne_one hdIn
  have hhs : ‖(hq : C7)‖ ≤ 7⁻¹ := Val7.rat_small hh'
  have cdI : ‖(dI : C7)‖ < 1 := by
    have hcd := I.cd
    rw [Nat.cast_zero, sub_zero] at hcd
    exact hcd
  have haIC : (aI : C7) * ((2 * Dn : ℕ) : C7) = ((2 * αI : ℤ) : C7) := by
    have h := congrArg (fun q : ℚ => (q : C7)) I.ha
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hbIC : (bI : C7) * ((2 * Dn : ℕ) : C7) = ((2 * βI : ℤ) : C7) := by
    have h := congrArg (fun q : ℚ => (q : C7)) I.hb
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hdIC2 : (dI : C7) * ((2 * Dn : ℕ) : C7) = ((2 * δI : ℤ) : C7) := by
    have h := congrArg (fun q : ℚ => (q : C7)) I.hd
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  -- the two Nahm equations and the norm relations at every embedding
  have E1σ : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      (1 - emb σ x) ^ (2 * N) * emb σ y ^ (2 * M) = emb σ x ^ (2 * N) := by
    intro σ
    have e := congrArg (emb σ) E1
    simpa only [map_mul, map_pow, map_sub, map_one] using e
  have E2σ : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      (1 - emb σ y) ^ (2 * N * d) * emb σ x ^ (2 * M * d) = emb σ y ^ (2 * n * N) := by
    intro σ
    have e := congrArg (emb σ) E2
    simpa only [map_mul, map_pow, map_sub, map_one, map_zpow₀] using e
  have hrel : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ y‖ = 1 ∧
      ‖1 - emb σ y‖ ^ N * ‖1 - emb σ x‖ ^ M = 1 ∧ 1 ≤ ‖emb σ x‖ := by
    intro σ
    exact Units7.norm_rel_of_eqs hN0 hMpos hd D.hτ1 D.hτh
      ((map_ne_zero (emb σ)).mpr hx0) ((map_ne_zero (emb σ)).mpr hy0)
      (fun h1 => hx1 ((emb σ).injective (by rw [h1, map_one])))
      (fun h1 => hy1 ((emb σ).injective (by rw [h1, map_one]))) (E1σ σ) (E2σ σ)
  have hXx : X * (1 - x) = x := by
    rw [hX]
    exact div_mul_cancel₀ x h1x
  have h1X1 : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have htc : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖1 + emb σ X‖ * ‖1 - emb σ x‖ = 1 := by
    intro σ
    rw [← norm_mul]
    have e := congrArg (emb σ) h1X1
    simp only [map_mul, map_add, map_sub, map_one] at e
    rw [e, norm_one]
  -- the letters of the inverse chart: `X_I X = 1`, `Y_I y = 1 - y`
  have hXIX : (1 - x) / (1 - (1 - x)) * X = 1 := by
    rw [sub_sub_cancel, hX, div_mul_div_comm, mul_comm (1 - x) x]
    exact div_self (mul_ne_zero hx0 h1x)
  have hYIy : (1 - y) / (1 - (1 - y)) * y = 1 - y := by
    rw [sub_sub_cancel]
    exact div_mul_cancel₀ (1 - y) hy0
  have hkey : ((1 - x) / (1 - (1 - x)) + (1 - y) / (1 - (1 - y)) + 1) * (X * y) = X + y := by
    linear_combination y * hXIX + X * hYIy
  -- the global units `X_I = 1/X` and `1 + Y_I = 1/y`
  have gXI : Thm221.IsGlobalUnit ((1 - x) / (1 - (1 - x))) := by
    have e : (1 - x) / (1 - (1 - x)) = (x / (1 - x))⁻¹ := by
      rw [sub_sub_cancel, inv_div]
    rw [e]
    refine ⟨inv_ne_zero gX.1, gX.2.2, ?_⟩
    rw [inv_inv]
    exact gX.2.1
  have gYI : Thm221.IsGlobalUnit (1 + (1 - y) / (1 - (1 - y))) := by
    have hyy : y * y⁻¹ = 1 := mul_inv_cancel₀ hy0
    have e : 1 + (1 - y) / (1 - (1 - y)) = y⁻¹ := by
      rw [sub_sub_cancel, div_eq_mul_inv]
      linear_combination (-1 : K) * hyy
    rw [e]
    refine ⟨inv_ne_zero gy.1, gy.2.2, ?_⟩
    rw [inv_inv]
    exact gy.2.1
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
  have hcardK := card_embeddings (K := K)
  -- the unit places
  obtain ⟨S, hS⟩ : ∃ S : Finset (K →ₐ[ℚ] PadicAlgCl 7), S = Finset.univ.filter fun σ =>
      (‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ (1 - (1 - x))‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
        ‖emb σ (1 - (1 - y))‖ = 1 ∧
        ‖emb σ (hessDet (aI : K) (bI : K) (dI : K) ((1 - x) / (1 - (1 - x)))
          ((1 - y) / (1 - (1 - y))))‖ = 1) := ⟨_, rfl⟩
  have hSmem : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, σ ∈ S ↔
      (‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ (1 - (1 - x))‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
        ‖emb σ (1 - (1 - y))‖ = 1 ∧
        ‖emb σ (hessDet (aI : K) (bI : K) (dI : K) ((1 - x) / (1 - (1 - x)))
          ((1 - y) / (1 - (1 - y))))‖ = 1) := by
    intro σ
    rw [hS]
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have hPi : ∀ i : ↥S, (‖emb i.1 (1 - x)‖ = 1 ∧ ‖emb i.1 (1 - (1 - x))‖ = 1 ∧
      ‖emb i.1 (1 - y)‖ = 1 ∧ ‖emb i.1 (1 - (1 - y))‖ = 1 ∧
      ‖emb i.1 (hessDet (aI : K) (bI : K) (dI : K) ((1 - x) / (1 - (1 - x)))
        ((1 - y) / (1 - (1 - y))))‖ = 1) := fun i => (hSmem i.1).mp i.2
  have hpt : ∀ i : ↥S, Asm22.PtFacts (aI : C7) (bI : C7) (dI : C7) (Jq : C7) (Kq : C7) (Rq : C7)
      (2 * Dn) (2 * αI) (2 * βI) (2 * δI) (emb i.1 (1 - x)) (emb i.1 (1 - y))
      (emb i.1 ((1 - x) / (1 - (1 - x)))) (emb i.1 ((1 - y) / (1 - (1 - y)))) := fun i =>
    Thm221.pt_of aI bI dI Jq Kq Rq hx1' hy1' I.E1 I.E2 I.hD0 I.hl1 I.hl i.1
      ⟨(hPi i).1, (hPi i).2.1, (hPi i).2.2.1, (hPi i).2.2.2.1⟩
  have hDuI : ∀ i : ↥S, ‖hessDet (aI : C7) (bI : C7) (dI : C7)
      (emb i.1 ((1 - x) / (1 - (1 - x)))) (emb i.1 ((1 - y) / (1 - (1 - y))))‖ = 1 := fun i =>
    (Lemma223.place_of aI bI dI Jq Kq Rq hx1' hy1' I.hl1 I.hl i.1 (hPi i)).hD
  -- the nonunit places: `X ≡ -1` and `y ≡ 1`
  have hnonS : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, σ ∉ S → ‖1 + emb σ X‖ < 1 := by
    intro σ hσ
    rcases hcover σ with h | h
    · exact h
    · exact absurd ((hSmem σ).mpr h) hσ
  have hNX : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, σ ∉ S →
      ‖emb σ ((1 - x) / (1 - (1 - x))) - 1‖ < 1 ∨
        ‖emb σ ((1 - x) / (1 - (1 - x))) + 1‖ < 1 := by
    intro σ hσ
    right
    have hN := hnonS σ hσ
    have hlt : ‖1 + emb σ X‖ < ‖(-1 : C7)‖ := by
      rw [norm_neg, norm_one]
      exact hN
    have hXn : ‖emb σ X‖ = 1 := by
      have e : emb σ X = -1 + (1 + emb σ X) := by ring
      rw [e, FlatExtra.nadd_of_lt hlt, norm_neg, norm_one]
    have hzX : ((1 - x) / (1 - (1 - x)) + 1) * X = 1 + X := by linear_combination hXIX
    have e := congrArg (emb σ) hzX
    simp only [map_mul, map_add, map_one] at e
    have hne := congrArg norm e
    rw [norm_mul, hXn, mul_one] at hne
    rw [hne]
    exact hN
  have hNY : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, σ ∉ S →
      ‖emb σ (1 + (1 - y) / (1 - (1 - y))) - 1‖ < 1 ∨
        ‖emb σ (1 + (1 - y) / (1 - (1 - y))) + 1‖ < 1 := by
    intro σ hσ
    left
    have hN := hnonS σ hσ
    obtain ⟨hyn, hprod, -⟩ := hrel σ
    have hq1 : 1 < ‖1 - emb σ x‖ := by
      by_contra hle
      push_neg at hle
      have h1 : ‖1 + emb σ X‖ * ‖1 - emb σ x‖ ≤ ‖1 + emb σ X‖ * 1 :=
        mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      rw [htc σ, mul_one] at h1
      linarith
    have hqM : 1 < ‖1 - emb σ x‖ ^ M := one_lt_pow₀ hq1 hMpos.ne'
    have hpN : ‖1 - emb σ y‖ ^ N < 1 := by
      by_contra hge
      push_neg at hge
      have h1 : 1 * ‖1 - emb σ x‖ ^ M ≤ ‖1 - emb σ y‖ ^ N * ‖1 - emb σ x‖ ^ M :=
        mul_le_mul_of_nonneg_right hge (pow_nonneg (norm_nonneg _) _)
      rw [hprod, one_mul] at h1
      linarith
    have hp1 : ‖1 - emb σ y‖ < 1 := by
      by_contra hge
      push_neg at hge
      have h1 : 1 ≤ ‖1 - emb σ y‖ ^ N := one_le_pow₀ hge
      linarith
    have e := congrArg (emb σ) hYIy
    simp only [map_mul, map_sub, map_one] at e
    have hne := congrArg norm e
    rw [norm_mul, hyn, mul_one] at hne
    have e2 : emb σ (1 + (1 - y) / (1 - (1 - y))) - 1 = emb σ ((1 - y) / (1 - (1 - y))) := by
      rw [map_add (emb σ), map_one (emb σ)]
      ring
    rw [e2, hne]
    exact hp1
  -- the norms of `X_I` and of `1 + Y_I` on the unit places
  have hprodX : ‖∏ i : ↥S, emb i.1 ((1 - x) / (1 - (1 - x))) - 1‖ < 1 ∨
      ‖∏ i : ↥S, emb i.1 ((1 - x) / (1 - (1 - x))) + 1‖ < 1 := by
    have h := TPoleNorm.unit_part_prod gXI S hNX
    rw [← Finset.prod_coe_sort S (fun σ => emb σ ((1 - x) / (1 - (1 - x))))] at h
    exact h
  have hprodY : ‖∏ i : ↥S, (1 + emb i.1 ((1 - y) / (1 - (1 - y)))) - 1‖ < 1 ∨
      ‖∏ i : ↥S, (1 + emb i.1 ((1 - y) / (1 - (1 - y)))) + 1‖ < 1 := by
    have h := TPoleNorm.unit_part_prod gYI S hNY
    rw [← Finset.prod_coe_sort S (fun σ => emb σ (1 + (1 - y) / (1 - (1 - y))))] at h
    have e : (∏ i : ↥S, emb i.1 (1 + (1 - y) / (1 - (1 - y)))) =
        ∏ i : ↥S, (1 + emb i.1 ((1 - y) / (1 - (1 - y)))) :=
      Finset.prod_congr rfl fun i _ => by rw [map_add (emb i.1), map_one (emb i.1)]
    rw [e] at h
    exact h
  -- Lemma 11.15 (b) on the curve `X_I + Y_I + 1 = 0`
  have hZ : ∀ i : ↥S,
      ‖emb i.1 ((1 - x) / (1 - (1 - x))) + emb i.1 ((1 - y) / (1 - (1 - y))) + 1‖ < 1 →
      ‖emb i.1 ((1 - x) / (1 - (1 - x))) + emb i.1 ((1 - y) / (1 - (1 - y))) + 1‖ <
        ‖(dI : C7)‖ := by
    intro i hlt
    obtain ⟨v1, v2, v3, v4, -⟩ := hPi i
    have ux : ‖emb i.1 x‖ = 1 := by
      have hv := v2
      rw [sub_sub_cancel] at hv
      exact hv
    have uy : ‖emb i.1 y‖ = 1 := by
      have hv := v4
      rw [sub_sub_cancel] at hv
      exact hv
    have u1x : ‖1 - emb i.1 x‖ = 1 := by
      have hv := v1
      rw [map_sub (emb i.1), map_one (emb i.1)] at hv
      exact hv
    have u1y : ‖1 - emb i.1 y‖ = 1 := by
      have hv := v3
      rw [map_sub (emb i.1), map_one (emb i.1)] at hv
      exact hv
    have hXxσ : emb i.1 X * (1 - emb i.1 x) = emb i.1 x := by
      have e := congrArg (emb i.1) hXx
      simp only [map_mul, map_sub, map_one] at e
      exact e
    have uX : ‖emb i.1 X‖ = 1 := by
      have e := congrArg norm hXxσ
      rw [norm_mul, u1x, mul_one, ux] at e
      exact e
    have hkeyσ : (emb i.1 ((1 - x) / (1 - (1 - x))) + emb i.1 ((1 - y) / (1 - (1 - y))) + 1) *
        (emb i.1 X * emb i.1 y) = emb i.1 X + emb i.1 y := by
      have e := congrArg (emb i.1) hkey
      simp only [map_mul, map_add, map_one] at e
      exact e
    have hnorm : ‖emb i.1 ((1 - x) / (1 - (1 - x))) + emb i.1 ((1 - y) / (1 - (1 - y))) + 1‖ =
        ‖emb i.1 X + emb i.1 y‖ := by
      have e := congrArg norm hkeyσ
      rw [norm_mul, norm_mul, uX, uy, mul_one, mul_one] at e
      exact e
    -- a common Frobenius period of `X` and `y`
    obtain ⟨f, hf1, cX, cy⟩ := Lem162.frob_common uX.le uy.le
      (Lem162.exists_int_poly (emb i.1) X) (Lem162.exists_int_poly (emb i.1) y)
    obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, 7 ^ f = Q + 1 :=
      ⟨7 ^ f - 1, by have := pow_pos (by norm_num : 0 < 7) f; omega⟩
    have pX : ‖emb i.1 X ^ Q - 1‖ < 1 := by
      have e : emb i.1 X ^ 7 ^ f - emb i.1 X = emb i.1 X * (emb i.1 X ^ Q - 1) := by
        rw [hQ, pow_succ]
        ring
      rw [e, norm_mul, uX, one_mul] at cX
      exact cX
    have py : ‖emb i.1 y ^ Q - 1‖ < 1 := by
      have e : emb i.1 y ^ 7 ^ f - emb i.1 y = emb i.1 y * (emb i.1 y ^ Q - 1) := by
        rw [hQ, pow_succ]
        ring
      rw [e, norm_mul, uy, one_mul] at cy
      exact cy
    have hres : ‖emb i.1 X + emb i.1 y‖ < 1 := by
      rw [← hnorm]
      exact hlt
    have hcc := TPoleTeich.curve_congr hs hT1 hf1 (Branch7.C7.norm_natCast_eq_one hN) hnn hM hde
      hQ ux u1x uy u1y hXxσ (E1σ i.1) (E2σ i.1) pX py hres
    have hpos : (0 : ℝ) < (7⁻¹ : ℝ) ^ T := pow_pos (by norm_num) T
    have hstep : (7⁻¹ : ℝ) ^ (T + 1) < (7⁻¹ : ℝ) ^ T := by
      rw [pow_succ]
      calc (7⁻¹ : ℝ) ^ T * 7⁻¹ < (7⁻¹ : ℝ) ^ T * 1 :=
            mul_lt_mul_of_pos_left (by norm_num) hpos
        _ = (7⁻¹ : ℝ) ^ T := mul_one _
    rw [hnorm, hdIT]
    exact lt_of_le_of_lt hcc hstep
  -- at most one unit place
  have hUc := TPoleUnit.unit_card_int (ι := ↥S) (h := (hq : C7)) I.hm
    (Lemma223.isRat_rat bI) (Lemma223.isRat_rat dI) (Lemma223.isRat_rat Jq)
    (Lemma223.isRat_rat Kq) (Lemma223.isRat_rat Rq) haIC hbIC hdIC2 haC hbC hhs cdI hdI0
    hJi hKi hRi (fun i : ↥S => emb i.1 (1 - x)) (fun i : ↥S => emb i.1 (1 - y))
    (fun i : ↥S => emb i.1 ((1 - x) / (1 - (1 - x))))
    (fun i : ↥S => emb i.1 ((1 - y) / (1 - (1 - y)))) hpt
    (fun i j hxe hye => Subtype.ext
      (Branch7.embedding_ext (σ := i.1) (τ := j.1) hgen' hxe hye))
    hDuI hprodX hprodY hZ
  rw [Fintype.card_coe] at hUc
  -- the count
  have h5 : (Finset.univ : Finset (K →ₐ[ℚ] PadicAlgCl 7)).card ≤ 3 + 1 := by
    refine le_trans (Finset.card_le_card ?_)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add h3 hUc))
    intro σ _
    rcases hcover σ with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ ((hSmem σ).mpr h)
  rw [← hcardK, ← Finset.card_univ]
  exact le_trans h5 (by norm_num)

/-- **Row `E1b.n.tpole`** (Sections 11.24 to 11.28): `[K : ℚ] ≤ 4`. The canonical matrix is
`(1, -h; -h, τ)` with `v₇(h) > 0` and a pole of `τ = n/d`, `n` prime to `7`; the inverse shifts
and the inverse scalar `J, K_sh, R` are any rational numbers. -/
theorem tpole_finrank {s M0 N M d : ℕ} {n : ℤ} {hq τq Bq Cq rq Jq Kq Rq : ℚ} {hp : ℤ_[7]}
    {x y X : K} (D : Datum K s M0 N M d n hq τq Bq Cq rq Jq Kq Rq hp x y X)
    (hτq : τq = n / d) (hn7 : Nat.Coprime 7 n.natAbs) (hτn : 1 < ‖(τq : C7)‖)
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hlam3 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 3 = 0)
    (hlam4 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 4 = 0)
    (hlam5 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 5 = 0)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gy : Thm221.IsGlobalUnit y) (ρ : K →+* ℝ)
    (hρx : 0 < ρ x ∧ ρ x < 1) (hρy : ρ y < 1) : Module.finrank ℚ K ≤ 4 := by
  by_cases hpole : 1 < ‖(Jq : C7)‖ ∨ 1 < ‖(Kq : C7)‖ ∨ 1 < ‖(Rq : C7)‖
  · exact tpole_pole_finrank D hτq hτn hlam2 hlam3 hlam4 hlam5 ρ hρx hρy hpole
  · have hJi : ‖(Jq : C7)‖ ≤ 1 := not_lt.mp fun h => hpole (Or.inl h)
    have hKi : ‖(Kq : C7)‖ ≤ 1 := not_lt.mp fun h => hpole (Or.inr (Or.inl h))
    have hRi : ‖(Rq : C7)‖ ≤ 1 := not_lt.mp fun h => hpole (Or.inr (Or.inr h))
    exact tpole_int_finrank D hτq hn7 hτn hlam2 hlam3 hlam4 hlam5 gX gy ρ hJi hKi hRi

end NahmDR.TPoleRow
