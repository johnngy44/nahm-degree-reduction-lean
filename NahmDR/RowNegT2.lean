import NahmDR.RowNegT

/-!
# Rows `E1b.neg->n.tpole` without the sign of `y` at the real place

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 19.2 and
19.4. On the route of the locus `E₁` (word `T₁, I, S`) the canonical point is
`(x_c, y_c) = (1 - y, -x/(1 - x))`: `0 < x_c < 1`, but `y_c < 0`. The rows
`RowNeg.finrank_le_four_neg_tpole` assume `0 < y < 1`, used only to exclude the exact curve
`(1 - x)(1 - y) = 1`. Here this curve is excluded from the two real signed equations
(`real_dual_false`): it gives `y = -X`, the first equation gives `X^{2(M - N)} = 1`, so `X = 1`,
and the second one gives `2^{2(N - M)d} = 1`, a contradiction with `M ≠ N` (`7 ∣ N`, `7 ∤ M`).

`finrank_le_four_neg_tpole'` is `RowNeg.finrank_le_four_neg_tpole` with the hypothesis
`0 < ρ(x) < 1` only (the text of the proof is generated from it by `tools/entry/mk_rownegt2.py`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open NahmDR.Recip NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7

namespace NahmDR.RowNeg

/-! ## The real point on `(1 - x)(1 - y) = 1` -/

/-- At a real point with `0 < u < 1` and `(1 - w)(1 - u) = 1`, the two squared Nahm equations of
the canonical matrix `(1, -M/N; -M/N, n/d)` are contradictory when `N ≠ M`. -/
theorem real_dual_false {N M d : ℕ} {n : ℤ} (hd : 0 < d) (hNM : N ≠ M) {u w : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hr : (1 - w) * (1 - u) = 1)
    (E1 : (1 - u) ^ (2 * N) * w ^ (2 * M) = u ^ (2 * N))
    (E2 : (1 - w) ^ (2 * N * d) * u ^ (2 * M * d) = w ^ (2 * n * N)) : False := by
  have hv : 0 < 1 - u := by linarith
  have hw : w * (1 - u) = -u := by linear_combination -hr
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, zero_mul] at hw
    linarith
  have hNM' : (N : ℝ) - M ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hNM)
  -- `log |w| = log u - log (1 - u)`
  have hlw : Real.log w = Real.log u - Real.log (1 - u) := by
    have e : w = -u / (1 - u) := by
      rw [← hw, mul_div_assoc, div_self hv.ne', mul_one]
    rw [e, Real.log_div (neg_ne_zero.mpr hu0.ne') hv.ne', Real.log_neg_eq_log]
  -- the first equation: `log (1 - u) = log u`
  have h1 : (2 * (N : ℝ)) * Real.log (1 - u) + (2 * (M : ℝ)) * Real.log w =
      (2 * (N : ℝ)) * Real.log u := by
    have e := congrArg Real.log E1
    rw [Real.log_mul (pow_ne_zero _ hv.ne') (pow_ne_zero _ hw0), Real.log_pow, Real.log_pow,
      Real.log_pow] at e
    push_cast at e
    linarith
  have key : ((N : ℝ) - M) * (Real.log (1 - u) - Real.log u) = 0 := by
    rw [hlw] at h1
    linear_combination (1 / 2 : ℝ) * h1
  have hl : Real.log (1 - u) = Real.log u := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h hNM'
    · linarith
  have huv : 1 - u = u := by
    rw [← Real.exp_log hv, hl, Real.exp_log hu0]
  have hu2 : u = 1 / 2 := by linarith
  have hw1 : w = -1 := by linear_combination 2 * hw + (2 * w - 2) * hu2
  -- the second equation: `2^{2Nd} (1/2)^{2Md} = 1`
  have E2' := E2
  rw [hw1, hu2] at E2'
  have e := congrArg Real.log E2'
  have l2 : Real.log (1 - (-1 : ℝ)) = Real.log 2 := by norm_num
  have lh : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have lm : Real.log (-1 : ℝ) = 0 := by rw [Real.log_neg_eq_log, Real.log_one]
  have t2 : (1 - (-1 : ℝ)) ≠ 0 := by norm_num
  have th : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [Real.log_mul (pow_ne_zero _ t2) (pow_ne_zero _ th), Real.log_pow, Real.log_pow,
    Real.log_zpow, l2, lh, lm] at e
  push_cast at e
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key2 : ((N : ℝ) - M) * ((d : ℝ) * Real.log 2) = 0 := by linear_combination (1 / 2 : ℝ) * e
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rcases mul_eq_zero.mp key2 with h | h
  · exact hNM' h
  · exact (mul_pos hd' hlog2).ne' h

/-! ## The rows -/

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- **Rows `E1b.neg->n.tpole`: `[K : ℚ] ≤ 4`**, as `finrank_le_four_neg_tpole`, with
`0 < x < 1` at a real embedding and no hypothesis on the sign of `y`. -/
theorem finrank_le_four_neg_tpole' {s w N0 N M d ds : ℕ} {n ns : ℤ} (hs : 1 ≤ s)
    (hN0 : Nat.Coprime 7 N0) (hM7 : Nat.Coprime 7 M) (hN : N = 7 ^ s * N0) (hNpos : 0 < N)
    (hMpos : 0 < M) (hdpos : 0 < d) (hds : ds * 7 ^ w = M ^ 2 * d)
    (hns : ns * 7 ^ w = (N : ℤ) ^ 2 * d + (M : ℤ) ^ 2 * d - n * (N : ℤ) ^ 2)
    (hns7 : Nat.Coprime 7 ns.natAbs)
    (hτ1 : n ≠ d) (hτh : n * N ^ 2 ≠ M ^ 2 * d)
    (hq τq Bq Cq rq Js Ks Rs : ℚ) (hhq : hq = M / N) (hτq : τq = n / d)
    (hsz : ℤ_[7]) (hhs : (hsz : ℚ_[7]) = ((hq⁻¹ : ℚ) : ℚ_[7]))
    (hMN : (M : ℤ_[7]) * hsz = N)
    (hτs : 1 < ‖((tauS hq τq : ℚ) : C7)‖)
    (hBs : BS hq Bq = Js - hq⁻¹ * Ks)
    (hCs : CS hq τq Bq Cq = -(hq⁻¹ * Js) + tauS hq τq * Ks)
    (hrs : kappa hq τq Bq Cq - rq = Shift11.Rscalar hq⁻¹ (tauS hq τq) Js Ks Rs)
    {x y X : K} (htors : ∀ z : K, z ^ 7 = 1 → z = 1)
    (hdeg : Module.finrank ℚ K ≤ 24)
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam1 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hlam3 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 3 = 0)
    (hlam4 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 4 = 0)
    (hlam5 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 5 = 0)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gy : Thm221.IsGlobalUnit y)
    (ρ : K →+* ℝ) (hρx : 0 < ρ x ∧ ρ x < 1) :
    Module.finrank ℚ K ≤ 4 := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hNz : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hMz : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  -- the rational data
  have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hdq0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
  have hq0 : hq ≠ 0 := by
    rw [hhq]
    exact div_ne_zero hMq hNq
  have e1 : hq * N = M := (eq_div_iff hNq).mp hhq
  have eh : hq⁻¹ * M = N := by
    rw [← e1, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
  have et : τq * d = n := (eq_div_iff hdq0).mp hτq
  have hdsz : (ds : ℤ) * 7 ^ w = (M : ℤ) ^ 2 * (d : ℤ) := by exact_mod_cast hds
  have hnsq : (ns : ℚ) * 7 ^ w = (N : ℚ) ^ 2 * d + (M : ℚ) ^ 2 * d - n * (N : ℚ) ^ 2 := by
    exact_mod_cast hns
  have hdsq : (ds : ℚ) * 7 ^ w = (M : ℚ) ^ 2 * d := by exact_mod_cast hds
  have hP : (7 : ℚ) ^ w ≠ 0 := pow_ne_zero w (by norm_num)
  have hdspos : 0 < ds := by
    rcases Nat.eq_zero_or_pos ds with h0 | h0
    · exfalso
      rw [h0, zero_mul] at hds
      exact (Nat.mul_pos (pow_pos hMpos 2) hdpos).ne' hds.symm
    · exact h0
  -- the data in `K`
  have hhK : (hq : K) ≠ 0 := Rat.cast_ne_zero.mpr hq0
  have hX' : 1 + X = (1 - x)⁻¹ := by
    have hw : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ h1x
    rw [hX, div_eq_mul_inv]
    linear_combination (-1 : K) * hw
  have hY' : 1 + y / (1 - y) = (1 - y)⁻¹ := by
    have hw : (1 - y) * (1 - y)⁻¹ = 1 := mul_inv_cancel₀ h1y
    rw [div_eq_mul_inv]
    linear_combination (-1 : K) * hw
  have hEN : Even (2 * N) := ⟨N, by ring⟩
  have hEM : Even (2 * M) := ⟨M, by ring⟩
  -- the second pivot `τ - h²` of the reciprocity word
  have hδq : τq - hq ^ 2 ≠ 0 := by
    intro h0
    apply hτh
    have h2 : (n : ℚ) * (N : ℚ) ^ 2 = (M : ℚ) ^ 2 * (d : ℚ) := by
      linear_combination (-(N : ℚ) ^ 2) * et + ((d : ℚ) * (N : ℚ) ^ 2) * h0 +
        (((M : ℚ) + hq * N) * d) * e1
    exact_mod_cast h2
  have hδK : (τq : K) - (hq : K) ^ 2 ≠ 0 := by
    intro h0
    apply hδq
    exact_mod_cast h0
  -- `‖h*‖ < 1`
  have hιh : ιC hsz = ((hq⁻¹ : ℚ) : C7) := by
    show ιQ (hsz : ℚ_[7]) = _
    rw [hhs, map_ratCast]
  have hh' : ‖((hq⁻¹ : ℚ) : C7)‖ < 1 := by
    rw [← hιh, Thm1114.norm_h_eq hN0 hM7 hN hMN]
    exact Chart1.rpow7_lt_one (by exact_mod_cast (show 0 < s by omega))
  -- the transformed datum
  have Ds : TPoleEmb.Datum K s N0 M N ds ns (hq⁻¹) (tauS hq τq) (BS hq Bq) (CS hq τq Bq Cq)
      (kappa hq τq Bq Cq - rq) Js Ks Rs hsz (y / (y - 1)) (x / (x - 1)) (-y) := by
    refine ⟨hs, hN0, hM7, hN, hdspos, ?_, ?_, hBs, hCs, hrs, hhs, hMN, hdeg,
      adjoin_star hx1 hy1 hgen, div_ne_zero hy0 (sub_ne_zero.mpr hy1),
      div_ne_zero hx0 (sub_ne_zero.mpr hx1), star_ne_one hy1, star_ne_one hx1,
      (star_X hy1).symm, ?_, ?_, ?_, ?_⟩
    · -- `τ* ≠ 1`
      intro h
      have key : (N : ℤ) ^ 2 * ((d : ℤ) - n) = 0 := by
        linear_combination (7 : ℤ) ^ w * h - hns + hdsz
      rcases mul_eq_zero.mp key with h1 | h1
      · exact pow_ne_zero 2 hNz h1
      · exact hτ1 (sub_eq_zero.mp h1).symm
    · -- `τ* ≠ h*²`
      intro h
      have key : (M : ℤ) ^ 2 * (n * (N : ℤ) ^ 2 - (M : ℤ) ^ 2 * d) = 0 := by
        linear_combination (-(7 : ℤ) ^ w) * h + (M : ℤ) ^ 2 * hns - (N : ℤ) ^ 2 * hdsz
      rcases mul_eq_zero.mp key with h1 | h1
      · exact pow_ne_zero 2 hMz h1
      · exact hτh (sub_eq_zero.mp h1)
    · -- the first equation
      rw [star_one_sub hy1, star_eq x, star_eq y, hEN.neg_pow, hEM.neg_pow]
      exact e1_aux h1x E1
    · -- the second equation
      rw [star_one_sub hx1, star_eq y, star_eq x]
      exact star_E2_gen hx0 h1x hy0 h1y htors E1 E2 hds hns
    · -- `D* ≠ 0`
      rw [Rat.cast_inv, cast_tauS, star_X hx1]
      exact hessDet_recip_ne h1x h1y hhK hX' hY' hdet
    · -- `λ₁* = κ - r`
      rw [Rat.cast_inv, cast_tauS, cast_BS, cast_CS, star_X hx1,
        lam_recip_one h1x h1y hhK hX' hY' hdet, hlam1, Rat.cast_sub, cast_kappa]
  -- `τ* = n*/d*`
  have hτqs : tauS hq τq = ns / ds := by
    refine (eq_div_iff (Nat.cast_ne_zero.mpr hdspos.ne')).mpr ?_
    apply mul_left_cancel₀ hP
    unfold tauS
    linear_combination (1 + (1 - τq) * hq⁻¹ ^ 2) * hdsq - hnsq - (N : ℚ) ^ 2 * et +
      ((d : ℚ) * (1 - τq) * (hq⁻¹ * M + N)) * eh
  -- the transformed coefficient conditions
  have hl2 : lam 1 (-((hq⁻¹ : ℚ) : K)) ((tauS hq τq : ℚ) : K) ((BS hq Bq : ℚ) : K)
      ((CS hq τq Bq Cq : ℚ) : K) (-y) (x / (x - 1) / (1 - x / (x - 1))) 2 = 0 := by
    rw [Rat.cast_inv, cast_tauS, cast_BS, cast_CS, star_X hx1]
    exact lam_recip_zero h1x h1y hx0 hy0 hhK hX' hY' hδK hdet (by norm_num) (by norm_num) hlam2
  have hl3 : lam 1 (-((hq⁻¹ : ℚ) : K)) ((tauS hq τq : ℚ) : K) ((BS hq Bq : ℚ) : K)
      ((CS hq τq Bq Cq : ℚ) : K) (-y) (x / (x - 1) / (1 - x / (x - 1))) 3 = 0 := by
    rw [Rat.cast_inv, cast_tauS, cast_BS, cast_CS, star_X hx1]
    exact lam_recip_zero h1x h1y hx0 hy0 hhK hX' hY' hδK hdet (by norm_num) (by norm_num) hlam3
  have hl4 : lam 1 (-((hq⁻¹ : ℚ) : K)) ((tauS hq τq : ℚ) : K) ((BS hq Bq : ℚ) : K)
      ((CS hq τq Bq Cq : ℚ) : K) (-y) (x / (x - 1) / (1 - x / (x - 1))) 4 = 0 := by
    rw [Rat.cast_inv, cast_tauS, cast_BS, cast_CS, star_X hx1]
    exact lam_recip_zero h1x h1y hx0 hy0 hhK hX' hY' hδK hdet (by norm_num) (by norm_num) hlam4
  have hl5 : lam 1 (-((hq⁻¹ : ℚ) : K)) ((tauS hq τq : ℚ) : K) ((BS hq Bq : ℚ) : K)
      ((CS hq τq Bq Cq : ℚ) : K) (-y) (x / (x - 1) / (1 - x / (x - 1))) 5 = 0 := by
    rw [Rat.cast_inv, cast_tauS, cast_BS, cast_CS, star_X hx1]
    exact lam_recip_zero h1x h1y hx0 hy0 hhK hX' hY' hδK hdet (by norm_num) (by norm_num) hlam5
  by_cases hpole : 1 < ‖(Js : C7)‖ ∨ 1 < ‖(Ks : C7)‖ ∨ 1 < ‖(Rs : C7)‖
  · -- a pole of `J*`, `K*` or `R*`: the signed form of the pole rows
    have hxyI : (1 - y / (y - 1)) * (1 - x / (x - 1)) ≠ 1 := by
      intro h0
      rw [star_one_sub hy1, star_one_sub hx1, ← mul_inv] at h0
      have h1 : (1 - y) * (1 - x) = 1 := inv_eq_one.mp h0
      have hr : (1 - ρ y) * (1 - ρ x) = 1 := by
        have h := congrArg ρ h1
        rw [map_mul, map_sub, map_sub, map_one] at h
        exact h
      have E1r : (1 - ρ x) ^ (2 * N) * ρ y ^ (2 * M) = ρ x ^ (2 * N) := by
        have e := congrArg ρ E1
        simpa only [map_mul, map_pow, map_sub, map_one] using e
      have E2r : (1 - ρ y) ^ (2 * N * d) * ρ x ^ (2 * M * d) = ρ y ^ (2 * n * N) := by
        have e := congrArg ρ E2
        simpa only [map_mul, map_pow, map_sub, map_one, map_zpow₀] using e
      have hNM : N ≠ M := by
        intro h
        have h7 : 7 ∣ N := by
          rw [hN]
          exact Dvd.dvd.mul_right (dvd_pow_self 7 (by omega)) N0
        rw [h] at h7
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mp hM7 h7
      exact real_dual_false hdpos hNM hρx.1 hρx.2 hr E1r E2r
    have hdualI : y / (y - 1) * (x / (x - 1)) ≠ 1 := by
      intro h0
      have hy1' : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
      have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hy1' hx1')] at h0
      have hsum : x + y = 1 := by linear_combination h0
      have hsr : ρ x + ρ y = 1 := by
        have h := congrArg ρ hsum
        rw [map_add, map_one] at h
        exact h
      have E1r : (1 - ρ x) ^ (2 * N) * ρ y ^ (2 * M) = ρ x ^ (2 * N) := by
        have e := congrArg ρ E1
        simpa only [map_mul, map_pow, map_sub, map_one] using e
      have E2r : (1 - ρ y) ^ (2 * N * d) * ρ x ^ (2 * M * d) = ρ y ^ (2 * n * N) := by
        have e := congrArg ρ E2
        simpa only [map_mul, map_pow, map_sub, map_one, map_zpow₀] using e
      have hz := real_sum_one hρx.1 hρx.2 hsr E1r E2r
      have hq2 : ((N : ℚ) + M) ^ 2 * d = n * (N : ℚ) ^ 2 := by exact_mod_cast hz
      have hτ2 : τq = (1 + hq) ^ 2 := by
        have hdN : (d : ℚ) * (N : ℚ) ^ 2 ≠ 0 := mul_ne_zero hdq0 (pow_ne_zero 2 hNq)
        apply mul_right_cancel₀ hdN
        linear_combination (N : ℚ) ^ 2 * et - hq2 - ((2 * (N : ℚ) + M + hq * N) * d) * e1
      have hi : hq * hq⁻¹ = 1 := mul_inv_cancel₀ hq0
      have hτS : tauS hq τq = -2 * hq⁻¹ := by
        unfold tauS
        rw [hτ2]
        linear_combination (-(2 * hq⁻¹ + 1 + hq * hq⁻¹)) * hi
      have hnτ : ‖((tauS hq τq : ℚ) : C7)‖ = ‖((hq⁻¹ : ℚ) : C7)‖ := by
        rw [hτS, Rat.cast_mul, norm_mul, Rat.cast_neg, norm_neg, Rat.cast_ofNat, C7.norm_two,
          one_mul]
      have hτs' := hτs
      rw [hnτ] at hτs'
      linarith
    exact TPoleRow.tpole_pole_core Ds hτqs hτs hl2 hl3 hl4 hl5 ρ hxyI hdualI hpole
  · -- integral `J*`, `K*`, `R*`
    have hJi : ‖(Js : C7)‖ ≤ 1 := not_lt.mp fun h => hpole (Or.inl h)
    have hKi : ‖(Ks : C7)‖ ≤ 1 := not_lt.mp fun h => hpole (Or.inr (Or.inl h))
    have hRi : ‖(Rs : C7)‖ ≤ 1 := not_lt.mp fun h => hpole (Or.inr (Or.inr h))
    -- the two global units of the transformed point: `X* = -y`, `y* = -X`
    have gXs : Thm221.IsGlobalUnit (y / (y - 1) / (1 - y / (y - 1))) := by
      rw [star_X hy1]
      refine ⟨neg_ne_zero.mpr gy.1, gy.2.1.neg, ?_⟩
      rw [inv_neg]
      exact gy.2.2.neg
    have gys : Thm221.IsGlobalUnit (x / (x - 1)) := by
      rw [star_eq x, ← div_eq_mul_inv]
      refine ⟨neg_ne_zero.mpr gX.1, gX.2.1.neg, ?_⟩
      rw [inv_neg]
      exact gX.2.2.neg
    exact TPoleRow.tpole_int_finrank Ds hτqs hns7 hτs hl2 hl3 hl4 hl5 gXs gys ρ hJi hKi hRi

end NahmDR.RowNeg
