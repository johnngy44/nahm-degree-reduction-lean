import NahmDR.BP24Uniq
import NahmDR.FP24Tay
import NahmDR.FP24Two

/-!
# The five flat pairs: uniqueness of the lift

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 24.13 and
24.14 (as Lemma 24.7 for the boundary pairs, `BP24Uniq.lean`): "At each common root, a unit
normal derivative and the squarefree wedge gcd give a nonzero two-equation Jacobian in `(h, w)`.
Hensel lifting gives at most one point over the unramified extension of the residue degree."

Two places of a flat pair with the same parameters `(t, u, τ, εa, εb, εR)`, where the four
normalized equations vanish, and whose coordinates `X`, `X'` have the same residue, coincide
(`lift_unique`). The proof compares the two places:

* `two_point` (the second-order remainders at two places) and `mainE_split` give
  `‖Tred(X', Q'/c) − Tred(X, Q/c)‖ < r̂` for the reduced rows, `r̂ = max(‖X' − X‖, ‖Q' − Q‖ / s)`;
* the Taylor expansion (`tred_taylor`) turns this into `‖Δq · Nᵢ + ΔX · Jᵢ‖ < r̂` (`lin_two`);
* the normal derivative `N₀` is a unit (`X̄ ≠ 0, c`), so `‖Δq‖ ≤ ‖ΔX‖`, and then all the
  Jacobians `N₀ Jₖ − Nₖ J₀` are in the open disc, which contradicts `jac_sh` (a root of a
  support is simple).

Generated from `BP24Uniq.lean` by `tools/fp24/genuniq.py`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.BP

namespace NahmDR.FP

section Uniq

variable {z : ℕ} {t u τ X X' Q Q' ea eb eR : C7} {μ s rh : ℝ}

theorem pow_inv_two (P : Place z t u τ X Q ea eb eR μ s) (P' : Place z t u τ X' Q' ea eb eR μ s)
    (hd : ‖X' - X‖ ≤ rh) (n : ℕ) : ‖(X' ^ n)⁻¹ - (X ^ n)⁻¹‖ ≤ rh := by
  have h1 : ‖X' ^ n‖ = 1 := by rw [norm_pow, P'.hX, one_pow]
  have h2 : ‖X ^ n‖ = 1 := by rw [norm_pow, P.hX, one_pow]
  rw [norm_inv_sub h1 h2]
  exact (norm_pow_sub_le (le_of_eq P'.hX) (le_of_eq P.hX) n).trans hd

/-- The terms divisible by `7` at two places. -/
theorem Bsm_two (P : Place z t u τ X Q ea eb eR μ s) (P' : Place z t u τ X' Q' ea eb eR μ s)
    {i : ℕ} (hi : i ≤ 3) (hz : z ∈ [1, 2, 3, 4, 5]) (hs : 0 < s) (hrh : 0 < rh)
    (hd : ‖X' - X‖ ≤ rh) (hq : ‖Q' - Q‖ ≤ s * rh) :
    ‖Bsm z i t u τ X' Q' ea eb eR - Bsm z i t u τ X Q ea eb eR‖ < s * rh := by
  obtain ⟨r5, r6, r7, r8, rK⟩ := res_of' (z := z) hi hz
  have hσ : ∀ k, sigL μ s k ≤ 1 := sigL_le_one P.hsμ P.hμ1.le
  have hwL : ∀ k, ‖wL z t u τ X Q ea eb eR k‖ ≤ 1 := fun k => (P.wL_le k).trans (hσ k)
  have hwL' : ∀ k, ‖wL z t u τ X' Q' ea eb eR k‖ ≤ 1 := fun k => (P'.wL_le k).trans (hσ k)
  have hdL : ∀ k, ‖wL z t u τ X' Q' ea eb eR k - wL z t u τ X Q ea eb eR k‖ ≤ rh := fun k =>
    (wL_x P P' hd hq k).trans (mul_le_of_le_one_left hrh.le (hσ k))
  have h7 : (7 : ℝ)⁻¹ * rh < rh := by
    calc (7 : ℝ)⁻¹ * rh < 1 * rh := mul_lt_mul_of_pos_right (by norm_num) hrh
      _ = rh := one_mul rh
  have small1 : ∀ p : QPoly, smallOK p = true → ‖eval (wL z t u τ X Q ea eb eR) p‖ < 1 :=
    fun p hp => norm_eval_small hwL p hp
  have small2 : ∀ p : QPoly, smallOK p = true →
      ‖eval (wL z t u τ X' Q' ea eb eR) p - eval (wL z t u τ X Q ea eb eR) p‖ < rh :=
    fun p hp => lt_of_le_of_lt (norm_eval_small_sub hrh.le hwL' hwL hdL p hp) h7
  have smallK1 : ‖eval (wB z t u τ X) (smK z i)‖ < 1 := norm_eval_small P.wB_le _ rK
  have smallK2 : ‖eval (wB z t u τ X') (smK z i) - eval (wB z t u τ X) (smK z i)‖ < rh :=
    lt_of_le_of_lt (norm_eval_small_sub hrh.le P'.wB_le P.wB_le (wB_x P P' hd) _ rK) h7
  have hA' : ‖(X' ^ (4 * (i + 1)))⁻¹‖ = 1 := by
    rw [norm_inv, norm_pow, P'.hX, one_pow, inv_one]
  unfold Bsm
  exact bsm_bound hs hrh P.hτs (le_of_eq hA') (pow_inv_two P P' hd _) smallK1 smallK2 P'.hQ hq
    (small1 _ r5) (small2 _ r5) P.hea (small2 _ r6) P.heb (small2 _ r7) P.heR (small2 _ r8)

/-- The errors of the direction at two places. -/
theorem Csm_two {c ρ : C7} {η0 η1 η2 η3 : ℕ} (hX : ‖X‖ ≤ 1) (hX' : ‖X'‖ ≤ 1) (hrh : 0 < rh)
    (hd : ‖X' - X‖ ≤ rh) (i : ℕ) (hρ : ‖ρ - c * (η3 : C7)‖ < s)
    (ha : ‖ea - c * (η0 : C7)‖ < s) (hb : ‖eb - c * (η1 : C7)‖ < s)
    (hR : ‖eR - c * (η2 : C7)‖ < s) :
    ‖Csm z i η0 η1 η2 η3 c ρ ea eb eR X' - Csm z i η0 η1 η2 η3 c ρ ea eb eR X‖ < s * rh := by
  have L : ∀ lit : List (ℕ × ℕ), ‖hv z lit X' - hv z lit X‖ ≤ rh := fun lit =>
    (norm_hv_sub hX hX' z lit).trans hd
  unfold Csm
  exact csm_bound hrh hρ ha hb hR (L _) (L _) (L _) (L _)

/-- **The linearized equations at two places**: `‖Δq · Nᵢ + ΔX · Jᵢ‖ < r̂`. -/
theorem lin_two (P : Place z t u τ X Q ea eb eR μ s) (P' : Place z t u τ X' Q' ea eb eR μ s)
    {i : ℕ} (hi : i ≤ 3) (hz : z ∈ [1, 2, 3, 4, 5]) (hE : Eqn z i t u τ X Q ea eb eR = 0)
    (hE' : Eqn z i t u τ X' Q' ea eb eR = 0) (hs : 0 < s) {c : C7} (hc : ‖c‖ = s)
    {η0 η1 η2 η3 : ℕ} (ha : ‖ea - c * (η0 : C7)‖ < s) (hb : ‖eb - c * (η1 : C7)‖ < s)
    (hR : ‖eR - c * (η2 : C7)‖ < s) (hρ : ‖τ - c * (η3 : C7)‖ < s) (hrh : 0 < rh)
    (hd : ‖X' - X‖ ≤ rh) (hq : ‖Q' - Q‖ ≤ s * rh) (hXX : ‖X' - X‖ < 1) :
    ‖(Q' / c - Q / c) * hv z (fN z i) X + (X' - X) * Jred z i η0 η1 η2 η3 X (Q / c)‖ <
      rh := by
  have hc0 : c ≠ 0 := fun h => by
    rw [h, norm_zero] at hc
    exact hs.ne hc
  have hX1 : ‖X‖ ≤ 1 := le_of_eq P.hX
  have hX1' : ‖X'‖ ≤ 1 := le_of_eq P'.hX
  -- the reduced rows at the two places
  have hm : ‖mainE z i t u τ X' Q' ea eb eR - mainE z i t u τ X Q ea eb eR‖ < s * rh := by
    have h := two_point P P' hi hz hd hq
    rw [hE, hE'] at h
    have e : mainE z i t u τ X' Q' ea eb eR - mainE z i t u τ X Q ea eb eR =
        -((0 - mainE z i t u τ X' Q' ea eb eR) - (0 - mainE z i t u τ X Q ea eb eR)) := by ring
    rw [e, norm_neg]
    exact lt_of_le_of_lt h (mul_lt_of_lt_one_left (mul_pos hs hrh) P.hμ1)
  have hT : ‖Tred z i η0 η1 η2 η3 X' (Q' / c) - Tred z i η0 η1 η2 η3 X (Q / c)‖ < rh :=
    tred_bound hs hc (mainE_split P hi hz hc0 η0 η1 η2 η3)
      (mainE_split P' hi hz hc0 η0 η1 η2 η3) hm (Bsm_two P P' hi hz hs hrh hd hq)
      (Csm_two hX1 hX1' hrh hd i hρ ha hb hR)
  -- the Taylor expansion
  have h2 : c * (Q / c) = Q := by rw [mul_comm, div_mul_cancel₀ Q hc0]
  have h2' : c * (Q' / c) = Q' := by rw [mul_comm, div_mul_cancel₀ Q' hc0]
  have eq1 : Q' - Q = c * (Q' / c - Q / c) := by rw [mul_sub, h2, h2']
  have hq1 : ‖Q / c‖ ≤ 1 := by
    rw [norm_div, hc]
    exact (div_le_one hs).mpr P.hQ
  have hdq : ‖Q' / c - Q / c‖ ≤ rh := by
    have h := hq
    rw [eq1, norm_mul, hc] at h
    exact le_of_mul_le_mul_left h hs
  have hTay : ‖Tred z i η0 η1 η2 η3 X' (Q' / c) - Tred z i η0 η1 η2 η3 X (Q / c) -
      ((Q' / c - Q / c) * hv z (fN z i) X +
        (X' - X) * Jred z i η0 η1 η2 η3 X (Q / c))‖ < rh :=
    lt_of_le_of_lt (tred_taylor hX1 hX1' hq1 hd hdq z i η0 η1 η2 η3)
      (mul_lt_of_lt_one_right hrh hXX)
  exact slt_of_sub hT hTay

/-- **Uniqueness of the lift** (as Lemma 24.7). Two places with the same parameters, where the four
equations vanish, and with the same residue of `X`, coincide. -/
theorem lift_unique (P : Place z t u τ X Q ea eb eR μ s) (P' : Place z t u τ X' Q' ea eb eR μ s)
    (hz : z ∈ [1, 2, 3, 4, 5]) (hE : ∀ i, i ≤ 3 → Eqn z i t u τ X Q ea eb eR = 0)
    (hE' : ∀ i, i ≤ 3 → Eqn z i t u τ X' Q' ea eb eR = 0) (hs : 0 < s) {c : C7} (hc : ‖c‖ = s)
    {η0 η1 η2 η3 : ℕ} (hη : [η0, η1, η2, η3] ∈ dirsB) (ha : ‖ea - c * (η0 : C7)‖ < s)
    (hb : ‖eb - c * (η1 : C7)‖ < s) (hR : ‖eR - c * (η2 : C7)‖ < s)
    (hρ : ‖τ - c * (η3 : C7)‖ < s) (h1X : ‖1 + X‖ = 1) (hXX : ‖X' - X‖ < 1) :
    X' = X ∧ Q' = Q := by
  have hc0 : c ≠ 0 := fun h => by
    rw [h, norm_zero] at hc
    exact hs.ne hc
  have h2 : c * (Q / c) = Q := by rw [mul_comm, div_mul_cancel₀ Q hc0]
  have h2' : c * (Q' / c) = Q' := by rw [mul_comm, div_mul_cancel₀ Q' hc0]
  have eq1 : Q' - Q = c * (Q' / c - Q / c) := by rw [mul_sub, h2, h2']
  obtain ⟨rh, hrh⟩ : ∃ rh : ℝ, rh = max ‖X' - X‖ ‖Q' / c - Q / c‖ := ⟨_, rfl⟩
  have hd : ‖X' - X‖ ≤ rh := by
    rw [hrh]
    exact le_max_left _ _
  have hdq : ‖Q' / c - Q / c‖ ≤ rh := by
    rw [hrh]
    exact le_max_right _ _
  have hq : ‖Q' - Q‖ ≤ s * rh := by
    rw [eq1, norm_mul, hc]
    exact mul_le_mul_of_nonneg_left hdq hs.le
  by_cases h0 : rh = 0
  · rw [h0] at hd
    rw [h0, mul_zero] at hq
    exact ⟨sub_eq_zero.mp (norm_le_zero_iff.mp hd), sub_eq_zero.mp (norm_le_zero_iff.mp hq)⟩
  · exfalso
    have hrh0 : 0 < rh := lt_of_le_of_ne ((norm_nonneg _).trans hd) (Ne.symm h0)
    -- the linearized equations
    have hLin : ∀ i, i ≤ 3 → ‖(Q' / c - Q / c) * hv z (fN z i) X +
        (X' - X) * Jred z i η0 η1 η2 η3 X (Q / c)‖ < rh := fun i hi =>
      lin_two P P' hi hz (hE i hi) (hE' i hi) hs hc ha hb hR hρ hrh0 hd hq hXX
    have hX1 : ‖X‖ ≤ 1 := le_of_eq P.hX
    have hq1 : ‖Q / c‖ ≤ 1 := by
      rw [norm_div, hc]
      exact (div_le_one hs).mpr P.hQ
    -- the residue
    have hx0 : res (oc X hX1) ≠ 0 := res_unit (z := oc X hX1) P.hX
    have hx1 : 1 + res (oc X hX1) ≠ 0 := one_add_res_ne (XO := oc X hX1) rfl h1X
    have hxz : res (oc X hX1) - (z : k7) ≠ 0 := res_sub_ne P (XO := oc X hX1) rfl
    have hrow : ∀ i, i < 4 → fev (colNF z i) (res (oc X hX1)) * res (oc (Q / c) hq1) +
        fev (rowLF z i [η0, η1, η2, η3]) (res (oc X hX1)) = 0 := fun i hi =>
      row_zero P (by omega) hz (hE i (by omega)) hs hc ha hb hR hρ rfl rfl
    -- the normal derivative is a unit, so the normal variable does not move more than `X`
    obtain ⟨NO0, JO0, hN0, hJ0, rN0, rJ0⟩ := tred_O7 (X := X) (q := Q / c) (XO := oc X hX1)
      (qO := oc (Q / c) hq1) rfl rfl z 0 η0 η1 η2 η3
    have nN0 : ‖hv z (fN z 0) X‖ = 1 := by
      rw [← hN0]
      refine res_ne_zero.mp ?_
      rw [rN0]
      exact fev_shN0_ne hz hx0 hxz _
    have nJ0 : ‖Jred z 0 η0 η1 η2 η3 X (Q / c)‖ ≤ 1 := by
      rw [← hJ0]
      exact JO0.2
    have hle : ‖Q' / c - Q / c‖ ≤ ‖X' - X‖ :=
      elim_dq nN0 nJ0 (by rw [← hrh]; exact hLin 0 (by norm_num))
    have hrh' : rh = ‖X' - X‖ := by
      rw [hrh]
      exact max_eq_left hle
    have hdX : 0 < ‖X' - X‖ := by
      rw [← hrh']
      exact hrh0
    -- the Jacobians are in the open disc
    refine jac_sh hz hη hx0 hx1 hxz hrow (shiftF z - 50) fun k hk => ?_
    obtain ⟨NOk, JOk, hNk, hJk, rNk, rJk⟩ := tred_O7 (X := X) (q := Q / c) (XO := oc X hX1)
      (qO := oc (Q / c) hq1) rfl rfl z k η0 η1 η2 η3
    have nNk : ‖hv z (fN z k) X‖ ≤ 1 := norm_hv_le hX1 z _
    have hsmall : ‖hv z (fN z 0) X * Jred z k η0 η1 η2 η3 X (Q / c) -
        hv z (fN z k) X * Jred z 0 η0 η1 η2 η3 X (Q / c)‖ < 1 :=
      elim_jac (dq := Q' / c - Q / c) hdX (le_of_eq nN0) nNk
        (by rw [← hrh']; exact hLin 0 (by norm_num)) (by rw [← hrh']; exact hLin k (by omega))
    have hsub : O7.subtype (NO0 * JOk - NOk * JO0) =
        hv z (fN z 0) X * Jred z k η0 η1 η2 η3 X (Q / c) -
          hv z (fN z k) X * Jred z 0 η0 η1 η2 η3 X (Q / c) := by
      simp only [map_sub, map_mul]
      simp only [sub_apply, hN0, hJk, hNk, hJ0]
    have hres : res (NO0 * JOk - NOk * JO0) = 0 :=
      res_eq_zero.mpr (by rw [← sub_apply, hsub]; exact hsmall)
    rw [RingHom.map_sub res, RingHom.map_mul res, RingHom.map_mul res, rN0, rJk, rNk, rJ0]
      at hres
    exact sub_eq_zero.mp hres

end Uniq

end NahmDR.FP
