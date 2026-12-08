import NahmDR.Ent24Mid
import NahmDR.Ent24RedData
import NahmDR.Thm241

/-!
# The entry table for a shift pole: no soft point in the rows `0 < v(D) ≤ k`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.3:
"The nonflat shallow support is soft and is excluded by Theorem 24.1."

The matrix is `(tp, 1 + tq; 1 + tq, tg)` with `‖t‖ < 1`, `τ = 1/C` is small, `τB` is integral,
`X`, `1 + X`, `Y` are units and `Ψ₂ = Ψ₃ = Ψ₄ = 0`.

* `soft_excluded`: a point with `‖t‖ ≤ ‖D‖ < 1` is not soft, `‖X − τB‖ = 1`. A soft point
  (`Z = b τB − h` small, `h = a + X`) has `‖D‖ < ‖t‖` by Theorem 24.1
  (`Soft24.soft_point_reduction`, with `π = τ` and `V = 1`).
* `mid_reduced`: at such a point, with `T = t/D` and `S = (XY − 1)/D`, the reduced leading
  equations hold: `S X + T (p − 2qX + gX²) ≡ X` and `R′ⱼ(pT, qT, gT, S; X, τB) ≡ 0` for
  `j = 2, 3, 4` (`mid_forms`, and `Rⱼ ≡ (X − τB)² R′ⱼ` by `redChk_ok`).

What remains of the rows `0 < v(D) ≤ k` is the solution set of the reduced system over `𝔽₇`,
one pair of directions at a time.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.Lemma223 NahmDR.BP

namespace NahmDR.Ent24

section Place

variable {t p q g B C X Y τ : C7}

set_option maxHeartbeats 1000000 in
/-- **No soft point with `‖t‖ ≤ ‖D‖ < 1`** (Theorem 24.1). -/
theorem soft_excluded (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (ip : ‖p‖ ≤ 1) (iq : ‖q‖ ≤ 1)
    (ig : ‖g‖ ≤ 1) (hC : τ * C = 1) (hτ : ‖τ‖ < 1) (iB : ‖τ * B‖ ≤ 1) (hX : ‖X‖ = 1)
    (hX1 : ‖1 + X‖ = 1)
    (hΨ : ∀ j ∈ [2, 3, 4], Psi (t * p) (1 + t * q) (t * g) B C X Y j = 0)
    (hlow : ‖t‖ ≤ ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖)
    (hup : ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖ < 1) : ‖X - τ * B‖ = 1 := by
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have ile : ‖X - τ * B‖ ≤ 1 := Frob24.le_sub hX.le iB
  by_contra hcon
  have hs : ‖X - τ * B‖ < 1 := lt_of_le_of_ne ile hcon
  obtain ⟨D, hDd⟩ : ∃ D : C7, D = hessDet (t * p) (1 + t * q) (t * g) X Y := ⟨_, rfl⟩
  rw [← hDd] at hlow hup
  have hD0 : D ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le htpos hlow)
  have sa : ‖t * p‖ < 1 := lt_of_le_of_lt (Frob24.mul_small le_rfl ip) ht
  -- `h = a + X`
  have hh : ‖t * p + X‖ = 1 := by
    refine Cen22.unit_of_cong hX ?_
    have e : t * p + X - X = t * p := by ring
    rw [e]
    exact sa
  have hh1 : ‖1 + (t * p + X)‖ = 1 := by
    refine Cen22.unit_of_cong hX1 ?_
    have e : 1 + (t * p + X) - (1 + X) = t * p := by ring
    rw [e]
    exact sa
  have hh0 : t * p + X ≠ 0 := Val7.ne_zero_of_unit hh
  have hτ0 : τ ≠ 0 := left_ne_zero_of_mul_eq_one hC
  -- `Z = b τB − h`
  have hZ : ‖(1 + t * q) * (τ * B) - (t * p + X)‖ < 1 := by
    have e : (1 + t * q) * (τ * B) - (t * p + X) =
        t * (q * (τ * B)) - t * p - (X - τ * B) := by ring
    rw [e]
    refine Frob24.lt_sub (Frob24.lt_sub ?_ sa) hs
    exact lt_of_le_of_lt (Frob24.mul_small le_rfl (Cubic22.i_mul iq iB)) ht
  have hXe : X = t * p + X - t * p := by ring
  have hYe : Y = ((1 + t * q) ^ 2 + D) * (t * p + X)⁻¹ - t * g := by
    have e : (1 + t * q) ^ 2 + D = (t * p + X) * (t * g + Y) := by
      rw [hDd]
      unfold hessDet
      ring
    have e2 : ((1 + t * q) ^ 2 + D) * (t * p + X)⁻¹ = t * g + Y := by
      rw [e, mul_comm, ← mul_assoc, inv_mul_cancel₀ hh0, one_mul]
    rw [e2]
    ring
  have hBe : B * ((1 + t * q) * τ) = ((1 + t * q) * (τ * B) - (t * p + X)) + (t * p + X) * 1 := by
    ring
  have hCe : C * τ = 1 := by
    rw [mul_comm]
    exact hC
  have ha : ‖t * p‖ ≤ ‖t‖ := Frob24.mul_small le_rfl ip
  have hb : ‖1 + t * q - 1‖ ≤ ‖t‖ := by
    have e : 1 + t * q - 1 = t * q := by ring
    rw [e]
    exact Frob24.mul_small le_rfl iq
  have hd : ‖t * g‖ ≤ ‖t‖ := Frob24.mul_small le_rfl ig
  have hΨ' : ∀ j ∈ [2, 3, 4], Psi (t * p) (1 + t * q) (t * g) B C X Y j = 0 := hΨ
  have hfin := (soft_point_reduction htpos ht ha hb hd hh hh1 norm_one hD0 hup hτ0 hτ hZ hXe hYe
    hBe hCe hΨ').1
  exact absurd hlow (not_le.mpr hfin)

set_option maxHeartbeats 1000000 in
/-- **The reduced leading equations at a place with `‖t‖ ≤ ‖D‖ < 1`**, for all directions. -/
theorem mid_reduced (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (ip : ‖p‖ ≤ 1) (iq : ‖q‖ ≤ 1)
    (ig : ‖g‖ ≤ 1) (hC : τ * C = 1) (hτ : ‖τ‖ < 1) (iB : ‖τ * B‖ ≤ 1) (hX : ‖X‖ = 1)
    (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1)
    (hΨ : ∀ j ∈ [2, 3, 4], Psi (t * p) (1 + t * q) (t * g) B C X Y j = 0)
    (hlow : ‖t‖ ≤ ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖)
    (hup : ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖ < 1) :
    ‖X - τ * B‖ = 1 ∧
    ∃ T S : C7, T * hessDet (t * p) (1 + t * q) (t * g) X Y = t ∧
      S * hessDet (t * p) (1 + t * q) (t * g) X Y = X * Y - 1 ∧ ‖T‖ ≤ 1 ∧ ‖S‖ ≤ 1 ∧
      ‖S * X + T * (p - 2 * q * X + g * X ^ 2) - X‖ < 1 ∧
      ∀ j ∈ [2, 3, 4],
        ‖eval (ptK (p * T) (q * T) (g * T) S (hessDet (t * p) (1 + t * q) (t * g) X Y) Y X
          (τ * B) 0 X⁻¹) (Rr j)‖ < 1 := by
  have hsoft : ‖X - τ * B‖ = 1 := soft_excluded ht0 ht ip iq ig hC hτ iB hX hX1 hΨ hlow hup
  obtain ⟨T, S, hTD, hSD, iT, iS, hG, hR⟩ := mid_forms ht0 ht ip iq ig hC hτ iB hX hY hlow hup
  refine ⟨hsoft, T, S, hTD, hSD, iT, iS, hG, ?_⟩
  intro j hj
  have hj' : j = 2 ∨ j = 3 ∨ j = 4 := by simpa using hj
  have hRg := hR j hj' (hΨ j hj)
  obtain ⟨w, hw⟩ : ∃ w : ℕ → C7, w = ptK (p * T) (q * T) (g * T) S
      (hessDet (t * p) (1 + t * q) (t * g) X Y) Y X (τ * B) 0 X⁻¹ := ⟨_, rfl⟩
  rw [← hw] at hRg ⊢
  have hXi : ‖X⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, hX, inv_one])
  have i0 : ‖(0 : C7)‖ ≤ 1 := by
    rw [norm_zero]
    exact zero_le_one
  have iw : ∀ k, ‖w k‖ ≤ 1 := by
    rw [hw]
    exact ptK_int (Cubic22.i_mul ip iT) (Cubic22.i_mul iq iT) (Cubic22.i_mul ig iT) iS hup.le
      hY.le hX.le iB i0 hXi
  have w6 : w 6 = X := congrFun hw 6
  have w7 : w 7 = τ * B := congrFun hw 7
  -- the factorization modulo `7`
  have h0 : redChk = true := redChk_ok
  unfold redChk at h0
  rw [Bool.and_eq_true] at h0
  have he : redOne j = true := List.all_eq_true.mp h0.1 j hj
  simp only [redOne, Bool.and_eq_true] at he
  have a := Deriv7.norm_eval_small iw _ he.2
  rw [eval_normalize, eval_sub, eval_mul, eval_pow] at a
  have es : eval w softF = w 6 - w 7 := by
    unfold softF
    rw [eval_sub, eval_xA, eval_xA]
  rw [es, w6, w7] at a
  have a2 : ‖(X - τ * B) ^ 2 * eval w (Rr j)‖ < 1 := small_of_sub hRg a
  have hU : ‖(X - τ * B) ^ 2‖ = 1 := by rw [norm_pow, hsoft, one_pow]
  rw [norm_mul, hU, one_mul] at a2
  exact a2

end Place

end NahmDR.Ent24
