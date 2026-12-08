import NahmDR.End24c
import NahmDR.M24Int

/-!
# The endpoint gap for integral shifts

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 15.9. In the
situation of `End24.Deep` with `7`-integral rational shifts `B, C` and a rational first
coefficient `λ₁ = r`: if `0 < v(w) < 1/2` for `w = x/(1 - x) - z`, then `v(w) = 1/(12·7^h)`
(`End24.depth`), the polynomial `M4` has the unique lowest packet `36 z³ (1 + z)² w²`
(`M24.case3`), and `M4 = 24 X t r Q³` with `v(Q) = 2 v(w)` gives `v(t r) = -4 v(w)`, which is
not an integer (`Ctx.case_int`). Hence `v(w) ≥ 1/2` (`endpoint_gap_int`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.FlatExtra NahmDR.ProdExtra NahmDR.Gauss7

open NahmDR.Cubic22 (i_add i_neg i_sub i_mul i_pow i_one n2 n3)

namespace NahmDR.End24

section Point

variable {z t ε wv S Y B C r : C7} {h n0 : ℕ}

/-- **Integral shifts.** `v(t r) = -4ρ` is not an integer. -/
theorem Ctx.case_int (K : Ctx z t ε wv S Y B C r h n0) (hB : ‖B‖ ≤ 1) (hC : ‖C‖ ≤ 1) (Rr : ℚ)
    (hRr : t * r = (Rr : C7)) : False := by
  obtain ⟨ρ, s, hρ, hs, hρ0, hρ1, hs2, hsn, hn⟩ := K.nums
  obtain ⟨nw0, nw1, n7, nS, nε⟩ := K.norms
  have hw0 := K.hw0
  have hw52 : ‖wv‖ ^ 5 < ‖wv‖ ^ 2 := pow_lt_pow_right_of_lt_one₀ nw0 nw1 (by norm_num)
  have h72 : 7⁻¹ < ‖wv‖ ^ 2 := lt_trans n7 hw52
  have hw41 : ‖wv‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) nw1.le
  have hw42 : ‖wv‖ ^ 4 ≤ ‖wv‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) nw1.le (by norm_num)
  have nS2 : ‖S‖ < ‖wv‖ ^ 2 := lt_of_lt_of_le nS hw42
  have nε2 : ‖ε‖ < ‖wv‖ ^ 2 :=
    lt_trans (lt_of_lt_of_le nε (mul_le_of_le_one_right (norm_nonneg _) hw41)) nS2
  have n1 : ‖(1 : C7)‖ = 1 := norm_one
  have nM := M24.case3 (q := 1) K.uz K.uz1 hw0 nw1 h72 (lt_of_le_of_lt K.nt h72) nε2 nS2 hB hC n1
  have hX0 : wv + z ≠ 0 := Val7.ne_zero_of_unit K.uX
  have hU : B = 1 * B := (one_mul B).symm
  have hV : C = 1 * C := (one_mul C).symm
  have h10 : (1 : C7) ≠ 0 := one_ne_zero
  rw [M24.M4_val K.ht0 h10 hX0 K.hY K.hD hU hV K.hlam] at nM
  have nQ := K.normQ
  obtain ⟨Q, hQ⟩ : ∃ Q : C7, Q =
      wv * wv + (1 + t * (wv + z)) * ε + (wv + z + t * (z * z + ε)) * S := ⟨_, rfl⟩
  rw [← hQ] at nM nQ
  have e : 24 * (1 : C7) ^ 2 * (wv + z) * t * r * Q ^ 3 =
      24 * ((wv + z) * ((Rr : C7) * Q ^ 3)) := by
    rw [← hRr]
    ring
  rw [e, norm_mul, norm_mul, norm_mul, norm_pow, nQ, C7.norm_24, K.uX, one_mul, one_mul] at nM
  -- `nM : ‖Rr‖ (‖w‖²)³ = ‖w‖²`
  have hRr0 : Rr ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, norm_zero, zero_mul] at nM
    exact (pow_pos nw0 2).ne nM
  have hRC : (Rr : C7) ≠ 0 := Val7.rat_ne_zero hRr0
  have e2 : ‖(Rr : C7)‖ * ‖wv‖ ^ 6 = ‖(1 : C7)‖ * ‖wv‖ ^ 2 := by
    rw [norm_one, one_mul, ← nM]
    ring
  have hv := val_of_norm hRC one_ne_zero hw0 e2
  rw [Val7.val_one, hρ] at hv
  push_cast at hv
  obtain ⟨n, hnR⟩ := Val7.val_rat hRr0
  rw [hnR] at hv
  have hc : (((-n : ℤ)) : ℝ) = 4 * ρ := by
    push_cast
    linarith
  exact no_int (by linarith) (by linarith) hc

end Point

/-! ## Lemma 15.9 -/

variable {tq zq εq : ℚ} {m : ℕ} {α β δ : ℤ} {x y : C7}

/-- **Lemma 15.9 (endpoint gap for integral shifts).** In the situation of `Deep`, with
`ε ∈ 7ℤ₇`, `7`-integral rational shifts `B, C`, `D ≠ 0` and a rational first coefficient
`λ₁ = r`: if `v(w) > 0` for `w = x/(1 - x) - z`, then `v(w) ≥ 1/2`. -/
theorem endpoint_gap_int (D : Deep tq zq εq m α β δ x y) (hε : ‖(εq : C7)‖ < 1) (Bq Cq rq : ℚ)
    (hB : ‖(Bq : C7)‖ ≤ 1) (hC : ‖(Cq : C7)‖ ≤ 1)
    (hD0 : hessDet ((tq : C7) * ((zq : C7) ^ 2 + (εq : C7))) (1 + (tq : C7) * (zq : C7))
      (tq : C7) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hlam : lam ((tq : C7) * ((zq : C7) ^ 2 + (εq : C7))) (1 + (tq : C7) * (zq : C7)) (tq : C7)
      (Bq : C7) (Cq : C7) (x / (1 - x)) (y / (1 - y)) 1 = (rq : C7))
    (hw : ‖x / (1 - x) - (zq : C7)‖ < 1) : ‖x / (1 - x) - (zq : C7)‖ ^ 2 ≤ 7⁻¹ := by
  by_contra hcon
  have hw2 : 7⁻¹ < ‖x / (1 - x) - (zq : C7)‖ ^ 2 := not_le.mp hcon
  obtain ⟨h, n0, hρ, hεq, vε, hs⟩ := depth D hε hw hw2
  have h1x : 1 - x ≠ 0 := Val7.ne_zero_of_unit D.u1x
  have h1y : 1 - y ≠ 0 := Val7.ne_zero_of_unit D.u1y
  have ht0 : (tq : C7) ≠ 0 := Val7.rat_ne_zero D.ht0
  -- the letters
  obtain ⟨X, hXd⟩ : ∃ X : C7, X = x / (1 - x) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : C7, Y = y / (1 - y) := ⟨_, rfl⟩
  rw [← hXd] at hρ hw hw2 hD0 hlam
  rw [← hYd] at hD0 hlam
  obtain ⟨wv, hwv⟩ : ∃ wv : C7, wv = X - (zq : C7) := ⟨_, rfl⟩
  rw [← hwv] at hρ hw hw2
  have eX : wv + (zq : C7) = X := by
    rw [hwv]
    ring
  rw [← eX] at hD0 hlam
  have hX' : X * (1 - x) = x := by
    rw [hXd]
    exact div_mul_cancel₀ x h1x
  have hY' : Y * (1 - y) = y := by
    rw [hYd]
    exact div_mul_cancel₀ y h1y
  have uX : ‖wv + (zq : C7)‖ = 1 := by
    rw [eX, hXd, norm_div, D.ux, D.u1x, div_one]
  have hw0 : wv ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw2
    norm_num at hw2
  -- `S = (XY - 1)/t`
  obtain ⟨S, hSd⟩ : ∃ S : C7, S = (X * Y - 1) / (tq : C7) := ⟨_, rfl⟩
  have eS : S * (tq : C7) = X * Y - 1 := by
    rw [hSd]
    exact div_mul_cancel₀ _ ht0
  have eXY : (X * Y - 1) * ((1 - x) * (1 - y)) = x + y - 1 := by
    linear_combination (Y * (1 - y)) * hX' + x * hY'
  have nSt : ‖S * (tq : C7)‖ = ‖x + y - 1‖ := by
    rw [eS, ← eXY, norm_mul, norm_mul, D.u1x, D.u1y, mul_one, mul_one]
  have hSt0 : S * (tq : C7) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at nSt
    exact D.hσ0 (norm_eq_zero.mp nSt.symm)
  have hS0 : S ≠ 0 := left_ne_zero_of_mul hSt0
  have vSt : Val7.val S + Val7.val (tq : C7) = Val7.val (x + y - 1) := by
    rw [← Val7.val_mul hS0 ht0]
    exact Val7.val_eq_of_norm_eq nSt
  have vS : Val7.val S = (n0 : ℝ) - (h : ℝ) - 5 / 12 - 1 / (12 * (7 : ℝ) ^ h) := by
    linarith
  have hs0 : 0 < Val7.val S := by
    have hlt := (Val7.val_lt_val ht0 D.hσ0).mpr D.hσ
    linarith
  have hY : (wv + (zq : C7)) * Y = 1 + (tq : C7) * S := by
    rw [eX]
    linear_combination (-1 : C7) * eS
  have K : Ctx (zq : C7) (tq : C7) (εq : C7) wv S Y (Bq : C7) (Cq : C7) (rq : C7) h n0 :=
    { uz := D.uz
      uz1 := D.uz1
      uX := uX
      ht0 := ht0
      nt := Val7.rat_small D.ht
      hε0 := Val7.rat_ne_zero hεq
      vε := vε
      hw0 := hw0
      vw := hρ
      hS0 := hS0
      vS := vS
      hs0 := hs0
      hY := hY
      hD := hD0
      hlam := hlam }
  have hRr : (tq : C7) * (rq : C7) = ((tq * rq : ℚ) : C7) := (Rat.cast_mul tq rq).symm
  exact K.case_int hB hC _ hRr

end NahmDR.End24
