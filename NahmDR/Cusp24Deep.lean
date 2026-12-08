import NahmDR.Cusp24
import NahmDR.End24d
import NahmDR.UCapFacts

/-!
# The rank-one cusp of the zero-cubic rows: deep places with integral shifts

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 20.1 and
Lemma 15.9 (row `R1.int`). In the situation of `End24.Deep` (a deep place over the rank-one
cusp, `a = t(z² + ε)`, `b = 1 + tz`, `d = t`) with `ε ∈ 7ℤ₇`, `7`-integral rational shifts,
`v(r) ≥ -v(t)`, `D ≠ 0`, `λ₁ = r` and `λ₃ = 0`, there is no place with `v(w) > 0`
(`deep_int_excl`): the endpoint gap gives `v(w) ≥ 1/2` (`End24.endpoint_gap_int`), so
`h = a + X` lies in the class of `z` modulo `7^{1/2}`, `‖D‖ < ‖t‖`, and `cusp_false` applies.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22

namespace NahmDR.Cusp24

/-- The residue of a `7`-integral rational number. -/
theorem rat_cls {a : ℚ} (ha : ‖(a : C7)‖ ≤ 1) :
    ∃ n : ℕ, n < 7 ∧ ‖(a : C7) - (n : C7)‖ ≤ 7⁻¹ := by
  obtain ⟨n, hn, h⟩ := UCap.exists_res ha
  refine ⟨n, hn, ?_⟩
  have e : ((a - (n : ℚ) : ℚ) : C7) = (a : C7) - (n : C7) := by
    rw [Rat.cast_sub, Rat.cast_natCast]
  have h' : ‖((a - (n : ℚ) : ℚ) : C7)‖ < 1 := by
    rw [e]
    exact h
  have h7 := Val7.rat_small h'
  rw [e] at h7
  exact h7

/-- **No deep place for integral shifts and `v(r) ≥ -v(t)`** (Section 20.1). -/
theorem deep_int_excl {tq zq εq : ℚ} {m : ℕ} {α β δ : ℤ} {x y : C7}
    (D : End24.Deep tq zq εq m α β δ x y) (hε : ‖(εq : C7)‖ < 1) (Bq Cq rq : ℚ)
    (hB : ‖(Bq : C7)‖ ≤ 1) (hC : ‖(Cq : C7)‖ ≤ 1) (hr : ‖(tq : C7) * (rq : C7)‖ ≤ 1)
    (hD0 : hessDet ((tq : C7) * ((zq : C7) ^ 2 + (εq : C7))) (1 + (tq : C7) * (zq : C7))
      (tq : C7) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hlam1 : lam ((tq : C7) * ((zq : C7) ^ 2 + (εq : C7))) (1 + (tq : C7) * (zq : C7)) (tq : C7)
      (Bq : C7) (Cq : C7) (x / (1 - x)) (y / (1 - y)) 1 = (rq : C7))
    (hlam3 : lam ((tq : C7) * ((zq : C7) ^ 2 + (εq : C7))) (1 + (tq : C7) * (zq : C7)) (tq : C7)
      (Bq : C7) (Cq : C7) (x / (1 - x)) (y / (1 - y)) 3 = 0)
    (hw : ‖x / (1 - x) - (zq : C7)‖ < 1) : False := by
  have hgap := End24.endpoint_gap_int D hε Bq Cq rq hB hC hD0 hlam1 hw
  have ht0 : (tq : C7) ≠ 0 := Val7.rat_ne_zero D.ht0
  have ht : ‖(tq : C7)‖ ≤ 7⁻¹ := Val7.rat_small D.ht
  have nt1 : ‖(tq : C7)‖ ≤ 1 := ht.trans (by norm_num)
  have hε7 : ‖(εq : C7)‖ ≤ 7⁻¹ := Val7.rat_small hε
  have h1x : 1 - x ≠ 0 := Val7.ne_zero_of_unit D.u1x
  have h1y : 1 - y ≠ 0 := Val7.ne_zero_of_unit D.u1y
  -- the letters
  obtain ⟨X, hXd⟩ : ∃ X : C7, X = x / (1 - x) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : C7, Y = y / (1 - y) := ⟨_, rfl⟩
  rw [← hXd] at hgap hw hD0 hlam1 hlam3
  rw [← hYd] at hD0 hlam1 hlam3
  have hX' : X * (1 - x) = x := by
    rw [hXd]
    exact div_mul_cancel₀ x h1x
  have hY' : Y * (1 - y) = y := by
    rw [hYd]
    exact div_mul_cancel₀ y h1y
  have uX : ‖X‖ = 1 := by rw [hXd, norm_div, D.ux, D.u1x, div_one]
  have eXY : (X * Y - 1) * ((1 - x) * (1 - y)) = x + y - 1 := by
    linear_combination (Y * (1 - y)) * hX' + x * hY'
  have nXY : ‖X * Y - 1‖ = ‖x + y - 1‖ := by
    rw [← eXY, norm_mul, norm_mul, D.u1x, D.u1y, mul_one, mul_one]
  have nσ : ‖X * Y - 1‖ < ‖(tq : C7)‖ := by
    rw [nXY]
    exact D.hσ
  obtain ⟨w, hwd⟩ : ∃ w : C7, w = X - (zq : C7) := ⟨_, rfl⟩
  rw [← hwd] at hgap hw
  -- `‖D‖ < ‖t‖`
  have eXD : X * hessDet ((tq : C7) * ((zq : C7) ^ 2 + (εq : C7))) (1 + (tq : C7) * (zq : C7))
      (tq : C7) X Y = (tq : C7) * (w * w + (1 + (tq : C7) * X) * (εq : C7)) +
        (X + (tq : C7) * ((zq : C7) ^ 2 + (εq : C7))) * (X * Y - 1) := by
    rw [hwd, hessDet]
    ring
  have hDt : ‖hessDet ((tq : C7) * ((zq : C7) ^ 2 + (εq : C7))) (1 + (tq : C7) * (zq : C7))
      (tq : C7) X Y‖ < ‖(tq : C7)‖ := by
    have tpos : 0 < ‖(tq : C7)‖ := norm_pos_iff.mpr ht0
    have a1 : ‖w * w + (1 + (tq : C7) * X) * (εq : C7)‖ < 1 := by
      refine FlatExtra.nlt_add ?_ ?_
      · rw [norm_mul]
        calc ‖w‖ * ‖w‖ < 1 * 1 := mul_lt_mul'' hw hw (norm_nonneg _) (norm_nonneg _)
          _ = 1 := one_mul 1
      · have c : ‖1 + (tq : C7) * X‖ ≤ 1 := FlatExtra.nle_add n_one (nmul nt1 uX.le)
        rw [norm_mul]
        calc ‖1 + (tq : C7) * X‖ * ‖(εq : C7)‖ ≤ 1 * ‖(εq : C7)‖ :=
              mul_le_mul_of_nonneg_right c (norm_nonneg _)
          _ = ‖(εq : C7)‖ := one_mul _
          _ < 1 := hε
    have a2 : ‖(tq : C7) * (w * w + (1 + (tq : C7) * X) * (εq : C7))‖ < ‖(tq : C7)‖ := by
      rw [norm_mul]
      calc ‖(tq : C7)‖ * ‖w * w + (1 + (tq : C7) * X) * (εq : C7)‖ < ‖(tq : C7)‖ * 1 :=
            mul_lt_mul_of_pos_left a1 tpos
        _ = ‖(tq : C7)‖ := mul_one _
    have nz2 : ‖(zq : C7) ^ 2‖ ≤ 1 := le_of_eq (by rw [norm_pow, D.uz, one_pow])
    have c : ‖X + (tq : C7) * ((zq : C7) ^ 2 + (εq : C7))‖ ≤ 1 :=
      FlatExtra.nle_add uX.le (nmul nt1 (FlatExtra.nle_add nz2 hε.le))
    have a3 : ‖(X + (tq : C7) * ((zq : C7) ^ 2 + (εq : C7))) * (X * Y - 1)‖ < ‖(tq : C7)‖ := by
      rw [norm_mul]
      calc ‖X + (tq : C7) * ((zq : C7) ^ 2 + (εq : C7))‖ * ‖X * Y - 1‖ ≤ 1 * ‖X * Y - 1‖ :=
            mul_le_mul_of_nonneg_right c (norm_nonneg _)
        _ = ‖X * Y - 1‖ := one_mul _
        _ < ‖(tq : C7)‖ := nσ
    have a4 : ‖X * hessDet ((tq : C7) * ((zq : C7) ^ 2 + (εq : C7)))
        (1 + (tq : C7) * (zq : C7)) (tq : C7) X Y‖ < ‖(tq : C7)‖ := by
      rw [eXD]
      exact FlatExtra.nlt_add a2 a3
    rw [norm_mul, uX, one_mul] at a4
    exact a4
  -- the classes
  obtain ⟨H, hH7, hHz⟩ := rat_cls D.uz.le
  obtain ⟨Bb, hBb, hBc⟩ := rat_cls hB
  obtain ⟨Cb, hCb, hCc⟩ := rat_cls hC
  have hH0 : H ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, sub_zero, D.uz] at hHz
    norm_num at hHz
  have hH6 : H ≠ 6 := by
    intro h6
    rw [h6] at hHz
    have e : 1 + (zq : C7) = (zq : C7) - ((6 : ℕ) : C7) + 7 := by
      push_cast
      ring
    have n7 : ‖(7 : C7)‖ ≤ 7⁻¹ := le_of_eq C7.norm_seven
    have c := FlatExtra.nle_add hHz n7
    rw [← e, D.uz1] at c
    norm_num at c
  have hH : H ∈ [1, 2, 3, 4, 5] := by
    have h1 : H = 1 ∨ H = 2 ∨ H = 3 ∨ H = 4 ∨ H = 5 := by omega
    simpa using h1
  have hαc : ‖(zq : C7) ^ 2 + (εq : C7) - ((H * H : ℕ) : C7)‖ ≤ 7⁻¹ := by
    have e : (zq : C7) ^ 2 + (εq : C7) - ((H * H : ℕ) : C7) =
        ((zq : C7) - (H : C7)) * ((zq : C7) + (H : C7)) + (εq : C7) := by
      push_cast
      ring
    have c : ‖(zq : C7) + (H : C7)‖ ≤ 1 := FlatExtra.nle_add D.uz.le (FlatExtra.norm_nat_le H)
    have c2 : ‖((zq : C7) - (H : C7)) * ((zq : C7) + (H : C7))‖ ≤ 7⁻¹ := by
      rw [norm_mul]
      calc ‖(zq : C7) - (H : C7)‖ * ‖(zq : C7) + (H : C7)‖ ≤ 7⁻¹ * 1 :=
            mul_le_mul hHz c (norm_nonneg _) (by norm_num)
        _ = 7⁻¹ := mul_one _
    rw [e]
    exact FlatExtra.nle_add c2 hε7
  -- `h = a + X` is in the class of `z` modulo `7^{1/2}`
  have hη : ‖(tq : C7) * ((zq : C7) ^ 2 + (εq : C7)) + X - (H : C7)‖ ^ 2 ≤ 7⁻¹ := by
    obtain ⟨ρ, hρ0, hρ2⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ^ 2 = 7⁻¹ :=
      ⟨Real.sqrt 7⁻¹, Real.sqrt_nonneg _, Real.sq_sqrt (by norm_num)⟩
    have hρ1 : ρ ≤ 1 := by
      by_contra hc1
      have h2 : (1 : ℝ) ≤ ρ ^ 2 := one_le_pow₀ (not_le.mp hc1).le
      rw [hρ2] at h2
      norm_num at h2
    have h7ρ : (7⁻¹ : ℝ) ≤ ρ := by
      rw [← hρ2]
      calc ρ ^ 2 = ρ * ρ := sq ρ
        _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hρ1 hρ0
        _ = ρ := mul_one ρ
    have nw : ‖w‖ ≤ ρ := by
      by_contra hc
      have hc' : ρ < ‖w‖ := not_le.mp hc
      have h2 : ρ ^ 2 < ‖w‖ ^ 2 := pow_lt_pow_left₀ hc' hρ0 (by norm_num)
      rw [hρ2] at h2
      exact absurd hgap (not_le.mpr h2)
    have nz2 : ‖(zq : C7) ^ 2‖ ≤ 1 := le_of_eq (by rw [norm_pow, D.uz, one_pow])
    have nα : ‖(zq : C7) ^ 2 + (εq : C7)‖ ≤ 1 := FlatExtra.nle_add nz2 hε.le
    have nta : ‖(tq : C7) * ((zq : C7) ^ 2 + (εq : C7))‖ ≤ ρ :=
      ((nmul_r nα).trans ht).trans h7ρ
    have e : (tq : C7) * ((zq : C7) ^ 2 + (εq : C7)) + X - (H : C7) =
        (tq : C7) * ((zq : C7) ^ 2 + (εq : C7)) + w + ((zq : C7) - (H : C7)) := by
      rw [hwd]
      ring
    have c : ‖(tq : C7) * ((zq : C7) ^ 2 + (εq : C7)) + X - (H : C7)‖ ≤ ρ := by
      rw [e]
      exact FlatExtra.nle_add (FlatExtra.nle_add nta nw) (hHz.trans h7ρ)
    rw [← hρ2]
    exact pow_le_pow_left₀ (norm_nonneg _) c 2
  -- the two equations
  have h1 : Psi ((tq : C7) * ((zq : C7) ^ 2 + (εq : C7))) (1 + (tq : C7) * (zq : C7)) (tq : C7)
      (Bq : C7) (Cq : C7) X Y 1 = (rq : C7) * hessDet ((tq : C7) * ((zq : C7) ^ 2 + (εq : C7)))
        (1 + (tq : C7) * (zq : C7)) (tq : C7) X Y ^ 3 := by
    unfold Psi
    rw [hlam1]
    ring
  have h3 : Psi ((tq : C7) * ((zq : C7) ^ 2 + (εq : C7))) (1 + (tq : C7) * (zq : C7)) (tq : C7)
      (Bq : C7) (Cq : C7) X Y 3 = 0 := by
    unfold Psi
    rw [hlam3, mul_zero]
  exact cusp_false hH hBb hCb ht0 ht hHz hαc hBc hCc hη hD0 hDt hr h1 h3

end NahmDR.Cusp24
