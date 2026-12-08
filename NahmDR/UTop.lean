import NahmDR.UTopData
import NahmDR.UPlace

/-!
# The residue equations at a determinant-unit place

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section "The
determinant-unit part", the residue census, in the case `v₇(h) > 0`, `τ ∈ ℤ₇`.

**Top forms (`upoint_top`).** At a point with `X, Y, τ` integral and `‖h‖ < 1` and shifts of norm
at most `b > 1`, `‖Ψⱼ - mainⱼ‖ < b^{j+1}` for `j = 1, 2, 3`, with `mainⱼ` the top shift forms at
`h = 0` (`UTopData`). This is `UTopData.rem12_ok`, `rem3_ok` and a term-by-term bound.

**Residue equations (`upoint_residue`).** At a `U` point (`X, 1 + X, Y, 1 + Y, τ + Y` units) with
`‖B‖ = ‖C‖ > 1`, `λ₁ = r` and `λ₂ = λ₃ = 0`, put `p = 1/(1 + X)`, `q = 1/(τ + Y)`, `t = C/B` and
`ρ = r/B²`. Then modulo the maximal ideal

  `p + t²q = 2ρ`,
  `p(p - 1) = t³ q (qτ - 1)(qτ - q - 1)`,
  `2p - 1 + t(3τ²q² - 3τq² - 4τq + 2q + 1) = 0`.

The first comes from `Ψ₁ = D³r` (with `D ≡ (1 + X)(τ + Y)`), the second from `Ψ₂ = 0`, and the
third from `Ψ₃ = 0` after removing the unit factor `p(p - 1)` with the help of the second.
-/

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Depth11 NahmDR.Shift11
  NahmDR.Chart1 NahmDR.Chart2 NahmDR.Thm1114 NahmDR.Ncap NahmDR.Units7 NahmDR.Excl7
  NahmDR.Calc NahmDR.QPoly NahmDR.UData NahmDR.UPlace NahmDR.UTopData

namespace NahmDR.UTop

/-! ## Term bounds -/

theorem norm_coeff_le {c : ℚ} (hc : ¬ 7 ∣ c.den) : ‖algebraMap ℚ C7 c‖ ≤ 1 := by
  rw [algebraMap_F, ← map_ratCast ιQ, norm_ιQ]
  exact Padic.norm_rat_le_one hc

section Bounds

variable {w : ℕ → C7} {b : ℝ}

theorem norm_evalMonAux_bc (hb : 1 ≤ b) (hw : ∀ k, ‖w k‖ ≤ if k = 6 ∨ k = 7 then b else 1) :
    ∀ (m : Mon) (i : ℕ), ‖evalMonAux w i m‖ ≤ b ^ bcDeg i m
  | [], i => by simp [evalMonAux, bcDeg]
  | e :: es, i => by
    rw [evalMonAux, bcDeg, norm_mul, norm_pow, pow_add]
    refine mul_le_mul ?_ (norm_evalMonAux_bc hb hw es (i + 1)) (norm_nonneg _)
      (pow_nonneg (by linarith) _)
    have hwi := hw i
    by_cases hi : i = 6 ∨ i = 7
    · rw [if_pos hi] at hwi ⊢
      exact pow_le_pow_left₀ (norm_nonneg _) hwi e
    · rw [if_neg hi] at hwi ⊢
      rw [pow_zero]
      exact pow_le_one₀ (norm_nonneg _) hwi

theorem norm_evalMonAux_h (hb : 1 ≤ b) (hw : ∀ k, ‖w k‖ ≤ if k = 6 ∨ k = 7 then b else 1) :
    ∀ (m : Mon) (i : ℕ), 1 ≤ hDeg i m → ‖evalMonAux w i m‖ ≤ ‖w 4‖ * b ^ bcDeg i m
  | [], i, h => by simp [hDeg] at h
  | e :: es, i, h => by
    rw [hDeg] at h
    rw [evalMonAux, bcDeg, norm_mul, norm_pow, pow_add]
    have hb0 : 0 ≤ b := by linarith
    have hwi := hw i
    have k1 : ‖w i‖ ^ e ≤ b ^ (if i = 6 ∨ i = 7 then e else 0) := by
      by_cases hi : i = 6 ∨ i = 7
      · rw [if_pos hi] at hwi ⊢
        exact pow_le_pow_left₀ (norm_nonneg _) hwi e
      · rw [if_neg hi] at hwi ⊢
        rw [pow_zero]
        exact pow_le_one₀ (norm_nonneg _) hwi
    have e46 : ¬ ((4 : ℕ) = 6 ∨ (4 : ℕ) = 7) := by decide
    by_cases h4 : i = 4 ∧ 1 ≤ e
    · obtain ⟨rfl, he⟩ := h4
      have hw4 : ‖w 4‖ ≤ 1 := by
        have k := hw 4
        rwa [if_neg e46] at k
      have k2 := norm_evalMonAux_bc hb hw es (4 + 1)
      rw [if_neg e46, pow_zero, one_mul]
      exact mul_le_mul (pow_le_of_le_one (norm_nonneg _) hw4 (by omega)) k2 (norm_nonneg _)
        (norm_nonneg _)
    · have h' : 1 ≤ hDeg (i + 1) es := by
        by_cases hi : i = 4
        · rw [if_pos hi] at h
          have he : e = 0 := by
            by_contra hne
            exact h4 ⟨hi, Nat.one_le_iff_ne_zero.mpr hne⟩
          omega
        · rw [if_neg hi] at h
          omega
      have ih := norm_evalMonAux_h hb hw es (i + 1) h'
      calc ‖w i‖ ^ e * ‖evalMonAux w (i + 1) es‖
          ≤ b ^ (if i = 6 ∨ i = 7 then e else 0) * (‖w 4‖ * b ^ bcDeg (i + 1) es) :=
            mul_le_mul k1 ih (norm_nonneg _) (pow_nonneg hb0 _)
        _ = ‖w 4‖ * (b ^ (if i = 6 ∨ i = 7 then e else 0) * b ^ bcDeg (i + 1) es) := by ring

/-- **A remainder `Δⱼ` is smaller than `b^{j+1}`.** -/
theorem norm_eval_rem_lt {j : ℕ} (hb : 1 < b)
    (hw : ∀ k, ‖w k‖ ≤ if k = 6 ∨ k = 7 then b else 1) (h4 : ‖w 4‖ < 1) :
    ∀ p : QPoly, p.all (remOK j) = true → ‖eval w p‖ < b ^ (j + 1)
  | [], _ => by
    rw [eval_nil, norm_zero]
    exact pow_pos (by linarith) _
  | (m, c) :: p, hp => by
    rw [List.all_cons, Bool.and_eq_true] at hp
    obtain ⟨ht, hp⟩ := hp
    rw [eval_cons]
    refine ultra_add_lt ?_ (norm_eval_rem_lt hb hw h4 p hp)
    simp only [remOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
    obtain ⟨hc, hdeg⟩ := ht
    rw [norm_mul]
    have hc1 := norm_coeff_le hc
    have hb0 : 0 < b := by linarith
    rcases hdeg with hd | ⟨hd, hh⟩
    · have k : ‖evalMon w m‖ ≤ b ^ bcDeg 0 m := norm_evalMonAux_bc hb.le hw m 0
      calc ‖algebraMap ℚ C7 c‖ * ‖evalMon w m‖ ≤ 1 * b ^ bcDeg 0 m :=
            mul_le_mul hc1 k (norm_nonneg _) zero_le_one
        _ ≤ 1 * b ^ j := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le hd) zero_le_one
        _ < b ^ (j + 1) := by
          rw [one_mul]
          exact pow_lt_pow_right₀ hb (Nat.lt_succ_self j)
    · have k : ‖evalMon w m‖ ≤ ‖w 4‖ * b ^ bcDeg 0 m := norm_evalMonAux_h hb.le hw m 0 hh
      calc ‖algebraMap ℚ C7 c‖ * ‖evalMon w m‖ ≤ 1 * (‖w 4‖ * b ^ bcDeg 0 m) :=
            mul_le_mul hc1 k (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖w 4‖ * b ^ (j + 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le hd) (norm_nonneg _))
              zero_le_one
        _ < b ^ (j + 1) := by
          rw [one_mul]
          exact mul_lt_of_lt_one_left (pow_pos hb0 _) h4

end Bounds

/-! ## The top forms at a point -/

theorem wU_bc {X Y h τ B C : C7} {b : ℝ} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1)
    (hh : ‖h‖ ≤ 1) (hτ : ‖τ‖ ≤ 1) (hB : ‖B‖ ≤ b) (hC : ‖C‖ ≤ b) :
    ∀ k, ‖wU X Y h τ B C k‖ ≤ if k = 6 ∨ k = 7 then b else 1 := by
  intro k
  rcases Nat.lt_or_ge k 8 with hk | hk
  · interval_cases k <;> simp [wU, hX, hY, hh, hτ, hB, hC]
  · have k2 : k ≠ 2 := by omega
    have k3 : k ≠ 3 := by omega
    have k4 : k ≠ 4 := by omega
    have k5 : k ≠ 5 := by omega
    have k6 : k ≠ 6 := by omega
    have k7 : k ≠ 7 := by omega
    simp [wU, k2, k3, k4, k5, k6, k7]

/-- **`Ψⱼ` is its top form at `h = 0` up to less than `b^{j+1}`.** -/
theorem upoint_top {X Y h τ B C : C7} {b : ℝ} (hb : 1 < b) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1)
    (hh : ‖h‖ < 1) (hτ : ‖τ‖ ≤ 1) (hB : ‖B‖ ≤ b) (hC : ‖C‖ ≤ b)
    (hD : hessDet 1 (-h) τ X Y ≠ 0) :
    ‖Psi 1 (-h) τ B C X Y 1 - (B ^ 2 * ((1 + X) ^ 2 * (τ + Y) ^ 3 / 2) +
        C ^ 2 * ((1 + X) ^ 3 * (τ + Y) ^ 2 / 2))‖ < b ^ 2 ∧
      ‖Psi 1 (-h) τ B C X Y 2 - (B ^ 3 * (-(X * (1 + X) ^ 4 * (τ + Y) ^ 6) / 6) +
        C ^ 3 * (-(Y * (1 + Y) * (1 + X) ^ 6 * (τ + Y) ^ 3) / 6))‖ < b ^ 3 ∧
      ‖Psi 1 (-h) τ B C X Y 3 - (B ^ 4 * (X * (X - 1) * (1 + X) ^ 6 * (τ + Y) ^ 9 / 24) +
        C ^ 4 * (-(Y * (1 + Y) * (τ - 2 * Y + 2 * τ * Y - Y ^ 2) * (1 + X) ^ 9 *
          (τ + Y) ^ 4) / 24))‖ < b ^ 4 := by
  have hw := wU_bc (B := B) (C := C) hX hY hh.le hτ hB hC
  have w2 : wU X Y h τ B C 2 = X := by simp [wU]
  have w3 : wU X Y h τ B C 3 = Y := by simp [wU]
  have w4 : wU X Y h τ B C 4 = h := by simp [wU]
  have w5 : wU X Y h τ B C 5 = τ := by simp [wU]
  have w6 : wU X Y h τ B C 6 = B := by simp [wU]
  have w7 : wU X Y h τ B C 7 = C := by simp [wU]
  have h4 : ‖wU X Y h τ B C 4‖ < 1 := by rw [w4]; exact hh
  obtain ⟨r1, r2⟩ := rem12_ok
  have r3 := rem3_ok
  -- the calculator's `Ψ₁, Ψ₂, Ψ₃`
  have e1 : eval (wU X Y h τ B C) (const 8 1) = 1 := by simp [eval_const]
  have e2 : eval (wU X Y h τ B C) (neg (var 8 4)) = -h := by simp [eval_neg, eval_var, wU]
  have e3 : eval (wU X Y h τ B C) (var 8 5) = τ := by simp [eval_var, wU]
  have e4 : eval (wU X Y h τ B C) (var 8 6) = B := by simp [eval_var, wU]
  have e5 : eval (wU X Y h τ B C) (var 8 7) = C := by simp [eval_var, wU]
  have e6 : eval (wU X Y h τ B C) (var 8 2) = X := by simp [eval_var, wU]
  have e7 : eval (wU X Y h τ B C) (var 8 3) = Y := by simp [eval_var, wU]
  have hD' : hessDet (eval (wU X Y h τ B C) (const 8 1)) (eval (wU X Y h τ B C) (neg (var 8 4)))
      (eval (wU X Y h τ B C) (var 8 5)) (eval (wU X Y h τ B C) (var 8 2))
      (eval (wU X Y h τ B C) (var 8 3)) ≠ 0 := by
    rw [e1, e2, e3, e6, e7]
    exact hD
  have hc1 := PsiL_correct (wU X Y h τ B C) 8 (const 8 1) (neg (var 8 4)) (var 8 5) (var 8 6)
    (var 8 7) (var 8 2) (var 8 3) (by decide) (by decide) (by decide) (by decide) 2 can_degAll
    hD' (j := 1) (by norm_num)
  have hc2 := PsiL_correct (wU X Y h τ B C) 8 (const 8 1) (neg (var 8 4)) (var 8 5) (var 8 6)
    (var 8 7) (var 8 2) (var 8 3) (by decide) (by decide) (by decide) (by decide) 2 can_degAll
    hD' (j := 2) le_rfl
  rw [e1, e2, e3, e4, e5, e6, e7] at hc1
  rw [e1, e2, e3, e4, e5, e6, e7] at hc2
  have hc1' : eval (wU X Y h τ B C) (get canPsi 1) = Psi 1 (-h) τ B C X Y 1 := hc1
  have hc2' : eval (wU X Y h τ B C) (get canPsi 2) = Psi 1 (-h) τ B C X Y 2 := hc2
  have hc3 := TData.psi3_eval (wU X Y h τ B C) (by rw [w2, w3, w4, w5]; exact hD)
  rw [w2, w3, w4, w5, w6, w7] at hc3
  -- the main terms
  have m1 : eval (wU X Y h τ B C) main1 = B ^ 2 * ((1 + X) ^ 2 * (τ + Y) ^ 3 / 2) +
      C ^ 2 * ((1 + X) ^ 3 * (τ + Y) ^ 2 / 2) := by
    simp only [main1, oneX, tauY, eval_add, eval_mul, eval_pow, eval_const, eval_var,
      algebraMap_F, w2, w3, w5, w6, w7]
    push_cast
    ring
  have m2 : eval (wU X Y h τ B C) main2 = B ^ 3 * (-(X * (1 + X) ^ 4 * (τ + Y) ^ 6) / 6) +
      C ^ 3 * (-(Y * (1 + Y) * (1 + X) ^ 6 * (τ + Y) ^ 3) / 6) := by
    simp only [main2, oneX, tauY, eval_add, eval_mul, eval_pow, eval_const, eval_var,
      algebraMap_F, w2, w3, w5, w6, w7]
    push_cast
    ring
  have m3 : eval (wU X Y h τ B C) main3 =
      B ^ 4 * (X * (X - 1) * (1 + X) ^ 6 * (τ + Y) ^ 9 / 24) +
        C ^ 4 * (-(Y * (1 + Y) * (τ - 2 * Y + 2 * τ * Y - Y ^ 2) * (1 + X) ^ 9 *
          (τ + Y) ^ 4) / 24) := by
    simp only [main3, oneX, tauY, q3, eval_add, eval_sub, eval_neg, eval_mul, eval_pow,
      eval_const, eval_var, algebraMap_F, w2, w3, w5, w6, w7]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · have k := norm_eval_rem_lt hb hw h4 _ r1
    rw [eval_sub, hc1', m1] at k
    exact k
  · have k := norm_eval_rem_lt hb hw h4 _ r2
    rw [eval_sub, hc2', m2] at k
    exact k
  · have k := norm_eval_rem_lt hb hw h4 _ r3
    rw [eval_sub, hc3, m3] at k
    exact k

/-! ## The residue equations -/

theorem norm_six : ‖(6 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 6) (by decide)

theorem norm_three_le : ‖(3 : C7)‖ ≤ 1 := by
  simpa using (C7.norm_natCast_eq_one (N := 3) (by decide)).le

theorem norm_four_le : ‖(4 : C7)‖ ≤ 1 := by
  simpa using (C7.norm_natCast_eq_one (N := 4) (by decide)).le

/-- **The three residue equations at a `U` point with a shift pole.** -/
theorem upoint_residue {X Y h τ B C r p q t ρ : C7} (hX : ‖X‖ = 1) (h1X : ‖1 + X‖ = 1)
    (hY : ‖Y‖ = 1) (hτY : ‖τ + Y‖ = 1) (hh : ‖h‖ < 1) (hτ : ‖τ‖ ≤ 1)
    (hD : hessDet 1 (-h) τ X Y ≠ 0) (hB : 1 < ‖B‖) (hBC : ‖C‖ = ‖B‖)
    (hl1 : lam 1 (-h) τ B C X Y 1 = r) (hl2 : lam 1 (-h) τ B C X Y 2 = 0)
    (hl3 : lam 1 (-h) τ B C X Y 3 = 0)
    (hp : p = (1 + X)⁻¹) (hq : q = (τ + Y)⁻¹) (ht : t = C / B) (hρ : ρ = r / B ^ 2) :
    ‖p + t ^ 2 * q - 2 * ρ‖ < 1 ∧
      ‖p * (p - 1) - t ^ 3 * q * (q * τ - 1) * (q * τ - q - 1)‖ < 1 ∧
      ‖2 * p - 1 + t * (3 * q ^ 2 * τ ^ 2 - 3 * q ^ 2 * τ - 4 * q * τ + 2 * q + 1)‖ < 1 := by
  obtain ⟨k1, k2, k3⟩ := upoint_top (b := ‖B‖) hB hX.le hY.le hh hτ le_rfl hBC.le hD
  have nB : 0 < ‖B‖ := by linarith
  have hB0 : B ≠ 0 := norm_pos_iff.mp nB
  have h1X0 : 1 + X ≠ 0 := fun e => by rw [e, norm_zero] at h1X; exact zero_ne_one h1X
  have hτY0 : τ + Y ≠ 0 := fun e => by rw [e, norm_zero] at hτY; exact zero_ne_one hτY
  have hC : C = t * B := by rw [ht, div_mul_cancel₀ C hB0]
  have hr : r = ρ * B ^ 2 := by rw [hρ, div_mul_cancel₀ r (pow_ne_zero 2 hB0)]
  have e1 : (1 + X) * p = 1 := by rw [hp, mul_inv_cancel₀ h1X0]
  have e2 : (τ + Y) * q = 1 := by rw [hq, mul_inv_cancel₀ hτY0]
  have nt : ‖t‖ = 1 := by rw [ht, norm_div, hBC, div_self nB.ne']
  have np : ‖p‖ = 1 := by rw [hp, norm_inv, h1X, inv_one]
  have nq : ‖q‖ = 1 := by rw [hq, norm_inv, hτY, inv_one]
  have mt : t ∈ O7 := mem_O7.mpr nt.le
  have mq : q ∈ O7 := mem_O7.mpr nq.le
  have mτ : τ ∈ O7 := mem_O7.mpr hτ
  have m2 : (2 : C7) ∈ O7 := mem_O7.mpr C7.norm_two.le
  have m3 : (3 : C7) ∈ O7 := mem_O7.mpr norm_three_le
  have m4 : (4 : C7) ∈ O7 := mem_O7.mpr norm_four_le
  -- `Ψ₂ = 0`
  have M2 : ‖-(X * (1 + X) ^ 4 * (τ + Y) ^ 6) / 6 +
      t ^ 3 * (-(Y * (1 + Y) * (1 + X) ^ 6 * (τ + Y) ^ 3) / 6)‖ < 1 := by
    have P2 : Psi 1 (-h) τ B C X Y 2 = 0 := by rw [Psi, hl2, mul_zero]
    have e : B ^ 3 * (-(X * (1 + X) ^ 4 * (τ + Y) ^ 6) / 6) +
        C ^ 3 * (-(Y * (1 + Y) * (1 + X) ^ 6 * (τ + Y) ^ 3) / 6) =
        B ^ 3 * (-(X * (1 + X) ^ 4 * (τ + Y) ^ 6) / 6 +
          t ^ 3 * (-(Y * (1 + Y) * (1 + X) ^ 6 * (τ + Y) ^ 3) / 6)) := by
      rw [hC]
      ring
    rw [P2, zero_sub, norm_neg, e, norm_mul, norm_pow] at k2
    exact lt_of_mul_lt_mul_left (k2.trans_eq (mul_one _).symm) (pow_nonneg nB.le 3)
  have T2 : p * (p - 1) - t ^ 3 * q * (q * τ - 1) * (q * τ - q - 1) =
      6 * p ^ 6 * q ^ 6 * (-(X * (1 + X) ^ 4 * (τ + Y) ^ 6) / 6 +
        t ^ 3 * (-(Y * (1 + Y) * (1 + X) ^ 6 * (τ + Y) ^ 3) / 6)) := by
    rw [hp, hq]
    field_simp
    ring
  have R2 : ‖p * (p - 1) - t ^ 3 * q * (q * τ - 1) * (q * τ - q - 1)‖ < 1 := by
    rw [T2, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_six, np, nq]
    simpa using M2
  -- `Ψ₃ = 0`
  have M3 : ‖X * (X - 1) * (1 + X) ^ 6 * (τ + Y) ^ 9 / 24 +
      t ^ 4 * (-(Y * (1 + Y) * (τ - 2 * Y + 2 * τ * Y - Y ^ 2) * (1 + X) ^ 9 *
        (τ + Y) ^ 4) / 24)‖ < 1 := by
    have P3 : Psi 1 (-h) τ B C X Y 3 = 0 := by rw [Psi, hl3, mul_zero]
    have e : B ^ 4 * (X * (X - 1) * (1 + X) ^ 6 * (τ + Y) ^ 9 / 24) +
        C ^ 4 * (-(Y * (1 + Y) * (τ - 2 * Y + 2 * τ * Y - Y ^ 2) * (1 + X) ^ 9 *
          (τ + Y) ^ 4) / 24) =
        B ^ 4 * (X * (X - 1) * (1 + X) ^ 6 * (τ + Y) ^ 9 / 24 +
          t ^ 4 * (-(Y * (1 + Y) * (τ - 2 * Y + 2 * τ * Y - Y ^ 2) * (1 + X) ^ 9 *
            (τ + Y) ^ 4) / 24)) := by
      rw [hC]
      ring
    rw [P3, zero_sub, norm_neg, e, norm_mul, norm_pow] at k3
    exact lt_of_mul_lt_mul_left (k3.trans_eq (mul_one _).symm) (pow_nonneg nB.le 4)
  have T3 : p * (p - 1) * (2 * p - 1) + t ^ 4 * q * (q * τ - 1) * (q * τ - q - 1) *
      (3 * q ^ 2 * τ ^ 2 - 3 * q ^ 2 * τ - 4 * q * τ + 2 * q + 1) =
      24 * p ^ 9 * q ^ 9 * (X * (X - 1) * (1 + X) ^ 6 * (τ + Y) ^ 9 / 24 +
        t ^ 4 * (-(Y * (1 + Y) * (τ - 2 * Y + 2 * τ * Y - Y ^ 2) * (1 + X) ^ 9 *
          (τ + Y) ^ 4) / 24)) := by
    rw [hp, hq]
    field_simp
    ring
  have R3' : ‖p * (p - 1) * (2 * p - 1) + t ^ 4 * q * (q * τ - 1) * (q * τ - q - 1) *
      (3 * q ^ 2 * τ ^ 2 - 3 * q ^ 2 * τ - 4 * q * τ + 2 * q + 1)‖ < 1 := by
    rw [T3, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, C7.norm_24, np, nq]
    simpa using M3
  -- remove `p(p - 1)`
  have np1 : ‖p - 1‖ = 1 := by
    have e : p - 1 = -X * p := by linear_combination e1
    rw [e, norm_mul, norm_neg, hX, np, one_mul]
  have nP : ‖3 * q ^ 2 * τ ^ 2 - 3 * q ^ 2 * τ - 4 * q * τ + 2 * q + 1‖ ≤ 1 :=
    mem_O7.mp (add_mem (add_mem (sub_mem (sub_mem
      (mul_mem (mul_mem m3 (pow_mem mq 2)) (pow_mem mτ 2))
      (mul_mem (mul_mem m3 (pow_mem mq 2)) mτ)) (mul_mem (mul_mem m4 mq) mτ))
      (mul_mem m2 mq)) (one_mem O7))
  have R3 : ‖2 * p - 1 + t * (3 * q ^ 2 * τ ^ 2 - 3 * q ^ 2 * τ - 4 * q * τ + 2 * q + 1)‖ < 1 := by
    have e : p * (p - 1) * (2 * p - 1 + t * (3 * q ^ 2 * τ ^ 2 - 3 * q ^ 2 * τ - 4 * q * τ +
        2 * q + 1)) =
        (p * (p - 1) * (2 * p - 1) + t ^ 4 * q * (q * τ - 1) * (q * τ - q - 1) *
          (3 * q ^ 2 * τ ^ 2 - 3 * q ^ 2 * τ - 4 * q * τ + 2 * q + 1)) +
        t * (3 * q ^ 2 * τ ^ 2 - 3 * q ^ 2 * τ - 4 * q * τ + 2 * q + 1) *
          (p * (p - 1) - t ^ 3 * q * (q * τ - 1) * (q * τ - q - 1)) := by ring
    have hlt : ‖p * (p - 1) * (2 * p - 1 + t * (3 * q ^ 2 * τ ^ 2 - 3 * q ^ 2 * τ -
        4 * q * τ + 2 * q + 1))‖ < 1 := by
      rw [e]
      refine ultra_add_lt R3' ?_
      rw [norm_mul, norm_mul, nt, one_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) nP).trans_lt R2
    rwa [norm_mul, norm_mul, np, np1, one_mul, one_mul] at hlt
  -- `Ψ₁ = D³ r`
  have hDD : hessDet 1 (-h) τ X Y = (1 + X) * (τ + Y) + -(h ^ 2) := by
    rw [hessDet]
    ring
  have nD0 : ‖(1 + X) * (τ + Y)‖ = 1 := by rw [norm_mul, h1X, hτY, one_mul]
  have nh2 : ‖-(h ^ 2)‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hh two_ne_zero
  have nD : ‖hessDet 1 (-h) τ X Y‖ = 1 := by
    rw [hDD, ultra_norm_add_of_lt (nh2.trans_eq nD0.symm), nD0]
  have P1 : Psi 1 (-h) τ B C X Y 1 = hessDet 1 (-h) τ X Y ^ 3 * r := by
    rw [Psi, hl1, Nat.mul_one]
  have S1 : ‖hessDet 1 (-h) τ X Y ^ 3 * ρ - ((1 + X) ^ 2 * (τ + Y) ^ 3 / 2 +
      t ^ 2 * ((1 + X) ^ 3 * (τ + Y) ^ 2 / 2))‖ < 1 := by
    have e : Psi 1 (-h) τ B C X Y 1 - (B ^ 2 * ((1 + X) ^ 2 * (τ + Y) ^ 3 / 2) +
        C ^ 2 * ((1 + X) ^ 3 * (τ + Y) ^ 2 / 2)) =
        B ^ 2 * (hessDet 1 (-h) τ X Y ^ 3 * ρ - ((1 + X) ^ 2 * (τ + Y) ^ 3 / 2 +
          t ^ 2 * ((1 + X) ^ 3 * (τ + Y) ^ 2 / 2))) := by
      rw [P1, hr, hC]
      ring
    rw [e, norm_mul, norm_pow] at k1
    exact lt_of_mul_lt_mul_left (k1.trans_eq (mul_one _).symm) (pow_nonneg nB.le 2)
  have nS : ‖(1 + X) ^ 2 * (τ + Y) ^ 3 / 2 + t ^ 2 * ((1 + X) ^ 3 * (τ + Y) ^ 2 / 2)‖ ≤ 1 := by
    refine ultra_add_le (le_of_eq ?_) (le_of_eq ?_)
    · simp [norm_div, norm_mul, norm_pow, h1X, hτY, C7.norm_two]
    · simp [norm_div, norm_mul, norm_pow, h1X, hτY, nt, C7.norm_two]
  have nρ : ‖ρ‖ ≤ 1 := by
    have e : hessDet 1 (-h) τ X Y ^ 3 * ρ = (hessDet 1 (-h) τ X Y ^ 3 * ρ -
        ((1 + X) ^ 2 * (τ + Y) ^ 3 / 2 + t ^ 2 * ((1 + X) ^ 3 * (τ + Y) ^ 2 / 2))) +
        ((1 + X) ^ 2 * (τ + Y) ^ 3 / 2 + t ^ 2 * ((1 + X) ^ 3 * (τ + Y) ^ 2 / 2)) := by ring
    have k := ultra_add_le S1.le nS
    rw [← e, norm_mul, norm_pow, nD, one_pow, one_mul] at k
    exact k
  have R1 : ‖p + t ^ 2 * q - 2 * ρ‖ < 1 := by
    -- `D₀³(p + t²q - 2ρ) = 2(S - D³ρ) + 2(D³ - D₀³)ρ`
    have e : ((1 + X) * (τ + Y)) ^ 3 * (p + t ^ 2 * q - 2 * ρ) =
        -(2 * (hessDet 1 (-h) τ X Y ^ 3 * ρ - ((1 + X) ^ 2 * (τ + Y) ^ 3 / 2 +
          t ^ 2 * ((1 + X) ^ 3 * (τ + Y) ^ 2 / 2)))) +
        2 * ρ * (-(h ^ 2)) * (hessDet 1 (-h) τ X Y ^ 2 +
          hessDet 1 (-h) τ X Y * ((1 + X) * (τ + Y)) + ((1 + X) * (τ + Y)) ^ 2) := by
      rw [hDD]
      linear_combination ((1 + X) ^ 2 * (τ + Y) ^ 3) * e1 +
        (t ^ 2 * (1 + X) ^ 3 * (τ + Y) ^ 2) * e2
    have nD3 : ‖hessDet 1 (-h) τ X Y ^ 2 + hessDet 1 (-h) τ X Y * ((1 + X) * (τ + Y)) +
        ((1 + X) * (τ + Y)) ^ 2‖ ≤ 1 := by
      refine ultra_add_le (ultra_add_le (le_of_eq ?_) (le_of_eq ?_)) (le_of_eq ?_)
      · rw [norm_pow, nD, one_pow]
      · rw [norm_mul, nD, nD0, one_mul]
      · rw [norm_pow, nD0, one_pow]
    have hlt : ‖((1 + X) * (τ + Y)) ^ 3 * (p + t ^ 2 * q - 2 * ρ)‖ < 1 := by
      rw [e]
      refine ultra_add_lt ?_ ?_
      · rw [norm_neg, norm_mul, C7.norm_two, one_mul]
        exact S1
      · rw [norm_mul, norm_mul, norm_mul, C7.norm_two, one_mul]
        calc ‖ρ‖ * ‖-(h ^ 2)‖ * ‖hessDet 1 (-h) τ X Y ^ 2 +
              hessDet 1 (-h) τ X Y * ((1 + X) * (τ + Y)) + ((1 + X) * (τ + Y)) ^ 2‖
            ≤ 1 * ‖-(h ^ 2)‖ * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right nρ (norm_nonneg _)) nD3 (norm_nonneg _)
                (by positivity)
          _ < 1 := by rw [one_mul, mul_one]; exact nh2
    rwa [norm_mul, norm_pow, nD0, one_pow, one_mul] at hlt
  exact ⟨R1, R2, R3⟩

end NahmDR.UTop
