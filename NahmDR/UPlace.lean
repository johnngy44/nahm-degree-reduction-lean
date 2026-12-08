import NahmDR.UData
import NahmDR.Excl7

/-!
# `U` places: the two shifts have the same pole

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), the lemma "An `N`
place and a `U` place cannot coexist" (`v₇(h) > 0`, `τ ∈ ℤ₇`).

At a `U` place the four letters and `D` are local units, so `X`, `1 + X`, `Y`, `1 + Y` and
`τ + Y` are units, `h` is small and every coefficient of `Ψ₁` and `Ψ₂` is integral
(`UData.lists_ok`; integral polynomials take integral values, `norm_eval_le_one`).

* `upoint_shift`: if one shift has strictly the larger pole, then `‖Ψ₂‖` is that pole cubed,
  because the axis coefficient `-X(1 + X)⁴(τ + Y)⁶/6` (or `-Y(1 + Y)(1 + X)⁶(τ + Y)³/6`) is a
  unit and every other term is smaller. So `λ₂ = 0` forces `‖B‖ = ‖C‖`.
* `upoint_psi1_le`: `‖Ψ₁‖ ≤ max(‖B‖, ‖C‖)²`, so `‖r‖ ≤ max(‖B‖, ‖C‖)²`.
* `no_nonunit_of_unit_place`: if `k = -min(v₇ B, v₇ C) > 0` and a `U` place exists, then
  `v₇(B) = v₇(C) = -k` and `v₇(r) ≥ -2k`, so by `Excl7.no_nonunit_of_shift_bounds` there is no
  nonunit place.
-/

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Depth11 NahmDR.Shift11
  NahmDR.Chart1 NahmDR.Chart2 NahmDR.Thm1114 NahmDR.Ncap NahmDR.Units7 NahmDR.Excl7
  NahmDR.Calc NahmDR.QPoly NahmDR.UData

namespace NahmDR.UPlace

/-! ## Integral polynomials take integral values -/

theorem norm_evalMonAux_le {w : ℕ → C7} {n : ℕ} (hw : ∀ i < n, ‖w i‖ ≤ 1) :
    ∀ (m : Mon) (i : ℕ), i + m.length ≤ n → ‖evalMonAux w i m‖ ≤ 1
  | [], _, _ => by simp [evalMonAux]
  | e :: es, i, h => by
    rw [List.length_cons] at h
    rw [evalMonAux, norm_mul, norm_pow]
    have hi : i < n := by omega
    have h' : (i + 1) + es.length ≤ n := by omega
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (hw i hi)) (norm_nonneg _)
      (norm_evalMonAux_le hw es (i + 1) h')

theorem norm_eval_le_one {w : ℕ → C7} {n : ℕ} (hw : ∀ i < n, ‖w i‖ ≤ 1) :
    ∀ p : QPoly, (∀ t ∈ p, ¬ 7 ∣ t.2.den) → (∀ t ∈ p, t.1.length ≤ n) → ‖eval w p‖ ≤ 1
  | [], _, _ => by simp
  | (m, c) :: p, hc, hl => by
    rw [eval_cons]
    have hc0 : ¬ 7 ∣ c.den := hc (m, c) (by simp)
    have hl0 : m.length ≤ n := hl (m, c) (by simp)
    have h1 : ‖algebraMap ℚ C7 c‖ ≤ 1 := by
      rw [algebraMap_F, ← map_ratCast ιQ, norm_ιQ]
      exact Padic.norm_rat_le_one hc0
    have h2 : ‖evalMon w m‖ ≤ 1 := norm_evalMonAux_le hw m 0 (by omega)
    have h3 := norm_eval_le_one hw p (fun t ht => hc t (by simp [ht]))
      (fun t ht => hl t (by simp [ht]))
    refine ultra_add_le ?_ h3
    rw [norm_mul]
    exact mul_le_one₀ h1 (norm_nonneg _) h2

theorem norm_eval_le_of_ok {w : ℕ → C7} (hw : ∀ i < 6, ‖w i‖ ≤ 1) {p : QPoly}
    (h7 : int7B p = true) (hl : len6B p = true) : ‖eval w p‖ ≤ 1 :=
  norm_eval_le_one hw p (fun t ht => by simpa using List.all_eq_true.mp h7 t ht)
    (fun t ht => by
      have e := List.all_eq_true.mp hl t ht
      simp only [decide_eq_true_eq] at e
      omega)

theorem norm_list_sum_le {α : Type*} {L : List α} {f : α → C7} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ m ∈ L, ‖f m‖ ≤ M) : ‖(L.map f).sum‖ ≤ M := by
  revert h
  induction L with
  | nil => intro _; simpa using hM
  | cons m L ih =>
    intro h
    rw [List.map_cons, List.sum_cons]
    exact ultra_add_le (h m (by simp)) (ih fun m' hm' => h m' (by simp [hm']))

/-! ## `Ψ₁` and `Ψ₂` at a point -/

/-- The point `(X, Y, h, τ, B, C)` in the variables `z₁ z₂ X Y h τ B C`. -/
noncomputable def wU (X Y h τ B C : C7) : ℕ → C7 := fun i =>
  if i = 2 then X else if i = 3 then Y else if i = 4 then h else if i = 5 then τ else
    if i = 6 then B else if i = 7 then C else 0

theorem wU_le {X Y h τ B C : C7} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (hh : ‖h‖ ≤ 1) (hτ : ‖τ‖ ≤ 1) :
    ∀ i < 6, ‖wU X Y h τ B C i‖ ≤ 1 := by
  intro i hi
  interval_cases i <;> simp [wU, hX, hY, hh, hτ]

theorem eval_sumL (w : ℕ → C7) (L : List (ℕ × ℕ × QPoly)) :
    eval w (sumL L) = (L.map fun t => eval w (bc t.1 t.2.1) * eval w t.2.2).sum := by
  induction L with
  | nil => simp [sumL]
  | cons t L ih =>
    have e : sumL (t :: L) = add (mul (bc t.1 t.2.1) t.2.2) (sumL L) := rfl
    rw [e, eval_add, eval_mul, ih, List.map_cons, List.sum_cons]

theorem eval_bc (X Y h τ B C : C7) (a c : ℕ) :
    eval (wU X Y h τ B C) (bc a c) = B ^ a * C ^ c := by
  simp [bc, eval_mul, eval_pow, eval_var, wU]

/-- **`Ψ₁` and `Ψ₂` as sums over shift monomials.** -/
theorem psi_expand {X Y h τ B C : C7} (hD : hessDet 1 (-h) τ X Y ≠ 0) :
    Psi 1 (-h) τ B C X Y 1 =
        (L1.map fun t => B ^ t.1 * C ^ t.2.1 * eval (wU X Y h τ B C) t.2.2).sum ∧
      Psi 1 (-h) τ B C X Y 2 =
        (L2.map fun t => B ^ t.1 * C ^ t.2.1 * eval (wU X Y h τ B C) t.2.2).sum := by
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
  obtain ⟨s1, s2⟩ := psi_split
  have k1 := congrArg (eval (wU X Y h τ B C)) s1
  have k2 := congrArg (eval (wU X Y h τ B C)) s2
  simp only [eval_sub, eval_nil, sub_eq_zero] at k1 k2
  refine ⟨?_, ?_⟩
  · rw [← hc1]
    change eval (wU X Y h τ B C) (get canPsi 1) = _
    rw [k1, eval_sumL]
    simp only [eval_bc]
  · rw [← hc2]
    change eval (wU X Y h τ B C) (get canPsi 2) = _
    rw [k2, eval_sumL]
    simp only [eval_bc]

/-! ## At a `U` point -/

/-- `bᵃ qᶜ < b³` when `0 ≤ q < b`, `1 < b`, `a + c ≤ 3` and `(a, c) ≠ (3, 0)`. -/
theorem pow_mul_pow_lt {b q : ℝ} (hb : 1 < b) (hq0 : 0 ≤ q) (hq : q < b) {a c : ℕ}
    (hac : a + c ≤ 3) (h : 0 < c ∨ a < 3) : b ^ a * q ^ c < b ^ 3 := by
  have hb0 : 0 < b := by linarith
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    have ha : a < 3 := h.resolve_left (lt_irrefl 0)
    rw [pow_zero, mul_one]
    exact pow_lt_pow_right₀ hb ha
  · calc b ^ a * q ^ c < b ^ a * b ^ c :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq hq0 hc.ne') (pow_pos hb0 a)
      _ = b ^ (a + c) := (pow_add b a c).symm
      _ ≤ b ^ 3 := pow_le_pow_right₀ hb.le hac

/-- **At a `U` point, `λ₂ = 0` forces the two shifts to have the same pole.** -/
theorem upoint_shift {X Y h τ B C : C7} (hX : ‖X‖ = 1) (h1X : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1)
    (h1Y : ‖1 + Y‖ = 1) (hτY : ‖τ + Y‖ = 1) (hh : ‖h‖ < 1) (hτ : ‖τ‖ ≤ 1)
    (hD : hessDet 1 (-h) τ X Y ≠ 0) (h2 : Psi 1 (-h) τ B C X Y 2 = 0) :
    (1 < ‖B‖ → ¬ ‖C‖ < ‖B‖) ∧ (1 < ‖C‖ → ¬ ‖B‖ < ‖C‖) := by
  have hw := wU_le (B := B) (C := C) hX.le hY.le hh.le hτ
  obtain ⟨-, ok2B, ok2C, sB, sC, -, -, -, -, iR30, lR30, iR03, lR03⟩ := lists_ok
  have h6 : ‖(6 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 6) (by decide)
  have w2 : wU X Y h τ B C 2 = X := by simp [wU]
  have w3 : wU X Y h τ B C 3 = Y := by simp [wU]
  have w4 : wU X Y h τ B C 4 = h := by simp [wU]
  have w5 : wU X Y h τ B C 5 = τ := by simp [wU]
  -- the axis coefficients are units
  obtain ⟨t30, t03⟩ := top_split
  have k30 := congrArg (eval (wU X Y h τ B C)) t30
  have k03 := congrArg (eval (wU X Y h τ B C)) t03
  simp only [eval_sub, eval_add, eval_mul, eval_nil, sub_eq_zero, eval_var, w4] at k30 k03
  have em30 : eval (wU X Y h τ B C) main30 = -(X * (1 + X) ^ 4 * (τ + Y) ^ 6) / 6 := by
    simp only [main30, eval_mul, eval_pow, eval_add, eval_const, eval_var, algebraMap_F, w2, w3,
      w5]
    push_cast
    ring
  have em03 : eval (wU X Y h τ B C) main03 =
      -(Y * (1 + Y) * (1 + X) ^ 6 * (τ + Y) ^ 3) / 6 := by
    simp only [main03, eval_mul, eval_pow, eval_add, eval_const, eval_var, algebraMap_F, w2, w3,
      w5]
    push_cast
    ring
  have hm30 : ‖-(X * (1 + X) ^ 4 * (τ + Y) ^ 6) / 6‖ = 1 := by
    simp only [norm_div, norm_neg, norm_mul, norm_pow, hX, h1X, hτY, h6]
    norm_num
  have hm03 : ‖-(Y * (1 + Y) * (1 + X) ^ 6 * (τ + Y) ^ 3) / 6‖ = 1 := by
    simp only [norm_div, norm_neg, norm_mul, norm_pow, hY, h1Y, h1X, hτY, h6]
    norm_num
  have hp30 : ‖eval (wU X Y h τ B C) P2_30‖ = 1 := by
    have hs : ‖h * eval (wU X Y h τ B C) R30‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_eval_le_of_ok hw iR30 lR30)).trans_lt hh
    rw [k30, em30, ultra_norm_add_of_lt (hs.trans_eq hm30.symm), hm30]
  have hp03 : ‖eval (wU X Y h τ B C) P2_03‖ = 1 := by
    have hs : ‖h * eval (wU X Y h τ B C) R03‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_eval_le_of_ok hw iR03 lR03)).trans_lt hh
    rw [k03, em03, ultra_norm_add_of_lt (hs.trans_eq hm03.symm), hm03]
  rw [(psi_expand hD).2] at h2
  refine ⟨fun hB hCB => ?_, fun hC hBC => ?_⟩
  · -- `B` has the larger pole
    have hB0 : 0 < ‖B‖ := by linarith
    have hsplit : (L2.map fun t => B ^ t.1 * C ^ t.2.1 * eval (wU X Y h τ B C) t.2.2).sum =
        B ^ 3 * eval (wU X Y h τ B C) P2_30 +
          (L2B.map fun t => B ^ t.1 * C ^ t.2.1 * eval (wU X Y h τ B C) t.2.2).sum := by
      simp only [L2, L2B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
    have hrest : ‖(L2B.map fun t => B ^ t.1 * C ^ t.2.1 * eval (wU X Y h τ B C) t.2.2).sum‖ <
        ‖B‖ ^ 3 := by
      refine norm_list_sum_lt2 (pow_pos hB0 3) fun t ht => ?_
      have hok := List.all_eq_true.mp ok2B t ht
      have hst := List.all_eq_true.mp sB t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok hst
      obtain ⟨⟨hdeg, h7⟩, hl⟩ := hok
      have hp := norm_eval_le_of_ok hw h7 hl
      show ‖B ^ t.1 * C ^ t.2.1 * eval (wU X Y h τ B C) t.2.2‖ < ‖B‖ ^ 3
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      calc ‖B‖ ^ t.1 * ‖C‖ ^ t.2.1 * ‖eval (wU X Y h τ B C) t.2.2‖ ≤ ‖B‖ ^ t.1 * ‖C‖ ^ t.2.1 :=
            mul_le_of_le_one_right (by positivity) hp
        _ < ‖B‖ ^ 3 := pow_mul_pow_lt hB (norm_nonneg _) hCB hdeg hst
    have hmain : ‖B ^ 3 * eval (wU X Y h τ B C) P2_30‖ = ‖B‖ ^ 3 := by
      rw [norm_mul, norm_pow, hp30, mul_one]
    rw [hsplit] at h2
    have e := ultra_norm_add_of_lt (hrest.trans_eq hmain.symm)
    rw [h2, norm_zero, hmain] at e
    linarith [pow_pos hB0 3]
  · -- `C` has the larger pole
    have hC0 : 0 < ‖C‖ := by linarith
    have hsplit : (L2.map fun t => B ^ t.1 * C ^ t.2.1 * eval (wU X Y h τ B C) t.2.2).sum =
        C ^ 3 * eval (wU X Y h τ B C) P2_03 +
          (L2C.map fun t => B ^ t.1 * C ^ t.2.1 * eval (wU X Y h τ B C) t.2.2).sum := by
      simp only [L2, L2C, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
    have hrest : ‖(L2C.map fun t => B ^ t.1 * C ^ t.2.1 * eval (wU X Y h τ B C) t.2.2).sum‖ <
        ‖C‖ ^ 3 := by
      refine norm_list_sum_lt2 (pow_pos hC0 3) fun t ht => ?_
      have hok := List.all_eq_true.mp ok2C t ht
      have hst := List.all_eq_true.mp sC t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok hst
      obtain ⟨⟨hdeg, h7⟩, hl⟩ := hok
      have hp := norm_eval_le_of_ok hw h7 hl
      show ‖B ^ t.1 * C ^ t.2.1 * eval (wU X Y h τ B C) t.2.2‖ < ‖C‖ ^ 3
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      calc ‖B‖ ^ t.1 * ‖C‖ ^ t.2.1 * ‖eval (wU X Y h τ B C) t.2.2‖ ≤ ‖B‖ ^ t.1 * ‖C‖ ^ t.2.1 :=
            mul_le_of_le_one_right (by positivity) hp
        _ = ‖C‖ ^ t.2.1 * ‖B‖ ^ t.1 := mul_comm _ _
        _ < ‖C‖ ^ 3 := pow_mul_pow_lt hC (norm_nonneg _) hBC (by omega) hst
    have hmain : ‖C ^ 3 * eval (wU X Y h τ B C) P2_03‖ = ‖C‖ ^ 3 := by
      rw [norm_mul, norm_pow, hp03, mul_one]
    rw [hsplit] at h2
    have e := ultra_norm_add_of_lt (hrest.trans_eq hmain.symm)
    rw [h2, norm_zero, hmain] at e
    linarith [pow_pos hC0 3]

/-- **At a `U` point, `‖Ψ₁‖ ≤ max(‖B‖, ‖C‖)²`.** -/
theorem upoint_psi1_le {X Y h τ B C : C7} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (hh : ‖h‖ ≤ 1)
    (hτ : ‖τ‖ ≤ 1) (hD : hessDet 1 (-h) τ X Y ≠ 0) {M : ℝ} (hM : 1 ≤ M) (hB : ‖B‖ ≤ M)
    (hC : ‖C‖ ≤ M) : ‖Psi 1 (-h) τ B C X Y 1‖ ≤ M ^ 2 := by
  have hw := wU_le (B := B) (C := C) hX hY hh hτ
  obtain ⟨ok1, -⟩ := lists_ok
  rw [(psi_expand hD).1]
  refine norm_list_sum_le (by positivity) fun t ht => ?_
  have hok := List.all_eq_true.mp ok1 t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hdeg, h7⟩, hl⟩ := hok
  have hp := norm_eval_le_of_ok hw h7 hl
  show ‖B ^ t.1 * C ^ t.2.1 * eval (wU X Y h τ B C) t.2.2‖ ≤ M ^ 2
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖B‖ ^ t.1 * ‖C‖ ^ t.2.1 * ‖eval (wU X Y h τ B C) t.2.2‖ ≤ M ^ t.1 * M ^ t.2.1 * 1 := by
        gcongr
    _ = M ^ (t.1 + t.2.1) := by rw [mul_one, pow_add]
    _ ≤ M ^ 2 := pow_le_pow_right₀ hM hdeg

/-! ## No nonunit place beside a `U` place -/

variable {K : Type*} [Field K] [CharZero K]

/-- **An `N` place and a `U` place cannot coexist.** If the shifts have a pole and some
embedding is a `U` place (the four letters and `D` are units), then no embedding is nonunit. -/
theorem no_nonunit_of_unit_place {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s)
    (hM0 : Nat.Coprime 7 M0) (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hd : 0 < d)
    (hτ1 : n ≠ d) (hτh : n * N ^ 2 ≠ M ^ 2 * d) (hq τq Bq Cq rq : ℚ)
    (h τ : ℤ_[7]) (hh : (h : ℚ_[7]) = (hq : ℚ_[7])) (hτ : (τ : ℚ_[7]) = (τq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * h = M) {x y X : K}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hk : 1 < max ‖(Bq : ℚ_[7])‖ ‖(Cq : ℚ_[7])‖)
    (σU : K →ₐ[ℚ] PadicAlgCl 7) (hUx : ‖emb σU x‖ = 1) (hUy : ‖emb σU y‖ = 1)
    (hU1x : ‖emb σU (1 - x)‖ = 1) (hU1y : ‖emb σU (1 - y)‖ = 1)
    (hUD : ‖emb σU (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1)
    (σ : K →ₐ[ℚ] PadicAlgCl 7) : ¬ ‖1 + ιA (σ X)‖ < 1 := by
  -- facts in `K`
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : X * (1 - x) = x := by
    rw [hX]
    exact div_mul_cancel₀ x h1x
  have h1X1 : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  -- the letters at the `U` place
  have nX : ‖emb σU X‖ = 1 := by
    have e := congrArg (fun z => ‖emb σU z‖) hXx
    simp only [map_mul, norm_mul, hU1x, hUx, mul_one] at e
    exact e
  have n1X : ‖1 + emb σU X‖ = 1 := by
    have e := congrArg (fun z => ‖emb σU z‖) h1X1
    simp only [map_mul, map_add, map_one, norm_mul, norm_one, hU1x, mul_one] at e
    exact e
  have nY : ‖emb σU (y / (1 - y))‖ = 1 := by
    rw [map_div₀, norm_div, hUy, hU1y, div_one]
  have n1Y : ‖1 + emb σU (y / (1 - y))‖ = 1 := by
    have e := congrArg (fun z => ‖emb σU z‖) h1Y1
    simp only [map_mul, map_add, map_one, norm_mul, norm_one, hU1y, mul_one] at e
    exact e
  -- the parameters
  have hιh : ιC h = (hq : C7) := by
    show ιQ (h : ℚ_[7]) = _
    rw [hh, map_ratCast]
  have hιτ : ιC τ = (τq : C7) := by
    show ιQ (τ : ℚ_[7]) = _
    rw [hτ, map_ratCast]
  have hnh := norm_h_eq hM0 hN hM hNM
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hh' : ‖(hq : C7)‖ < 1 := by
    rw [← hιh, hnh]
    exact rpow7_lt_one hs'
  have hτ' : ‖(τq : C7)‖ ≤ 1 := by
    rw [← hιτ, norm_ιC]
    exact PadicInt.norm_le_one τ
  have nR : ∀ q : ℚ, ‖(q : C7)‖ = ‖(q : ℚ_[7])‖ := fun q => by rw [← map_ratCast ιQ, norm_ιQ]
  -- `D` and `τ + Y` at the `U` place
  have hDσ : emb σU (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y))) =
      hessDet 1 (-(hq : C7)) (τq : C7) (emb σU X) (emb σU (y / (1 - y))) := by
    rw [map_hessDet (emb σU), map_one (emb σU), map_neg (emb σU), map_ratCast (emb σU),
      map_ratCast (emb σU)]
  have nD : ‖hessDet 1 (-(hq : C7)) (τq : C7) (emb σU X) (emb σU (y / (1 - y)))‖ = 1 := by
    rw [← hDσ]
    exact hUD
  have hD0 : hessDet 1 (-(hq : C7)) (τq : C7) (emb σU X) (emb σU (y / (1 - y))) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at nD
    exact zero_ne_one nD
  have nτY : ‖(τq : C7) + emb σU (y / (1 - y))‖ = 1 := by
    have e : (1 + emb σU X) * ((τq : C7) + emb σU (y / (1 - y))) =
        hessDet 1 (-(hq : C7)) (τq : C7) (emb σU X) (emb σU (y / (1 - y))) + (hq : C7) ^ 2 := by
      rw [hessDet]
      ring
    have hsq : ‖(hq : C7) ^ 2‖ < ‖hessDet 1 (-(hq : C7)) (τq : C7) (emb σU X)
        (emb σU (y / (1 - y)))‖ := by
      rw [nD, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hh' two_ne_zero
    have e2 := congrArg norm e
    rw [norm_mul, n1X, one_mul, ultra_norm_add_of_lt hsq, nD] at e2
    exact e2
  -- the two coefficient equations at the `U` place
  have l2 := congrArg (emb σU) hlam2
  rw [map_lam (emb σU), map_one (emb σU), map_neg (emb σU), map_ratCast (emb σU),
    map_ratCast (emb σU), map_ratCast (emb σU), map_ratCast (emb σU), map_zero] at l2
  have p2 : Psi 1 (-(hq : C7)) (τq : C7) (Bq : C7) (Cq : C7) (emb σU X)
      (emb σU (y / (1 - y))) 2 = 0 := by
    rw [Psi, l2, mul_zero]
  have l1 := congrArg (emb σU) hlam
  rw [map_lam (emb σU), map_one (emb σU), map_neg (emb σU), map_ratCast (emb σU),
    map_ratCast (emb σU), map_ratCast (emb σU), map_ratCast (emb σU),
    map_ratCast (emb σU)] at l1
  -- `‖B‖ = ‖C‖`
  have hshift := upoint_shift nX n1X nY n1Y nτY hh' hτ' hD0 p2
  have hBC : ‖(Bq : ℚ_[7])‖ = ‖(Cq : ℚ_[7])‖ := by
    rcases lt_trichotomy ‖(Cq : ℚ_[7])‖ ‖(Bq : ℚ_[7])‖ with hlt | heq | hgt
    · exfalso
      have hB1 : 1 < ‖(Bq : ℚ_[7])‖ := by rwa [max_eq_left hlt.le] at hk
      exact hshift.1 (by rw [nR]; exact hB1) (by rw [nR, nR]; exact hlt)
    · exact heq.symm
    · exfalso
      have hC1 : 1 < ‖(Cq : ℚ_[7])‖ := by rwa [max_eq_right hgt.le] at hk
      exact hshift.2 (by rw [nR]; exact hC1) (by rw [nR, nR]; exact hgt)
  have hB1 : 1 < ‖(Bq : ℚ_[7])‖ := by rwa [max_eq_left (le_of_eq hBC.symm)] at hk
  -- `‖r‖ ≤ ‖B‖²`
  have hr : ‖(rq : ℚ_[7])‖ ≤ ‖(Bq : ℚ_[7])‖ ^ 2 := by
    have hψ := upoint_psi1_le (B := (Bq : C7)) (C := (Cq : C7)) nX.le nY.le hh'.le hτ' hD0
      (M := ‖(Bq : C7)‖)
      (by rw [nR]; exact hB1.le) le_rfl (by rw [nR, nR]; exact le_of_eq hBC.symm)
    rw [Psi, l1, norm_mul, norm_pow, nD, one_pow, one_mul, nR, nR] at hψ
    exact hψ
  exact no_nonunit_of_shift_bounds hs hM0 hN hM hd hτ1 hτh hq τq Bq Cq rq h τ hh hτ hNM hx0 hy0
    hx1 hy1 hX E1 E2 hdet hlam hB1 (le_of_eq hBC.symm) hr σ

end NahmDR.UPlace
