import NahmDR.Ent24Elim
import NahmDR.Ent24PairData

/-!
# The entry table for a shift pole: the pairs of directions

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.3:
the rows `0 < v(D) ≤ v(t)` of the entry table, for each pair of directions. The matrix is
`(tp, 1 + tq; 1 + tq, tg)` with `(p, q, g) ≡ (α, β, γ)`, one of the `57` normalized directions
(`dirs57`), and the shift has a pole with `τ = 1/C`, `τB ≡ u ∈ 𝔽₇`. Let `Ψ₂ = Ψ₃ = Ψ₄ = 0` at
a place with `X`, `1 + X`, `Y` units and `‖t‖ ≤ ‖D‖ < 1`, and put `T = t/D`,
`S = (XY − 1)/D`. Then (`mid_row`):

* `T` is a unit, that is `‖D‖ = ‖t‖`: for `‖t‖ < ‖D‖` the reduced equations at
  `A₁ = A₂ = A₃ = 0`, `S = 1` have no solution (`shallow_empty`, for all directions at once);
* the polynomials of the outcome of the pair (`needOf (pairOut α β γ u)`,
  `Ent24PairDefs.lean`) are small at the point with `X = x₆`, `S = x₃`, `T = x₄`
  (`pair_unit`). So there is no such place for the `284` pairs with outcome `0`
  (`need_empty`); `S ≡ 0` for the `7` flat pairs (`need_flat`); and
  `(X, T, S) ≡ (x₀, T₀, S₀)` for the `108` pairs with a point (`need_point`).

`pair_unit` combines the linear elimination (`elim_forms`, when `A(X, u)` is a unit) with the
checked derivations of the two branches (`prChk_ok`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.Lemma223 NahmDR.BP

namespace NahmDR.Ent24

/-- A form without the variable `xᵢ` takes congruent values at two integral points that are
congruent away from the coordinate `i`. -/
theorem cong_off {p : QPoly} {i : ℕ} (hp : intOK p = true)
    (hi : smallOK (normalize (sub (substVar i [] p) p)) = true) {v w : ℕ → C7}
    (hv : ∀ k, ‖v k‖ ≤ 1) (hw : ∀ k, ‖w k‖ ≤ 1) (hd : ∀ k, k ≠ i → ‖v k - w k‖ < 1) :
    ‖eval v p - eval w p‖ < 1 := by
  have en : ∀ x : ℕ → C7, eval x ([] : QPoly) = 0 := fun _ => rfl
  have av := Deriv7.norm_eval_small hv _ hi
  have aw := Deriv7.norm_eval_small hw _ hi
  rw [eval_normalize, eval_sub, eval_substVar, en] at av aw
  have hv' : ∀ k, ‖Function.update v i 0 k‖ ≤ 1 := by
    intro k
    by_cases hk : k = i
    · rw [hk, Function.update_self, norm_zero]
      exact zero_le_one
    · rw [Function.update_of_ne hk]
      exact hv k
  have hw' : ∀ k, ‖Function.update w i 0 k‖ ≤ 1 := by
    intro k
    by_cases hk : k = i
    · rw [hk, Function.update_self, norm_zero]
      exact zero_le_one
    · rw [Function.update_of_ne hk]
      exact hw k
  have hd' : ∀ k, ‖Function.update v i 0 k - Function.update w i 0 k‖ < 1 := by
    intro k
    by_cases hk : k = i
    · rw [hk, Function.update_self, Function.update_self, sub_self, norm_zero]
      exact zero_lt_one
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
      exact hd k hk
  have mid := UCensus.norm_eval_sub_lt hv' hw' hd' p hp
  have e : eval v p - eval w p =
      (eval (Function.update v i 0) p - eval (Function.update w i 0) p) -
        (eval (Function.update v i 0) p - eval v p) +
          (eval (Function.update w i 0) p - eval w p) := by ring
  rw [e]
  exact FlatExtra.nlt_add (Frob24.lt_sub mid av) aw

/-- **A checked derivation**: the polynomials of `need` are small at the point. -/
theorem chkA_sound {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) {steps : List Step}
    {S U need : List QPoly} (h : chkA steps S U need = true)
    (hS : ∀ s ∈ S, ‖eval w s‖ < 1) (hU : ∀ u ∈ U, ‖eval w u‖ = 1) :
    ∀ q ∈ need, ‖eval w q‖ < 1 := by
  unfold chkA at h
  generalize hr : run nvA steps S U = o at h
  cases o with
  | none => exact absurd h Bool.false_ne_true
  | some SU =>
    obtain ⟨S', U'⟩ := SU
    have h3 : (decide (const nvA 1 ∈ S') || need.all fun q => decide (q ∈ S')) = true := h
    rw [Bool.or_eq_true] at h3
    intro q hq
    rcases h3 with h4 | h4
    · exact (run_empty hw hr hS hU (of_decide_eq_true h4)).elim
    · exact (run_sound nvA hw steps S U S' U' hr hS hU).1 q
        (of_decide_eq_true (List.all_eq_true.mp h4 q hq))

theorem eval_hGP (w : ℕ → C7) :
    eval w hGP = w 3 * w 6 + (w 0 + w 2 * w 6 ^ 2 - 2 * (w 1 * w 6)) - w 6 := by
  unfold hGP
  rw [eval_sub, eval_add, eval_mul, eval_xA, eval_xA, eval_lamP]

/-- The check of one pair, from `prChk_ok`. -/
theorem pr_ok {α β γ u : ℕ} (hd : (α, β, γ) ∈ dirs57) (hu : u < 7) : prOK α β γ u = true := by
  have h := prChk_ok
  unfold prChk at h
  have h1 : ((List.range 7).all fun u => prOK α β γ u) = true :=
    List.all_eq_true.mp h (α, β, γ) hd
  exact List.all_eq_true.mp h1 u (List.mem_range.mpr hu)

/-! ## The outcomes -/

/-- Outcome `1`: the flat curve `S ≡ 0`. -/
theorem need_flat {o : ℕ × ℕ × ℕ × ℕ} (h : o.1 = 1) {w : ℕ → C7}
    (hn : ∀ f ∈ needOf o, ‖eval w f‖ < 1) : ‖w 3‖ < 1 := by
  unfold needOf at hn
  rw [if_pos h] at hn
  have a := hn (linVar nvA 3 0) (List.mem_singleton.mpr rfl)
  rw [Deriv7.eval_linVar, Nat.cast_zero, sub_zero] at a
  exact a

/-- Outcome `2`: the residue point `(X, T, S) ≡ (x₀, T₀, S₀)`. -/
theorem need_point {o : ℕ × ℕ × ℕ × ℕ} (h : o.1 = 2) {w : ℕ → C7}
    (hn : ∀ f ∈ needOf o, ‖eval w f‖ < 1) :
    ‖w 6 - (o.2.1 : C7)‖ < 1 ∧ ‖w 4 - (o.2.2.1 : C7)‖ < 1 ∧ ‖w 3 - (o.2.2.2 : C7)‖ < 1 := by
  have h1 : ¬ o.1 = 1 := by omega
  unfold needOf at hn
  rw [if_neg h1, if_pos h] at hn
  have a := hn (linVar nvA 6 o.2.1) (by simp)
  have b := hn (linVar nvA 4 o.2.2.1) (by simp)
  have c := hn (linVar nvA 3 o.2.2.2) (by simp)
  rw [Deriv7.eval_linVar] at a b c
  exact ⟨a, b, c⟩

/-- Any other outcome: there is no such point. -/
theorem need_empty {o : ℕ × ℕ × ℕ × ℕ} (h1 : ¬ o.1 = 1) (h2 : ¬ o.1 = 2) {w : ℕ → C7}
    (hn : ∀ f ∈ needOf o, ‖eval w f‖ < 1) : False := by
  unfold needOf at hn
  rw [if_neg h1, if_neg h2] at hn
  have a := hn (const nvA 1) (List.mem_singleton.mpr rfl)
  rw [Deriv7.norm_eval_one] at a
  exact lt_irrefl 1 a

/-! ## The shallow row -/

/-- **The shallow row**: the reduced equations have no solution with `A₁ = A₂ = A₃ = 0` and
`S = 1`, for all directions. -/
theorem shallow_empty {X Y D U : C7} (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (iY : ‖Y‖ ≤ 1)
    (iD : ‖D‖ ≤ 1) (iU : ‖U‖ ≤ 1)
    (hR : ∀ j ∈ [2, 3, 4], ‖eval (ptK 0 0 0 1 D Y X U 0 X⁻¹) (Rr j)‖ < 1) : False := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ → C7, W = ptK 0 0 0 1 D Y X U 0 X⁻¹ := ⟨_, rfl⟩
  rw [← hW] at hR
  have hXi : ‖X⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, hX, inv_one])
  have i0 : ‖(0 : C7)‖ ≤ 1 := by
    rw [norm_zero]
    exact zero_le_one
  have i1 : ‖(1 : C7)‖ ≤ 1 := le_of_eq norm_one
  have iW : ∀ k, ‖W k‖ ≤ 1 := by
    rw [hW]
    exact ptK_int i0 i0 i0 i1 iD iY hX.le iU i0 hXi
  have W0 : W 0 = 0 := congrFun hW 0
  have W1 : W 1 = 0 := congrFun hW 1
  have W2 : W 2 = 0 := congrFun hW 2
  have W3 : W 3 = 1 := congrFun hW 3
  have W6 : W 6 = X := congrFun hW 6
  have en : eval W ([] : QPoly) = 0 := rfl
  have e3 : eval W (cA 1) = W 3 := by
    rw [eval_cA, map_one, W3]
  have sp : ∀ j, eval W (shC j) = eval W (Rr j) := by
    intro j
    unfold shC
    rw [eval_substVar_self (v := W) (i := 0) (en.trans W0.symm),
      eval_substVar_self (v := W) (i := 1) (en.trans W1.symm),
      eval_substVar_self (v := W) (i := 2) (en.trans W2.symm),
      eval_substVar_self (v := W) (i := 3) e3]
  have hc : chkA [Cen22.sStep [shG2, shG3, shG4] 1 [3, 2] (const nvA 1) 1]
      [shC 2, shC 3, shC 4] [xA 6, add (xA 6) (cA 1)] [const nvA 1] = true := shChk_ok
  have hS : ∀ s ∈ [shC 2, shC 3, shC 4], ‖eval W s‖ < 1 := by
    intro s hs
    rcases List.mem_cons.mp hs with h | hs
    · rw [h, sp]
      exact hR 2 (by simp)
    rcases List.mem_cons.mp hs with h | hs
    · rw [h, sp]
      exact hR 3 (by simp)
    rw [List.mem_singleton.mp hs, sp]
    exact hR 4 (by simp)
  have hU : ∀ s ∈ [xA 6, add (xA 6) (cA 1)], ‖eval W s‖ = 1 := by
    intro s hs
    rcases List.mem_cons.mp hs with h | hs
    · rw [h, eval_xA, W6]
      exact hX
    rw [List.mem_singleton.mp hs, eval_add, eval_xA, eval_cA, map_one, W6, add_comm]
    exact hX1
  have h := chkA_sound iW hc hS hU (const nvA 1) (List.mem_singleton.mpr rfl)
  rw [Deriv7.norm_eval_one] at h
  exact lt_irrefl 1 h

/-! ## A pair at an equal-depth point -/

set_option maxHeartbeats 1000000 in
/-- **A pair of directions at a point with `T` a unit**: the polynomials of the outcome of the
pair are small. -/
theorem pair_unit {α β γ u : ℕ} (hd : (α, β, γ) ∈ dirs57) (hu : u < 7) {T S X Y : C7}
    (uT : ‖T‖ = 1) (iS : ‖S‖ ≤ 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (iY : ‖Y‖ ≤ 1)
    (hsoft : ‖X - (u : C7)‖ = 1)
    (hG : ‖S * X + T * ((α : C7) - 2 * (β : C7) * X + (γ : C7) * X ^ 2) - X‖ < 1)
    (hR : ∀ j ∈ [2, 3, 4], ‖eval (ptK ((α : C7) * T) ((β : C7) * T) ((γ : C7) * T) S T Y X
      (u : C7) 0 X⁻¹) (Rr j)‖ < 1) :
    ∀ f ∈ needOf (pairOut α β γ u), ‖eval (ptK ((α : C7) * T) ((β : C7) * T) ((γ : C7) * T) S
      T Y X (u : C7) 0 X⁻¹) f‖ < 1 := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ → C7, W = ptK ((α : C7) * T) ((β : C7) * T) ((γ : C7) * T) S T Y X
      (u : C7) 0 X⁻¹ := ⟨_, rfl⟩
  rw [← hW] at hR ⊢
  have hXi : ‖X⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, hX, inv_one])
  have i0 : ‖(0 : C7)‖ ≤ 1 := by
    rw [norm_zero]
    exact zero_le_one
  have iW : ∀ k, ‖W k‖ ≤ 1 := by
    rw [hW]
    exact ptK_int (Cubic22.i_mul (TPoint.norm_nat_le_one α) uT.le)
      (Cubic22.i_mul (TPoint.norm_nat_le_one β) uT.le)
      (Cubic22.i_mul (TPoint.norm_nat_le_one γ) uT.le) iS uT.le iY hX.le
      (TPoint.norm_nat_le_one u) i0 hXi
  have W0 : W 0 = (α : C7) * T := congrFun hW 0
  have W1 : W 1 = (β : C7) * T := congrFun hW 1
  have W2 : W 2 = (γ : C7) * T := congrFun hW 2
  have W3 : W 3 = S := congrFun hW 3
  have W4 : W 4 = T := congrFun hW 4
  have W6 : W 6 = X := congrFun hW 6
  have W7 : W 7 = (u : C7) := congrFun hW 7
  -- the specialization to the pair
  have e0 : eval W (mul (cA (α : ℚ)) (xA 4)) = W 0 := by
    rw [eval_mul, eval_cA, eval_xA, map_natCast, W4, W0]
  have e1 : eval W (mul (cA (β : ℚ)) (xA 4)) = W 1 := by
    rw [eval_mul, eval_cA, eval_xA, map_natCast, W4, W1]
  have e2 : eval W (mul (cA (γ : ℚ)) (xA 4)) = W 2 := by
    rw [eval_mul, eval_cA, eval_xA, map_natCast, W4, W2]
  have e7 : eval W (cA (u : ℚ)) = W 7 := by
    rw [eval_cA, map_natCast, W7]
  have sp : ∀ f : QPoly, eval W (spP α β γ u f) = eval W f := by
    intro f
    unfold spP
    rw [eval_substVar_self (v := W) (i := 0) e0, eval_substVar_self (v := W) (i := 1) e1,
      eval_substVar_self (v := W) (i := 2) e2, eval_substVar_self (v := W) (i := 7) e7]
  -- the linear elimination at the point
  have u6 : ‖W 6‖ = 1 := by
    rw [W6]
    exact hX
  have u61 : ‖W 6 + 1‖ = 1 := by
    rw [W6, add_comm]
    exact hX1
  have us : ‖W 6 - W 7‖ = 1 := by
    rw [W6, W7]
    exact hsoft
  have hG' : ‖W 3 * W 6 + (W 0 + W 2 * W 6 ^ 2 - 2 * (W 1 * W 6)) - W 6‖ < 1 := by
    have e : W 3 * W 6 + (W 0 + W 2 * W 6 ^ 2 - 2 * (W 1 * W 6)) - W 6 =
        S * X + T * ((α : C7) - 2 * (β : C7) * X + (γ : C7) * X ^ 2) - X := by
      rw [W0, W1, W2, W3, W6]
      ring
    rw [e]
    exact hG
  obtain ⟨f1, f2, f3, f4⟩ := elim_forms iW u6 u61 us hG' hR
  obtain ⟨-, -, -, iaP, -, -, -, -, -, -⟩ := elim_facts
  have ia : ‖eval W aP‖ ≤ 1 := Deriv7.norm_eval_int iW _ iaP
  have hok := pr_ok hd hu
  unfold prOK at hok
  rw [Bool.and_eq_true] at hok
  have uT4 : ‖eval W (xA 4)‖ = 1 := by
    rw [eval_xA, W4]
    exact uT
  have uX : ‖eval W (xA 6)‖ = 1 := by
    rw [eval_xA]
    exact u6
  have uX1 : ‖eval W (add (xA 6) (cA 1))‖ = 1 := by
    rw [eval_add, eval_xA, eval_cA, map_one]
    exact u61
  have uSoft : ‖eval W (spP α β γ u softF)‖ = 1 := by
    rw [sp, eval_softF]
    exact us
  have sG : ‖eval W (spP α β γ u hGP)‖ < 1 := by
    rw [sp, eval_hGP]
    exact hG'
  rcases lt_or_eq_of_le ia with ha | ha
  · -- `A` small
    refine chkA_sound iW hok.2 ?_ ?_
    · intro s hs
      unfold degS at hs
      rcases List.mem_cons.mp hs with h | hs
      · rw [h, sp]
        exact ha
      rcases List.mem_cons.mp hs with h | hs
      · rw [h, sp]
        exact hR 2 (by simp)
      rcases List.mem_cons.mp hs with h | hs
      · rw [h, sp]
        exact hR 3 (by simp)
      rcases List.mem_cons.mp hs with h | hs
      · rw [h, sp]
        exact hR 4 (by simp)
      rw [List.mem_singleton.mp hs]
      exact sG
    · intro s hs
      unfold degU at hs
      rcases List.mem_cons.mp hs with h | hs
      · rw [h]
        exact uX
      rcases List.mem_cons.mp hs with h | hs
      · rw [h]
        exact uX1
      rcases List.mem_cons.mp hs with h | hs
      · rw [h]
        exact uT4
      rw [List.mem_singleton.mp hs]
      exact uSoft
  · -- `A` a unit
    have s3 : ‖eval W Phi3‖ < 1 := by
      rw [norm_mul, ha, one_mul] at f3
      exact f3
    have s4 : ‖eval W Phi4‖ < 1 := by
      rw [norm_mul, norm_pow, ha, one_pow, one_mul] at f4
      exact f4
    refine chkA_sound iW hok.1 ?_ ?_
    · intro s hs
      unfold mainS at hs
      rcases List.mem_cons.mp hs with h | hs
      · rw [h, sp]
        exact s3
      rcases List.mem_cons.mp hs with h | hs
      · rw [h, sp]
        exact s4
      rcases List.mem_cons.mp hs with h | hs
      · rw [h, sp, eval_sub, eval_mul, eval_xA]
        exact f2
      rcases List.mem_cons.mp hs with h | hs
      · rw [h]
        exact sG
      rw [List.mem_singleton.mp hs, sp, eval_add, eval_mul, eval_mul, eval_add, eval_xA,
        eval_xA, eval_cA, map_one]
      exact f1
    · intro s hs
      unfold mainU at hs
      rcases List.mem_cons.mp hs with h | hs
      · rw [h]
        exact uX
      rcases List.mem_cons.mp hs with h | hs
      · rw [h]
        exact uX1
      rcases List.mem_cons.mp hs with h | hs
      · rw [h]
        exact uT4
      rcases List.mem_cons.mp hs with h | hs
      · rw [h, sp]
        exact ha
      rw [List.mem_singleton.mp hs]
      exact uSoft

/-! ## The rows `0 < v(D) ≤ v(t)` at a place -/

section Place

variable {t p q g B C X Y τ : C7}

set_option maxHeartbeats 1000000 in
/-- **The rows `0 < v(D) ≤ v(t)` of the entry table, for a pair of directions**: `T = t/D` is a
unit, and the polynomials of the outcome of the pair are small at `(X, T, S)`. -/
theorem mid_row {α β γ u : ℕ} (hd : (α, β, γ) ∈ dirs57) (hu : u < 7) (ht0 : t ≠ 0)
    (ht : ‖t‖ < 1) (hα : ‖p - (α : C7)‖ < 1) (hβ : ‖q - (β : C7)‖ < 1)
    (hγ : ‖g - (γ : C7)‖ < 1) (hC : τ * C = 1) (hτ : ‖τ‖ < 1)
    (hB : ‖τ * B - (u : C7)‖ < 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1)
    (hΨ : ∀ j ∈ [2, 3, 4], Psi (t * p) (1 + t * q) (t * g) B C X Y j = 0)
    (hlow : ‖t‖ ≤ ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖)
    (hup : ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖ < 1) :
    ∃ T S : C7, T * hessDet (t * p) (1 + t * q) (t * g) X Y = t ∧
      S * hessDet (t * p) (1 + t * q) (t * g) X Y = X * Y - 1 ∧ ‖T‖ = 1 ∧ ‖S‖ ≤ 1 ∧
      ∀ f ∈ needOf (pairOut α β γ u),
        ‖eval (ptK ((α : C7) * T) ((β : C7) * T) ((γ : C7) * T) S T Y X (u : C7) 0 X⁻¹) f‖ <
          1 := by
  have ip : ‖p‖ ≤ 1 := Cen22.int_of_cong hα
  have iq : ‖q‖ ≤ 1 := Cen22.int_of_cong hβ
  have ig : ‖g‖ ≤ 1 := Cen22.int_of_cong hγ
  have iB : ‖τ * B‖ ≤ 1 := Cen22.int_of_cong hB
  obtain ⟨hsoft, T, S, hTD, hSD, iT, iS, hG, hR⟩ :=
    mid_reduced ht0 ht ip iq ig hC hτ iB hX hX1 hY hΨ hlow hup
  have hXi : ‖X⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, hX, inv_one])
  have i0 : ‖(0 : C7)‖ ≤ 1 := by
    rw [norm_zero]
    exact zero_le_one
  have i2 : ‖(2 : C7)‖ ≤ 1 := Val7.norm_two.le
  have zz : ∀ x : C7, ‖x - x‖ < 1 := fun x => by
    rw [sub_self, norm_zero]
    exact zero_lt_one
  have iw : ∀ k, ‖ptK (p * T) (q * T) (g * T) S (hessDet (t * p) (1 + t * q) (t * g) X Y) Y X
      (τ * B) 0 X⁻¹ k‖ ≤ 1 :=
    ptK_int (Cubic22.i_mul ip iT) (Cubic22.i_mul iq iT) (Cubic22.i_mul ig iT) iS hup.le hY.le
      hX.le iB i0 hXi
  -- the forms `R′ⱼ`: integral, and without the variable `x₄`
  have hfr : ∀ j ∈ [2, 3, 4], intOK (Rr j) = true ∧
      smallOK (normalize (sub (substVar 4 [] (Rr j)) (Rr j))) = true := by
    intro j hj
    have h0 : redChk = true := redChk_ok
    unfold redChk at h0
    rw [Bool.and_eq_true] at h0
    have he : redOne j = true := List.all_eq_true.mp h0.1 j hj
    simp only [redOne, Bool.and_eq_true] at he
    have h1 : freeChk = true := freeChk_ok
    unfold freeChk at h1
    exact ⟨he.1.2, List.all_eq_true.mp h1 j hj⟩
  rcases lt_or_eq_of_le iT with hT | hT
  · -- `T` small: the shallow row
    exfalso
    have c0 : ‖p * T - 0‖ < 1 := by
      rw [sub_zero]
      exact lt_of_le_of_lt (Frob24.small_mul ip le_rfl) hT
    have c1 : ‖q * T - 0‖ < 1 := by
      rw [sub_zero]
      exact lt_of_le_of_lt (Frob24.small_mul iq le_rfl) hT
    have c2 : ‖g * T - 0‖ < 1 := by
      rw [sub_zero]
      exact lt_of_le_of_lt (Frob24.small_mul ig le_rfl) hT
    have iL : ‖p - 2 * q * X + g * X ^ 2‖ ≤ 1 :=
      Cubic22.i_add (Cubic22.i_sub ip (Cubic22.i_mul (Cubic22.i_mul i2 iq) hX.le))
        (Cubic22.i_mul ig (Cubic22.i_pow hX.le 2))
    have c3 : ‖S - 1‖ < 1 := by
      have e : (S - 1) * X = (S * X + T * (p - 2 * q * X + g * X ^ 2) - X) -
          T * (p - 2 * q * X + g * X ^ 2) := by ring
      have h1 : ‖(S - 1) * X‖ < 1 := by
        rw [e]
        exact Frob24.lt_sub hG (lt_of_le_of_lt (Frob24.mul_small le_rfl iL) hT)
      rw [norm_mul, hX, mul_one] at h1
      exact h1
    have hd0 := ptK_cong c0 c1 c2 c3 (zz (hessDet (t * p) (1 + t * q) (t * g) X Y)) (zz Y)
      (zz X) (zz (τ * B)) (zz 0) (zz X⁻¹)
    have iw0 : ∀ k, ‖ptK 0 0 0 1 (hessDet (t * p) (1 + t * q) (t * g) X Y) Y X (τ * B) 0
        X⁻¹ k‖ ≤ 1 :=
      ptK_int i0 i0 i0 (le_of_eq norm_one) hup.le hY.le hX.le iB i0 hXi
    refine shallow_empty hX hX1 hY.le hup.le iB ?_
    intro j hj
    exact small_of_sub (hR j hj) (UCensus.norm_eval_sub_lt iw iw0 hd0 (Rr j) (hfr j hj).1)
  · -- `T` a unit: the pair
    refine ⟨T, S, hTD, hSD, hT, iS, ?_⟩
    have hsu : ‖X - (u : C7)‖ = 1 := by
      refine Cen22.unit_of_cong hsoft ?_
      have e : X - (u : C7) - (X - τ * B) = τ * B - (u : C7) := by ring
      rw [e]
      exact hB
    have sm : ‖(p - (α : C7)) - 2 * (q - (β : C7)) * X + (g - (γ : C7)) * X ^ 2‖ < 1 := by
      refine FlatExtra.nlt_add (Frob24.lt_sub hα ?_) ?_
      · exact lt_of_le_of_lt (Frob24.mul_small le_rfl hX.le)
          (lt_of_le_of_lt (Frob24.small_mul i2 le_rfl) hβ)
      · exact lt_of_le_of_lt (Frob24.mul_small le_rfl (Cubic22.i_pow hX.le 2)) hγ
    have hGu : ‖S * X + T * ((α : C7) - 2 * (β : C7) * X + (γ : C7) * X ^ 2) - X‖ < 1 := by
      have e : S * X + T * ((α : C7) - 2 * (β : C7) * X + (γ : C7) * X ^ 2) - X =
          (S * X + T * (p - 2 * q * X + g * X ^ 2) - X) -
            T * ((p - (α : C7)) - 2 * (q - (β : C7)) * X + (g - (γ : C7)) * X ^ 2) := by ring
      rw [e]
      exact Frob24.lt_sub hG (lt_of_le_of_lt (Frob24.small_mul iT le_rfl) sm)
    have cα : ‖p * T - (α : C7) * T‖ < 1 := by
      have e : p * T - (α : C7) * T = (p - (α : C7)) * T := by ring
      rw [e]
      exact lt_of_le_of_lt (Frob24.mul_small le_rfl iT) hα
    have cβ : ‖q * T - (β : C7) * T‖ < 1 := by
      have e : q * T - (β : C7) * T = (q - (β : C7)) * T := by ring
      rw [e]
      exact lt_of_le_of_lt (Frob24.mul_small le_rfl iT) hβ
    have cγ : ‖g * T - (γ : C7) * T‖ < 1 := by
      have e : g * T - (γ : C7) * T = (g - (γ : C7)) * T := by ring
      rw [e]
      exact lt_of_le_of_lt (Frob24.mul_small le_rfl iT) hγ
    have hd4 : ∀ k, k ≠ 4 →
        ‖ptK (p * T) (q * T) (g * T) S (hessDet (t * p) (1 + t * q) (t * g) X Y) Y X (τ * B) 0
          X⁻¹ k - ptK ((α : C7) * T) ((β : C7) * T) ((γ : C7) * T) S T Y X (u : C7) 0 X⁻¹ k‖ <
          1 := by
      intro k hk
      by_cases hk2 : k < 10
      · interval_cases k
        · exact cα
        · exact cβ
        · exact cγ
        · exact zz S
        · exact absurd rfl hk
        · exact zz Y
        · exact zz X
        · exact hB
        · exact zz 0
        · exact zz X⁻¹
      · rw [ptK_big (by omega), ptK_big (by omega), sub_self, norm_zero]
        exact zero_lt_one
    have iW : ∀ k, ‖ptK ((α : C7) * T) ((β : C7) * T) ((γ : C7) * T) S T Y X (u : C7) 0
        X⁻¹ k‖ ≤ 1 :=
      ptK_int (Cubic22.i_mul (TPoint.norm_nat_le_one α) iT)
        (Cubic22.i_mul (TPoint.norm_nat_le_one β) iT)
        (Cubic22.i_mul (TPoint.norm_nat_le_one γ) iT) iS iT hY.le hX.le
        (TPoint.norm_nat_le_one u) i0 hXi
    refine pair_unit hd hu hT iS hX hX1 hY.le hsu hGu ?_
    intro j hj
    exact small_of_sub (hR j hj) (cong_off (hfr j hj).1 (hfr j hj).2 iw iW hd4)

end Place

end NahmDR.Ent24
