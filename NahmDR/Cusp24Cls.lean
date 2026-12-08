import NahmDR.Cusp24Alg
import NahmDR.Deep22

/-!
# The rank-one cusp of the zero-cubic rows: the classes

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 20 (row
`R1.int`). A class is `(H, B̄, C̄)`. At a point of the class write `η = h - H` with `‖η‖ ≤ ρ`,
`ρ² = 1/7`, and let the other coordinates of the class be at most `ρ²` (`ClsPt`). A monomial
of weight `n` is at most `ρⁿ` (`norm_evalMon_wt`), so one step `stepJ M` of the computation
changes the value by at most `ρ^{M+1}` (`step_tr`). `cls_core` turns the check `clsOne` of a
class into the statement of the class: if `5/24 + u K₁₁` is at most `ρ²`, then with
`υ₂ = u - ū - υ₁ η` the value of `Γ₃` differs from `385/864` by at most `ρ³`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22

namespace NahmDR.Cusp24

/-! ## The weight bound and one step -/

/-- The sizes of the coordinates: all at most `1`, `η` at most `ρ`, the others of the class at
most `ρ²`. -/
structure Small (w : ℕ → C7) (ρ : ℝ) : Prop where
  h1 : ∀ i, ‖w i‖ ≤ 1
  h10 : ‖w 10‖ ≤ ρ
  h2 : ∀ i ∈ [11, 12, 13, 14, 15, 16, 17], ‖w i‖ ≤ ρ ^ 2

/-- A monomial of weight `n` is at most `ρⁿ`. -/
theorem norm_evalMon_wt {w : ℕ → C7} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (S : Small w ρ) (m : Mon) :
    ‖evalMon w m‖ ≤ ρ ^ wtJ m := by
  have k1 := Univ.evalMon_extract w m 10
  have h2 := Trunc22.norm_evalMon_le_sdeg S.h1 (pow_nonneg hρ0 2) [11, 12, 13, 14, 15, 16, 17]
    (by decide) S.h2 (m.set 10 0)
  have e0 : sdegL [11, 12, 13, 14, 15, 16, 17] (m.set 10 0) =
      (m.set 10 0).getD 11 0 + ((m.set 10 0).getD 12 0 + ((m.set 10 0).getD 13 0 +
        ((m.set 10 0).getD 14 0 + ((m.set 10 0).getD 15 0 + ((m.set 10 0).getD 16 0 +
          ((m.set 10 0).getD 17 0 + 0)))))) := rfl
  rw [e0, Univ.getD_set_ne m 10 11 0 (by norm_num), Univ.getD_set_ne m 10 12 0 (by norm_num),
    Univ.getD_set_ne m 10 13 0 (by norm_num), Univ.getD_set_ne m 10 14 0 (by norm_num),
    Univ.getD_set_ne m 10 15 0 (by norm_num), Univ.getD_set_ne m 10 16 0 (by norm_num),
    Univ.getD_set_ne m 10 17 0 (by norm_num)] at h2
  rw [k1, norm_mul, norm_pow]
  have b1 : ‖w 10‖ ^ m.getD 10 0 ≤ ρ ^ m.getD 10 0 := pow_le_pow_left₀ (norm_nonneg _) S.h10 _
  have b := mul_le_mul b1 h2 (norm_nonneg _) (pow_nonneg hρ0 _)
  refine b.trans_eq ?_
  rw [wtJ]
  ring

/-- **One step**: substituting for a variable its value and dropping the terms of weight above
`M` changes the value by at most `ρ^{M+1}`. -/
theorem step_tr {w : ℕ → C7} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (S : Small w ρ) {x : C7}
    (M i : ℕ) (s : QPoly) (hs : w i = eval w s) (A : QPoly × Bool)
    (hfl : (stepJ M i s A).2 = true) (hA : A.2 = true → ‖x - eval w A.1‖ ≤ ρ ^ (M + 1)) :
    ‖x - eval w (stepJ M i s A).1‖ ≤ ρ ^ (M + 1) := by
  have hfl' : (A.2 && intOK (Wt22.substVarB i s A.1)) = true := hfl
  rw [Bool.and_eq_true] at hfl'
  have h1 := hA hfl'.1
  have e1 : eval w (Wt22.substVarB i s A.1) = eval w A.1 := eval_subst_self w i s A.1 hs
  have e2 : eval w (Wt22.substVarB i s A.1) =
      eval w ((Wt22.substVarB i s A.1).filter fun t => decide (wtJ t.1 ≤ M)) +
        eval w ((Wt22.substVarB i s A.1).filter fun t => !decide (wtJ t.1 ≤ M)) :=
    BP.eval_filter_add w (fun t => decide (wtJ t.1 ≤ M)) (Wt22.substVarB i s A.1)
  have e3 : (stepJ M i s A).1 =
      (Wt22.substVarB i s A.1).filter fun t => decide (wtJ t.1 ≤ M) := rfl
  have hdrop : ‖eval w ((Wt22.substVarB i s A.1).filter fun t => !decide (wtJ t.1 ≤ M))‖ ≤
      ρ ^ (M + 1) := by
    refine BP.norm_eval_le (pow_nonneg hρ0 _) _ fun t ht => ?_
    obtain ⟨ht1, ht2⟩ := List.mem_filter.mp ht
    have hti : ¬ 7 ∣ t.2.den := of_decide_eq_true (List.all_eq_true.mp hfl'.2 t ht1)
    have hwt : M + 1 ≤ wtJ t.1 := by
      have hlt : ¬ wtJ t.1 ≤ M := by simpa using ht2
      omega
    exact ⟨hti, (norm_evalMon_wt hρ0 S t.1).trans (pow_le_pow_of_le_one hρ0 hρ1 hwt)⟩
  have e4 : x - eval w (stepJ M i s A).1 = (x - eval w A.1) +
      eval w ((Wt22.substVarB i s A.1).filter fun t => !decide (wtJ t.1 ≤ M)) := by
    rw [e3, ← e1, e2]
    ring
  rw [e4]
  exact FlatExtra.nle_add h1 hdrop

/-- The steps that depend on `H`. -/
theorem stageH_tr {w : ℕ → C7} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (S : Small w ρ) {x : C7}
    (M H : ℕ) (P : QPoly) (s0 : w 0 = eval w (shiftP H 10))
    (s3 : w 3 = eval w (shiftP (H * H) 11)) (s4 : w 4 = eval w (shiftP H 12))
    (s8 : w 8 = eval w (sLin H)) (hfl : (stageH M H P).2 = true) (hx : x = eval w P) :
    ‖x - eval w (stageH M H P).1‖ ≤ ρ ^ (M + 1) := by
  unfold stageH at hfl ⊢
  exact step_tr hρ0 hρ1 S M 8 (sLin H) s8
    (stepJ M 4 (shiftP H 12) (stepJ M 3 (shiftP (H * H) 11)
      (stepJ M 0 (shiftP H 10) (P, intOK P)))) hfl fun f =>
    step_tr hρ0 hρ1 S M 4 (shiftP H 12) s4
      (stepJ M 3 (shiftP (H * H) 11) (stepJ M 0 (shiftP H 10) (P, intOK P))) f fun f =>
      step_tr hρ0 hρ1 S M 3 (shiftP (H * H) 11) s3 (stepJ M 0 (shiftP H 10) (P, intOK P)) f
        fun f => step_tr hρ0 hρ1 S M 0 (shiftP H 10) s0 (P, intOK P) f fun _ => by
          show ‖x - eval w P‖ ≤ ρ ^ (M + 1)
          rw [hx, sub_self, norm_zero]
          exact pow_nonneg hρ0 _

/-- The steps `B = B̄ + π_B`, `C = C̄ + π_C`. -/
theorem stageC_tr {w : ℕ → C7} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (S : Small w ρ) {x : C7}
    (M Bb Cb : ℕ) (A : QPoly × Bool) (s6 : w 6 = eval w (shiftP Bb 13))
    (s7 : w 7 = eval w (shiftP Cb 14)) (hfl : (stageC M Bb Cb A).2 = true)
    (hA : A.2 = true → ‖x - eval w A.1‖ ≤ ρ ^ (M + 1)) :
    ‖x - eval w (stageC M Bb Cb A).1‖ ≤ ρ ^ (M + 1) := by
  unfold stageC at hfl ⊢
  exact step_tr hρ0 hρ1 S M 7 (shiftP Cb 14) s7 (stepJ M 6 (shiftP Bb 13) A) hfl fun f =>
    step_tr hρ0 hρ1 S M 6 (shiftP Bb 13) s6 A f hA

/-! ## The substituted polynomials -/

theorem eval_shiftP (w : ℕ → C7) (n i : ℕ) : eval w (shiftP n i) = (n : C7) + w i := by
  rw [shiftP, eval_add, eval_cC', eval_xC']

theorem eval_sLin (w : ℕ → C7) (H : ℕ) :
    eval w (sLin H) = ((sig H : ℚ) : C7) * w 10 + w 17 := by
  rw [sLin, eval_add, eval_smul, zeta, eval_xC', eval_xC', algebraMap_F]

theorem eval_uSub (w : ℕ → C7) (U : ℕ × ℕ) :
    eval w (uSub U) = (U.1 : C7) + (U.2 : C7) * w 10 + w 15 := by
  rw [uSub, eval_add, eval_add, eval_cC', eval_smul, zeta, eval_xC', eval_xC', algebraMap_F,
    Rat.cast_natCast]

theorem eval_linP (w : ℕ → C7) (k0 k1 : ℚ) :
    eval w (linP k0 k1) = (k0 : C7) + (k1 : C7) * w 10 := by
  rw [linP, eval_add, eval_const, eval_smul, zeta, eval_xC', algebraMap_F, algebraMap_F]

/-! ## A class -/

/-- A point of the class `(H, B̄, C̄)`: `h = H + η`, `α = H² + π_α`, `z = H + π_z`,
`B = B̄ + π_B`, `C = C̄ + π_C`, `s = σ₁ η + ς₂`, with `‖η‖ ≤ ρ` and the other increments at
most `ρ²`. The coordinate `15` (`υ₂`) is free. -/
structure ClsPt (w : ℕ → C7) (ρ : ℝ) (H Bb Cb : ℕ) : Prop where
  h1 : ∀ i, ‖w i‖ ≤ 1
  h10 : ‖w 10‖ ≤ ρ
  h11 : ‖w 11‖ ≤ ρ ^ 2
  h12 : ‖w 12‖ ≤ ρ ^ 2
  h13 : ‖w 13‖ ≤ ρ ^ 2
  h14 : ‖w 14‖ ≤ ρ ^ 2
  h16 : ‖w 16‖ ≤ ρ ^ 2
  h17 : ‖w 17‖ ≤ ρ ^ 2
  e0 : w 0 = (H : C7) + w 10
  e3 : w 3 = ((H * H : ℕ) : C7) + w 11
  e4 : w 4 = (H : C7) + w 12
  e6 : w 6 = (Bb : C7) + w 13
  e7 : w 7 = (Cb : C7) + w 14
  e8 : w 8 = ((sig H : ℚ) : C7) * w 10 + w 17

/-- The point with `υ₂ = y`. -/
theorem small_upd {w : ℕ → C7} {ρ : ℝ} {H Bb Cb : ℕ} (P : ClsPt w ρ H Bb Cb)
    (hρ21 : ρ ^ 2 ≤ 1) {y : C7} (hy : ‖y‖ ≤ ρ ^ 2) : Small (Function.update w 15 y) ρ := by
  refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
  · by_cases h15 : i = 15
    · rw [h15, Function.update_self]
      exact hy.trans hρ21
    · rw [Function.update_of_ne h15]
      exact P.h1 i
  · rw [Function.update_of_ne (by norm_num : (10 : ℕ) ≠ 15)]
    exact P.h10
  · have hi' : i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by
      simpa using hi
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Function.update_of_ne (by norm_num : (11 : ℕ) ≠ 15)]
      exact P.h11
    · rw [Function.update_of_ne (by norm_num : (12 : ℕ) ≠ 15)]
      exact P.h12
    · rw [Function.update_of_ne (by norm_num : (13 : ℕ) ≠ 15)]
      exact P.h13
    · rw [Function.update_of_ne (by norm_num : (14 : ℕ) ≠ 15)]
      exact P.h14
    · rw [Function.update_self]
      exact hy
    · rw [Function.update_of_ne (by norm_num : (16 : ℕ) ≠ 15)]
      exact P.h16
    · rw [Function.update_of_ne (by norm_num : (17 : ℕ) ≠ 15)]
      exact P.h17

/-- The substitutions hold at the point with `υ₂ = y`. -/
theorem subs_upd {w : ℕ → C7} {ρ : ℝ} {H Bb Cb : ℕ} (P : ClsPt w ρ H Bb Cb) (y : C7) :
    Function.update w 15 y 0 = eval (Function.update w 15 y) (shiftP H 10) ∧
      Function.update w 15 y 3 = eval (Function.update w 15 y) (shiftP (H * H) 11) ∧
      Function.update w 15 y 4 = eval (Function.update w 15 y) (shiftP H 12) ∧
      Function.update w 15 y 8 = eval (Function.update w 15 y) (sLin H) ∧
      Function.update w 15 y 6 = eval (Function.update w 15 y) (shiftP Bb 13) ∧
      Function.update w 15 y 7 = eval (Function.update w 15 y) (shiftP Cb 14) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eval_shiftP, Function.update_of_ne (by norm_num : (0 : ℕ) ≠ 15),
      Function.update_of_ne (by norm_num : (10 : ℕ) ≠ 15)]
    exact P.e0
  · rw [eval_shiftP, Function.update_of_ne (by norm_num : (3 : ℕ) ≠ 15),
      Function.update_of_ne (by norm_num : (11 : ℕ) ≠ 15)]
    exact P.e3
  · rw [eval_shiftP, Function.update_of_ne (by norm_num : (4 : ℕ) ≠ 15),
      Function.update_of_ne (by norm_num : (12 : ℕ) ≠ 15)]
    exact P.e4
  · rw [eval_sLin, Function.update_of_ne (by norm_num : (8 : ℕ) ≠ 15),
      Function.update_of_ne (by norm_num : (10 : ℕ) ≠ 15),
      Function.update_of_ne (by norm_num : (17 : ℕ) ≠ 15)]
    exact P.e8
  · rw [eval_shiftP, Function.update_of_ne (by norm_num : (6 : ℕ) ≠ 15),
      Function.update_of_ne (by norm_num : (13 : ℕ) ≠ 15)]
    exact P.e6
  · rw [eval_shiftP, Function.update_of_ne (by norm_num : (7 : ℕ) ≠ 15),
      Function.update_of_ne (by norm_num : (14 : ℕ) ≠ 15)]
    exact P.e7

/-! ## What the check of a class says -/

/-- `K₁₁` in the class, truncated at weight one. -/
def kapOf (A1 : QPoly × Bool) (Bb Cb : ℕ) : QPoly × Bool := stageC 1 Bb Cb A1

/-- `κ₀`. -/
def k0Of (A1 : QPoly × Bool) (Bb Cb : ℕ) : ℚ := coefAt mon0 (kapOf A1 Bb Cb).1

/-- `κ₁`. -/
def k1Of (A1 : QPoly × Bool) (Bb Cb : ℕ) : ℚ := coefAt monE (kapOf A1 Bb Cb).1

/-- `(ū, υ₁)`. -/
def UOf (A1 : QPoly × Bool) (Bb Cb : ℕ) : ℕ × ℕ := findU (k0Of A1 Bb Cb) (k1Of A1 Bb Cb)

/-- `Γ₃` in the class at `u = ū + υ₁ η + υ₂`, truncated at weight two. -/
def gOf (U : ℕ × ℕ) (A3 : QPoly × Bool) (Bb Cb : ℕ) : QPoly × Bool :=
  stepJ 2 9 (uSub U) (stageC 2 Bb Cb A3)

theorem clsOne_facts {A1 A3 : QPoly × Bool} {Bb Cb : ℕ} (h : clsOne A1 A3 Bb Cb = true) :
    (kapOf A1 Bb Cb).2 = true ∧
      normalize (kapOf A1 Bb Cb).1 = normalize (linP (k0Of A1 Bb Cb) (k1Of A1 Bb Cb)) ∧
      i7 (k0Of A1 Bb Cb) = true ∧ i7 (k1Of A1 Bb Cb) = true ∧
      uOK (k0Of A1 Bb Cb) (k1Of A1 Bb Cb) (UOf A1 Bb Cb) = true ∧
      (gOf (UOf A1 Bb Cb) A3 Bb Cb).2 = true ∧
      gamOK (normalize (sub (gOf (UOf A1 Bb Cb) A3 Bb Cb).1 (const nvC (385 / 864)))) = true := by
  simp only [clsOne, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, -⟩, e⟩, f⟩, g⟩, hh⟩ := h
  exact ⟨a, of_decide_eq_true b, c, e, f, g, hh⟩

/-! ## Rational numbers -/

theorem intQ_add' {c c' : ℚ} (h : ¬ 7 ∣ c.den) (h' : ¬ 7 ∣ c'.den) : ¬ 7 ∣ (c + c').den := by
  intro h7
  have hd : (c + c').den ∣ c.den * c'.den := Rat.add_den_dvd c c'
  rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 7)).mp (h7.trans hd) with h1 | h1
  · exact h h1
  · exact h' h1

theorem intQ_mul' {c c' : ℚ} (h : ¬ 7 ∣ c.den) (h' : ¬ 7 ∣ c'.den) : ¬ 7 ∣ (c * c').den := by
  intro h7
  have hd : (c * c').den ∣ c.den * c'.den := Rat.mul_den_dvd c c'
  rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 7)).mp (h7.trans hd) with h1 | h1
  · exact h h1
  · exact h' h1

theorem intQ_nat (n : ℕ) : ¬ 7 ∣ ((n : ℚ)).den := by simp

theorem intQ_524 : ¬ 7 ∣ ((5 / 24 : ℚ)).den := by native_decide

theorem norm_524 : ‖(5 / 24 : C7)‖ = 1 := by
  have a5 : ‖(5 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 5) (by decide)
  have a24 : ‖(24 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 24) (by decide)
  rw [norm_div, a5, a24, div_one]

theorem nsub {x y : C7} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact FlatExtra.nle_add hx (by rwa [norm_neg])

/-! ## The statement of a class -/

/-- The first half: `K₁₁ ≡ κ₀ + κ₁ η` modulo `ρ²`, the sizes of `κ₀, κ₁`, the congruences for
`(ū, υ₁)`, and `κ₀ + κ₁ η` is a unit. -/
theorem cls_pre {w : ℕ → C7} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ^ 2 = 7⁻¹) {H Bb Cb : ℕ}
    (P : ClsPt w ρ H Bb Cb) {K G : QPoly}
    (hc : clsOne (stageH 1 H K) (stageH 2 H G) Bb Cb = true) {k11 : C7}
    (hK : ∀ y : C7, eval (Function.update w 15 y) K = k11) :
    ∃ (k0 k1 : ℚ) (U : ℕ × ℕ),
      ‖k11 - ((k0 : C7) + (k1 : C7) * w 10)‖ ≤ ρ ^ 2 ∧ ‖(k1 : C7)‖ ≤ 1 ∧
      ‖(U.1 : C7) * (k0 : C7) + 5 / 24‖ ≤ 7⁻¹ ∧
      ‖(U.1 : C7) * (k1 : C7) + (U.2 : C7) * (k0 : C7)‖ ≤ 7⁻¹ ∧
      ‖(k0 : C7) + (k1 : C7) * w 10‖ = 1 ∧
      (gOf U (stageH 2 H G) Bb Cb).2 = true ∧
      gamOK (normalize (sub (gOf U (stageH 2 H G) Bb Cb).1 (const nvC (385 / 864)))) = true := by
  have hρ1 : ρ ≤ 1 := by
    by_contra hc1
    push_neg at hc1
    have h2 : 1 < ρ ^ 2 := by nlinarith
    rw [hρ2] at h2
    norm_num at h2
  have hρlt : ρ < 1 := by
    refine lt_of_le_of_ne hρ1 fun e => ?_
    rw [e] at hρ2
    norm_num at hρ2
  have hρ21 : ρ ^ 2 ≤ 1 := by
    rw [hρ2]
    norm_num
  obtain ⟨fk, fl, fi0, fi1, fu, fg, fG⟩ := clsOne_facts hc
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℚ, k0 = k0Of (stageH 1 H K) Bb Cb := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ k1 : ℚ, k1 = k1Of (stageH 1 H K) Bb Cb := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ × ℕ, U = UOf (stageH 1 H K) Bb Cb := ⟨_, rfl⟩
  rw [← hU] at fu fg fG
  rw [← hk0, ← hk1] at fl fu
  rw [← hk0] at fi0
  rw [← hk1] at fi1
  refine ⟨k0, k1, U, ?_⟩
  -- the point with `υ₂ = 0` and the value of `K₁₁`
  have S0 : Small (Function.update w 15 0) ρ :=
    small_upd P hρ21 (y := 0) (by
      rw [norm_zero]
      exact pow_nonneg hρ0 _)
  obtain ⟨s0, s3, s4, s8, s6, s7⟩ := subs_upd P 0
  have c1 : ‖k11 - eval (Function.update w 15 0) (stageC 1 Bb Cb (stageH 1 H K)).1‖ ≤
      ρ ^ (1 + 1) :=
    stageC_tr hρ0 hρ1 S0 1 Bb Cb (stageH 1 H K) s6 s7 fk fun f =>
      stageH_tr hρ0 hρ1 S0 1 H K s0 s3 s4 s8 f (hK 0).symm
  have ek : eval (Function.update w 15 0) (stageC 1 Bb Cb (stageH 1 H K)).1 =
      (k0 : C7) + (k1 : C7) * w 10 := by
    have e1 := Univ.eval_normalize (Function.update w 15 0) (kapOf (stageH 1 H K) Bb Cb).1
    rw [fl, Univ.eval_normalize, eval_linP,
      Function.update_of_ne (by norm_num : (10 : ℕ) ≠ 15)] at e1
    exact e1.symm
  have c2 : ‖k11 - ((k0 : C7) + (k1 : C7) * w 10)‖ ≤ ρ ^ 2 := by
    rw [ek] at c1
    exact c1
  -- the sizes of the rational numbers
  have di0 : ¬ 7 ∣ k0.den := of_decide_eq_true fi0
  have di1 : ¬ 7 ∣ k1.den := of_decide_eq_true fi1
  have nk0 : ‖(k0 : C7)‖ ≤ 1 := by
    have h := UTop.norm_coeff_le di0
    rwa [algebraMap_F] at h
  have nk1 : ‖(k1 : C7)‖ ≤ 1 := by
    have h := UTop.norm_coeff_le di1
    rwa [algebraMap_F] at h
  have fu' := fu
  unfold uOK d7 at fu'
  rw [Bool.and_eq_true] at fu'
  have dA : ‖(U.1 : C7) * (k0 : C7) + 5 / 24‖ ≤ 7⁻¹ := by
    have h := Univ.norm_coeff_le_seventh
      (intQ_add' (intQ_mul' (intQ_nat U.1) di0) intQ_524) (of_decide_eq_true fu'.1)
    rw [algebraMap_F] at h
    push_cast at h
    exact h
  have dB : ‖(U.1 : C7) * (k1 : C7) + (U.2 : C7) * (k0 : C7)‖ ≤ 7⁻¹ := by
    have h := Univ.norm_coeff_le_seventh
      (intQ_add' (intQ_mul' (intQ_nat U.1) di1) (intQ_mul' (intQ_nat U.2) di0))
      (of_decide_eq_true fu'.2)
    rw [algebraMap_F] at h
    push_cast at h
    exact h
  have nU1 : ‖(U.1 : C7)‖ ≤ 1 := FlatExtra.norm_nat_le _
  -- `κ₀` is a unit, and so is `κ₀ + κ₁ η`
  have nu0 : ‖(U.1 : C7) * (k0 : C7)‖ = 1 := by
    have hlt : ‖(U.1 : C7) * (k0 : C7) - -(5 / 24)‖ < ‖(-(5 / 24) : C7)‖ := by
      rw [sub_neg_eq_add, norm_neg, norm_524]
      exact lt_of_le_of_lt dA (by norm_num)
    have h := UCensus.norm_eq_of_sub_lt hlt
    rwa [norm_neg, norm_524] at h
  have nk0' : ‖(k0 : C7)‖ = 1 := by
    refine le_antisymm nk0 ?_
    rw [norm_mul] at nu0
    calc (1 : ℝ) = ‖(U.1 : C7)‖ * ‖(k0 : C7)‖ := nu0.symm
      _ ≤ 1 * ‖(k0 : C7)‖ := mul_le_mul_of_nonneg_right nU1 (norm_nonneg _)
      _ = ‖(k0 : C7)‖ := one_mul _
  have nkη : ‖(k1 : C7) * w 10‖ ≤ ρ := by
    rw [norm_mul]
    exact (mul_le_mul nk1 P.h10 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have nκ : ‖(k0 : C7) + (k1 : C7) * w 10‖ = 1 := by
    have hlt : ‖(k0 : C7) + (k1 : C7) * w 10 - (k0 : C7)‖ < ‖(k0 : C7)‖ := by
      rw [add_sub_cancel_left, nk0']
      exact lt_of_le_of_lt nkη hρlt
    rw [UCensus.norm_eq_of_sub_lt hlt, nk0']
  exact ⟨c2, nk1, dA, dB, nκ, fg, fG⟩

/-- **`K₁₁` is a unit** at a point of a class. -/
theorem cls_K {w : ℕ → C7} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ^ 2 = 7⁻¹) {H Bb Cb : ℕ}
    (P : ClsPt w ρ H Bb Cb) {K G : QPoly}
    (hc : clsOne (stageH 1 H K) (stageH 2 H G) Bb Cb = true) {k11 : C7}
    (hK : ∀ y : C7, eval (Function.update w 15 y) K = k11) : ‖k11‖ = 1 := by
  obtain ⟨k0, k1, U, c2, -, -, -, nκ, -, -⟩ := cls_pre hρ0 hρ2 P hc hK
  have hlt : ‖k11 - ((k0 : C7) + (k1 : C7) * w 10)‖ < ‖(k0 : C7) + (k1 : C7) * w 10‖ := by
    rw [nκ]
    refine lt_of_le_of_lt c2 ?_
    rw [hρ2]
    norm_num
  rw [UCensus.norm_eq_of_sub_lt hlt, nκ]

/-- **A class.** If `5/24 + u K₁₁` is at most `ρ²` at a point of the class `(H, B̄, C̄)`, then
for a suitable value `y` of `υ₂` (namely `u - ū - υ₁ η`) the value of `Γ₃` differs from
`385/864` by at most `ρ³`. -/
theorem cls_core {w : ℕ → C7} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ^ 2 = 7⁻¹) {H Bb Cb : ℕ}
    (P : ClsPt w ρ H Bb Cb) {K G : QPoly}
    (hc : clsOne (stageH 1 H K) (stageH 2 H G) Bb Cb = true) {k11 : C7}
    (hK : ∀ y : C7, eval (Function.update w 15 y) K = k11)
    (h1 : ‖5 / 24 + w 9 * k11‖ ≤ ρ ^ 2) :
    ∃ y : C7, ‖eval (Function.update w 15 y) G - 385 / 864‖ ≤ ρ ^ 3 := by
  have hρ1 : ρ ≤ 1 := by
    by_contra hc1
    push_neg at hc1
    have h2 : 1 < ρ ^ 2 := by nlinarith
    rw [hρ2] at h2
    norm_num at h2
  have hρ21 : ρ ^ 2 ≤ 1 := by
    rw [hρ2]
    norm_num
  obtain ⟨k0, k1, U, c2, nk1, dA, dB, nκ, fg, fG⟩ := cls_pre hρ0 hρ2 P hc hK
  have nU2 : ‖(U.2 : C7)‖ ≤ 1 := FlatExtra.norm_nat_le _
  have n9 : ‖w 9‖ ≤ 1 := P.h1 9
  have h7 : (7⁻¹ : ℝ) = ρ ^ 2 := hρ2.symm
  -- `υ₂`
  obtain ⟨y, hy⟩ : ∃ y : C7, y = w 9 - (U.1 : C7) - (U.2 : C7) * w 10 := ⟨_, rfl⟩
  have key : y * ((k0 : C7) + (k1 : C7) * w 10) =
      5 / 24 + w 9 * k11 - w 9 * (k11 - ((k0 : C7) + (k1 : C7) * w 10)) -
        ((U.1 : C7) * (k0 : C7) + 5 / 24 +
          ((U.1 : C7) * (k1 : C7) + (U.2 : C7) * (k0 : C7)) * w 10 +
            (U.2 : C7) * (k1 : C7) * w 10 ^ 2) := by
    rw [hy]
    ring
  have t2 : ‖w 9 * (k11 - ((k0 : C7) + (k1 : C7) * w 10))‖ ≤ ρ ^ 2 := by
    rw [norm_mul]
    exact (mul_le_mul n9 c2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have t3 : ‖(U.1 : C7) * (k0 : C7) + 5 / 24‖ ≤ ρ ^ 2 := by
    rw [← h7]
    exact dA
  have t4 : ‖((U.1 : C7) * (k1 : C7) + (U.2 : C7) * (k0 : C7)) * w 10‖ ≤ ρ ^ 2 := by
    rw [norm_mul, ← h7]
    exact (mul_le_mul dB (P.h10.trans hρ1) (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)
  have t5 : ‖(U.2 : C7) * (k1 : C7) * w 10 ^ 2‖ ≤ ρ ^ 2 := by
    rw [norm_mul, norm_mul, norm_pow]
    have a1 : ‖(U.2 : C7)‖ * ‖(k1 : C7)‖ ≤ 1 :=
      (mul_le_mul nU2 nk1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have a2 : ‖w 10‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) P.h10 2
    exact (mul_le_mul a1 a2 (pow_nonneg (norm_nonneg _) _) zero_le_one).trans_eq (one_mul _)
  have ny : ‖y‖ ≤ ρ ^ 2 := by
    have h := congrArg norm key
    rw [norm_mul, nκ, mul_one] at h
    rw [h]
    exact nsub (nsub h1 t2) (FlatExtra.nle_add (FlatExtra.nle_add t3 t4) t5)
  -- the point with `υ₂ = y` and the value of `Γ₃`
  refine ⟨y, ?_⟩
  have S1 : Small (Function.update w 15 y) ρ := small_upd P hρ21 ny
  obtain ⟨r0, r3, r4, r8, r6, r7⟩ := subs_upd P y
  have r9 : Function.update w 15 y 9 = eval (Function.update w 15 y) (uSub U) := by
    rw [eval_uSub, Function.update_of_ne (by norm_num : (9 : ℕ) ≠ 15),
      Function.update_of_ne (by norm_num : (10 : ℕ) ≠ 15), Function.update_self, hy]
    ring
  have c3 : ‖eval (Function.update w 15 y) G -
      eval (Function.update w 15 y) (gOf U (stageH 2 H G) Bb Cb).1‖ ≤ ρ ^ (2 + 1) :=
    step_tr hρ0 hρ1 S1 2 9 (uSub U) r9 (stageC 2 Bb Cb (stageH 2 H G)) fg fun f =>
      stageC_tr hρ0 hρ1 S1 2 Bb Cb (stageH 2 H G) r6 r7 f fun f =>
        stageH_tr hρ0 hρ1 S1 2 H G r0 r3 r4 r8 f rfl
  have fG' := fG
  unfold gamOK at fG'
  have c4 : ‖eval (Function.update w 15 y)
      (normalize (sub (gOf U (stageH 2 H G) Bb Cb).1 (const nvC (385 / 864))))‖ ≤ ρ ^ 3 := by
    refine Top5.norm_eval_le_of_terms (pow_nonneg hρ0 _) _ fun t ht => ?_
    have h0 := List.all_eq_true.mp fG' t ht
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h0
    obtain ⟨hi, hcase⟩ := h0
    have hti : ¬ 7 ∣ t.2.den := of_decide_eq_true hi
    have hm := norm_evalMon_wt hρ0 S1 t.1
    rcases hcase with h49 | ⟨h7', hwt⟩
    · have h49a : (49 : ℤ) ∣ t.2.num := of_decide_eq_true h49
      have h49' : (7 : ℤ) ^ 2 ∣ t.2.num := by
        norm_num
        exact h49a
      have hc49 := Deep22.norm_ratC_le hti h49'
      have hm1 : ‖evalMon (Function.update w 15 y) t.1‖ ≤ 1 :=
        hm.trans (pow_le_one₀ hρ0 hρ1)
      have e : (7⁻¹ : ℝ) ^ 2 = ρ ^ 4 := by
        rw [h7]
        ring
      rw [e] at hc49
      calc ‖algebraMap ℚ C7 t.2‖ * ‖evalMon (Function.update w 15 y) t.1‖ ≤ ρ ^ 4 * 1 :=
            mul_le_mul hc49 hm1 (norm_nonneg _) (pow_nonneg hρ0 _)
        _ = ρ ^ 4 := mul_one _
        _ ≤ ρ ^ 3 := pow_le_pow_of_le_one hρ0 hρ1 (by norm_num)
    · have h7a : (7 : ℤ) ∣ t.2.num := of_decide_eq_true h7'
      have hc7 := Univ.norm_coeff_le_seventh hti h7a
      rw [h7] at hc7
      have hm1 : ‖evalMon (Function.update w 15 y) t.1‖ ≤ ρ ^ 1 :=
        hm.trans (pow_le_pow_of_le_one hρ0 hρ1 hwt)
      calc ‖algebraMap ℚ C7 t.2‖ * ‖evalMon (Function.update w 15 y) t.1‖ ≤ ρ ^ 2 * ρ ^ 1 :=
            mul_le_mul hc7 hm1 (norm_nonneg _) (pow_nonneg hρ0 _)
        _ = ρ ^ 3 := by ring
  have e5 : eval (Function.update w 15 y)
      (normalize (sub (gOf U (stageH 2 H G) Bb Cb).1 (const nvC (385 / 864)))) =
      eval (Function.update w 15 y) (gOf U (stageH 2 H G) Bb Cb).1 - 385 / 864 := by
    rw [Univ.eval_normalize, eval_sub, eval_const, algebraMap_F]
    norm_num
  rw [e5] at c4
  have e6 : eval (Function.update w 15 y) G - 385 / 864 =
      (eval (Function.update w 15 y) G -
        eval (Function.update w 15 y) (gOf U (stageH 2 H G) Bb Cb).1) +
      (eval (Function.update w 15 y) (gOf U (stageH 2 H G) Bb Cb).1 - 385 / 864) := by ring
  rw [e6]
  exact FlatExtra.nle_add c3 c4

end NahmDR.Cusp24
