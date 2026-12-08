import NahmDR.Ent24Pair
import NahmDR.Ent24JacData
import NahmDR.Ent24TwoData

/-!
# The isolated points of the entry table: two places at one residue point

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.3.
The analytic half of the uniqueness of an isolated point over its residue.

Let `(X, Y)` and `(X′, Y′)` be two places of one matrix `(tp, 1 + tq; 1 + tq, tg)` and one
shift, both at equal depth `‖D‖ = ‖t‖` (`EqPl`), with `Ψ₂ = Ψ₃ = Ψ₄ = 0`. They differ only in
`X` and in `σ = (XY − 1)/t = S/T`: `Y = X⁻¹(1 + tσ)` and
`D = tσ + t(pY + gX − 2q) + t²(pg − q²)`. Let `ρ ≥ ‖X − X′‖, ‖σ − σ′‖`, `ρ > 0`.

* `ka_two`: `‖KA j(z) − KA j(z′)‖ ≤ ‖t‖ρ` at the scaled points `z = (p, q, g, σ, D, Y, X, τB, τ,
  X⁻¹)`. The computation `KA j` is exact up to a remainder of weight at least `2j + 1` that is
  the same polynomial at both places (`BP24Val.val_KA` for a family of two points), and
  `BP24Est.norm_remA` bounds its difference.
* `red_two`: `‖R′ⱼ(z) − R′ⱼ(z′)‖ < ρ`, from the congruence
  `KA j ≡ X^{eⱼ} G₀^{j+1} (X − τB)² R′ⱼ + τ (KA j)_τ` modulo `7` (`Ent24TwoData.lean`): a
  congruence modulo `7` moves the difference by at most `7⁻¹ρ`, the terms in `τ` by `‖τ‖ρ`, and
  the unit factor is divided out.
* `dd_eval`: the exact divided differences of `Ent24JacDefs.lean`, evaluated.
* `two_lin`: for `j = 2, 3, 4`,
  `‖(σ − σ′) Q₃ⱼ(W) + (X − X′) Q₆ⱼ(W)‖ < ρ` at `W = (p, q, g, σ, σ′, X′, X, τB, τ, X⁻¹)`.

With the Jacobian test (`Ent24JacData.jacChk_ok`) this gives `X = X′` and `σ = σ′`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.Lemma223 NahmDR.BP

namespace NahmDR.Ent24

/-! ## Points -/

section Pts

variable {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : C7}

/-- Two points whose first four coordinates differ by the factor `c`. -/
theorem ptK_smul {c : C7} (e0 : x0 = c * y0) (e1 : x1 = c * y1) (e2 : x2 = c * y2)
    (e3 : x3 = c * y3) : ∀ k, k ≤ 3 → ptK x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 k =
      c * ptK y0 y1 y2 y3 x4 x5 x6 x7 x8 x9 k := by
  intro k hk
  interval_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact e3

theorem ptK_rest : ∀ k, 3 < k → ptK x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 k =
    ptK y0 y1 y2 y3 x4 x5 x6 x7 x8 x9 k := by
  intro k hk
  by_cases hk2 : k < 10
  · interval_cases k <;> rfl
  · rw [ptK_big (by omega), ptK_big (by omega)]

/-- The differences of the coordinates, with the sizes `sigA c`. -/
theorem ptK_dsig {c r : ℝ} (hr : 0 ≤ r) (d0 : ‖x0 - y0‖ ≤ c * r) (d1 : ‖x1 - y1‖ ≤ c * r)
    (d2 : ‖x2 - y2‖ ≤ c * r) (d3 : ‖x3 - y3‖ ≤ c * r) (d4 : ‖x4 - y4‖ ≤ c * r)
    (d5 : ‖x5 - y5‖ ≤ 1 * r) (d6 : ‖x6 - y6‖ ≤ 1 * r) (d7 : ‖x7 - y7‖ ≤ 1 * r)
    (d8 : ‖x8 - y8‖ ≤ 1 * r) (d9 : ‖x9 - y9‖ ≤ 1 * r) :
    ∀ k, ‖ptK x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 k - ptK y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 k‖ ≤
      sigA c k * r := by
  intro k
  by_cases hk : k < 10
  · interval_cases k
    · exact d0
    · exact d1
    · exact d2
    · exact d3
    · exact d4
    · exact d5
    · exact d6
    · exact d7
    · exact d8
    · exact d9
  · rw [ptK_big (by omega), ptK_big (by omega), sub_self, norm_zero]
    unfold sigA
    rw [if_neg (by omega), one_mul]
    exact hr

/-- The differences of the coordinates. -/
theorem ptK_dle {r : ℝ} (hr : 0 ≤ r) (d0 : ‖x0 - y0‖ ≤ r) (d1 : ‖x1 - y1‖ ≤ r)
    (d2 : ‖x2 - y2‖ ≤ r) (d3 : ‖x3 - y3‖ ≤ r) (d4 : ‖x4 - y4‖ ≤ r) (d5 : ‖x5 - y5‖ ≤ r)
    (d6 : ‖x6 - y6‖ ≤ r) (d7 : ‖x7 - y7‖ ≤ r) (d8 : ‖x8 - y8‖ ≤ r) (d9 : ‖x9 - y9‖ ≤ r) :
    ∀ k, ‖ptK x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 k - ptK y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 k‖ ≤ r := by
  intro k
  by_cases hk : k < 10
  · interval_cases k
    · exact d0
    · exact d1
    · exact d2
    · exact d3
    · exact d4
    · exact d5
    · exact d6
    · exact d7
    · exact d8
    · exact d9
  · rw [ptK_big (by omega), ptK_big (by omega), sub_self, norm_zero]
    exact hr

end Pts

/-- The chart point of a place (`BP24Val.ChartA`). -/
def vP (t p q g B τ X Y : C7) : ℕ → C7 :=
  ptK (t * p) (1 + t * q - 1) (t * g) (X * Y - 1) (hessDet (t * p) (1 + t * q) (t * g) X Y) Y X
    (τ * B) τ X⁻¹

/-- The scaled point of a place: the four small variables divided by `t`. -/
def zP (t p q g B τ X Y : C7) : ℕ → C7 :=
  ptK p q g ((X * Y - 1) / t) (hessDet (t * p) (1 + t * q) (t * g) X Y) Y X (τ * B) τ X⁻¹

/-! ## The facts of the checks -/

theorem two_facts {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4) :
    smallOK (normalize (sub (KA j).1
        (add (mul (UF j) (Rr j)) (mul (xA 8) (tauQ (KA j).1))))) = true ∧
      intOK (tauQ (KA j).1) = true ∧ intOK (UF j) = true := by
  have hmem : j ∈ [2, 3, 4] := by
    rcases hj with rfl | rfl | rfl <;> simp
  have h0 : twoChk = true := twoChk_ok
  unfold twoChk at h0
  have he : twoOne j = true := List.all_eq_true.mp h0 j hmem
  simp only [twoOne, twoK, Bool.and_eq_true] at he
  exact ⟨he.1.1, he.1.2, he.2⟩

theorem dd_facts {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4) :
    zeroP (normalize (sub (sub (Rr j) (RSS j))
        (add (mul (sub (xA 3) (xA 4)) (Q3 j)) (mul (sub (xA 6) (xA 5)) (Q6 j))))) = true ∧
      intOK (Q3 j) = true ∧ intOK (Q6 j) = true ∧ freeL [4, 5, 9] (Rr j) = true ∧
      freeL [3, 6, 9] (RSS j) = true ∧ ∀ t ∈ Rr j, wdegA t.1 = j - 1 ∧ t.1.getD 4 0 = 0 := by
  have hmem : j ∈ [2, 3, 4] := by
    rcases hj with rfl | rfl | rfl <;> simp
  have h0 : ddChk = true := ddChk_ok
  unfold ddChk at h0
  have he : ddOne j = true := List.all_eq_true.mp h0 j hmem
  simp only [ddOne, Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := he
  refine ⟨a1, a2, a3, a4, a5, fun t ht => ?_⟩
  have h : (decide (wdegA t.1 = j - 1) && decide (t.1.getD 4 0 = 0)) = true :=
    List.all_eq_true.mp a6 t ht
  rw [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩

theorem int_Rr {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4) : intOK (Rr j) = true := by
  have hmem : j ∈ [2, 3, 4] := by
    rcases hj with rfl | rfl | rfl <;> simp
  have h0 : redChk = true := redChk_ok
  unfold redChk at h0
  rw [Bool.and_eq_true] at h0
  have he : redOne j = true := List.all_eq_true.mp h0.1 j hmem
  simp only [redOne, Bool.and_eq_true] at he
  exact he.1.2

/-- A polynomial with zero coefficients vanishes. -/
theorem eval_zeroP (w : ℕ → C7) : ∀ p : QPoly, zeroP p = true → eval w p = 0
  | [], _ => rfl
  | (m, c) :: p, h => by
    have hall : (decide (c = 0) && zeroP p) = true := h
    rw [Bool.and_eq_true] at hall
    rw [eval_cons, of_decide_eq_true hall.1, map_zero, zero_mul, zero_add]
    exact eval_zeroP w p hall.2

/-- A polynomial without the variables of `ks` has the same value at two points that agree
away from `ks`. -/
theorem eval_free {ks : List ℕ} {p : QPoly} (hp : freeL ks p = true) {v v' : ℕ → C7}
    (h : ∀ k, k ∉ ks → v k = v' k) : eval v p = eval v' p := by
  refine eval_congr p fun t ht k hk => ?_
  by_cases hm : k ∈ ks
  · have h1 : decide (t.1.getD k 0 = 0) = true :=
      List.all_eq_true.mp (List.all_eq_true.mp hp t ht) k hm
    exact absurd (of_decide_eq_true h1) hk
  · exact h k hm

theorem eval_UF (w : ℕ → C7) (j : ℕ) :
    eval w (UF j) = w 6 ^ xe j * eval w g0 ^ (j + 1) * (w 6 - w 7) ^ 2 := by
  unfold UF
  rw [eval_mul, eval_mul, eval_pow, eval_pow, eval_pow, eval_xA, eval_softF]

/-! ## `KA j` at two places -/

set_option maxHeartbeats 1000000 in
/-- **The form `KA j` at two places**: the values at the scaled points differ by at most
`‖t‖ρ`, where `ρ` bounds the differences of the coordinates. -/
theorem ka_two {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4) {t p q g B C τ X Y X' Y' : C7} {ρ : ℝ}
    (ht0 : t ≠ 0) (ht1 : ‖t‖ ≤ 1) (hρ : 0 ≤ ρ) (ip : ‖p‖ ≤ 1) (iq : ‖q‖ ≤ 1) (ig : ‖g‖ ≤ 1)
    (hC : τ * C = 1) (hτ : ‖τ‖ ≤ 1) (iB : ‖τ * B‖ ≤ 1) (hX : ‖X‖ = 1) (hX' : ‖X'‖ = 1)
    (hY : ‖Y‖ ≤ 1) (hY' : ‖Y'‖ ≤ 1) (h3 : ‖X * Y - 1‖ ≤ ‖t‖) (h3' : ‖X' * Y' - 1‖ ≤ ‖t‖)
    (h4 : ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖ ≤ ‖t‖)
    (h4' : ‖hessDet (t * p) (1 + t * q) (t * g) X' Y'‖ ≤ ‖t‖)
    (hD0 : hessDet (t * p) (1 + t * q) (t * g) X Y ≠ 0)
    (hD0' : hessDet (t * p) (1 + t * q) (t * g) X' Y' ≠ 0)
    (d3 : ‖X * Y - 1 - (X' * Y' - 1)‖ ≤ ‖t‖ * ρ)
    (d4 : ‖hessDet (t * p) (1 + t * q) (t * g) X Y -
      hessDet (t * p) (1 + t * q) (t * g) X' Y'‖ ≤ ‖t‖ * ρ)
    (d5 : ‖Y - Y'‖ ≤ ρ) (d6 : ‖X - X'‖ ≤ ρ)
    (hΨ : Psi (t * p) (1 + t * q) (t * g) B C X Y j = 0)
    (hΨ' : Psi (t * p) (1 + t * q) (t * g) B C X' Y' j = 0) :
    ‖eval (zP t p q g B τ X Y) (KA j).1 - eval (zP t p q g B τ X' Y') (KA j).1‖ ≤
      ‖t‖ * ρ := by
  obtain ⟨hflag, hord, -, -⟩ := mid_facts hj
  have hmem : j ∈ [1, 2, 3, 4] := by
    rcases hj with rfl | rfl | rfl <;> simp
  have hX0 : X ≠ 0 := Val7.ne_zero_of_unit hX
  have hX0' : X' ≠ 0 := Val7.ne_zero_of_unit hX'
  have hXi : ‖X⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, hX, inv_one])
  have hXi' : ‖X'⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, hX', inv_one])
  have e1 : 1 + t * q - 1 = t * q := by ring
  have s0 : ‖t * p‖ ≤ ‖t‖ := Frob24.mul_small le_rfl ip
  have s1 : ‖1 + t * q - 1‖ ≤ ‖t‖ := by
    rw [e1]
    exact Frob24.mul_small le_rfl iq
  have s2 : ‖t * g‖ ≤ ‖t‖ := Frob24.mul_small le_rfl ig
  have hv : ∀ k, ‖vP t p q g B τ X Y k‖ ≤ sigA ‖t‖ k :=
    ptK_sig s0 s1 s2 h3 h4 hY hX.le iB hτ hXi
  have hv' : ∀ k, ‖vP t p q g B τ X' Y' k‖ ≤ sigA ‖t‖ k :=
    ptK_sig s0 s1 s2 h3' h4' hY' hX'.le iB hτ hXi'
  have z0 : ∀ x : C7, ‖x - x‖ ≤ ‖t‖ * ρ := fun x => by
    rw [sub_self, norm_zero]
    exact mul_nonneg (norm_nonneg _) hρ
  have z1 : ∀ x : C7, ‖x - x‖ ≤ 1 * ρ := fun x => by
    rw [sub_self, norm_zero, one_mul]
    exact hρ
  have d5' : ‖Y - Y'‖ ≤ 1 * ρ := by
    rw [one_mul]
    exact d5
  have d6' : ‖X - X'‖ ≤ 1 * ρ := by
    rw [one_mul]
    exact d6
  have d9 : ‖X⁻¹ - X'⁻¹‖ ≤ 1 * ρ := by
    rw [BP.norm_inv_sub hX hX', one_mul]
    exact d6
  have hd : ∀ k, ‖vP t p q g B τ X Y k - vP t p q g B τ X' Y' k‖ ≤ sigA ‖t‖ k * ρ :=
    ptK_dsig hρ (z0 (t * p)) (z0 (1 + t * q - 1)) (z0 (t * g)) d3 d4 d5' d6' (z1 (τ * B))
      (z1 τ) d9
  -- the computation in the four small variables, with one remainder at the two places
  obtain ⟨Rm, hRm, eRm⟩ := val_KA hmem
    (fun n => cond n (vP t p q g B τ X Y) (vP t p q g B τ X' Y'))
    (fun _ => t * p) (fun _ => 1 + t * q) (fun _ => t * g) (fun _ => B) (fun _ => C)
    (fun n => cond n X X') (fun n => cond n Y Y') (fun _ => τ)
    (fun n => by cases n; exact chartK hX0' hC; exact chartK hX0 hC)
    (fun n => by cases n; exact hD0'; exact hD0) hflag
  have eA : τ ^ (j + 1) * X ^ (3 * j) * Psi (t * p) (1 + t * q) (t * g) B C X Y j =
      eval (vP t p q g B τ X Y) (KA j).1 + eval (vP t p q g B τ X Y) Rm := eRm true
  have eB : τ ^ (j + 1) * X' ^ (3 * j) * Psi (t * p) (1 + t * q) (t * g) B C X' Y' j =
      eval (vP t p q g B τ X' Y') (KA j).1 + eval (vP t p q g B τ X' Y') Rm := eRm false
  rw [hΨ, mul_zero] at eA
  rw [hΨ', mul_zero] at eB
  have e : ∀ x : C7, x = t * (x / t) := fun x => by
    rw [mul_comm, div_mul_cancel₀ x ht0]
  have hsA : ∀ k, k ≤ 3 → vP t p q g B τ X Y k = t * zP t p q g B τ X Y k :=
    ptK_smul rfl e1 rfl (e (X * Y - 1))
  have hoA : ∀ k, 3 < k → vP t p q g B τ X Y k = zP t p q g B τ X Y k := ptK_rest
  have hsB : ∀ k, k ≤ 3 → vP t p q g B τ X' Y' k = t * zP t p q g B τ X' Y' k :=
    ptK_smul rfl e1 rfl (e (X' * Y' - 1))
  have hoB : ∀ k, 3 < k → vP t p q g B τ X' Y' k = zP t p q g B τ X' Y' k := ptK_rest
  have scA : eval (vP t p q g B τ X Y) (KA j).1 =
      t ^ (2 * j) * eval (zP t p q g B τ X Y) (KA j).1 := eval_scale hsA hoA (KA j).1 hord
  have scB : eval (vP t p q g B τ X' Y') (KA j).1 =
      t ^ (2 * j) * eval (zP t p q g B τ X' Y') (KA j).1 := eval_scale hsB hoB (KA j).1 hord
  rw [scA] at eA
  rw [scB] at eB
  have hRA : ‖eval (vP t p q g B τ X Y) Rm - eval (vP t p q g B τ X' Y') Rm‖ ≤
      ‖t‖ ^ (2 * j + 1) * ρ :=
    norm_remA (norm_nonneg _) ht1 hρ hv hv' hd (2 * j) Rm hRm
  have e2 : eval (vP t p q g B τ X Y) Rm - eval (vP t p q g B τ X' Y') Rm =
      -(t ^ (2 * j) * (eval (zP t p q g B τ X Y) (KA j).1 -
        eval (zP t p q g B τ X' Y') (KA j).1)) := by
    linear_combination eB - eA
  rw [e2, norm_neg, norm_mul, norm_pow, pow_succ, mul_assoc] at hRA
  exact le_of_mul_le_mul_left hRA (pow_pos (norm_pos_iff.mpr ht0) _)

/-! ## The reduced forms at two points -/

set_option maxHeartbeats 1000000 in
/-- **The reduced form `R′ⱼ` at two points.** If `KA j` moves by less than `ρ` between two
integral points whose coordinates differ by at most `ρ`, with the same small `τ`, then so does
`R′ⱼ`, when the unit factor is a unit at the first point and `R′ⱼ` is small at the second. -/
theorem red_two {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4) {z z' : ℕ → C7} {ρ : ℝ} (hρ : 0 < ρ)
    (iz : ∀ k, ‖z k‖ ≤ 1) (iz' : ∀ k, ‖z' k‖ ≤ 1) (hd : ∀ k, ‖z k - z' k‖ ≤ ρ)
    (h8 : z' 8 = z 8) (hτ : ‖z 8‖ < 1)
    (hK : ‖eval z (KA j).1 - eval z' (KA j).1‖ < ρ) (hU : ‖eval z (UF j)‖ = 1)
    (hR' : ‖eval z' (Rr j)‖ < 1) : ‖eval z (Rr j) - eval z' (Rr j)‖ < ρ := by
  obtain ⟨tw, iQ, iU⟩ := two_facts hj
  have h7 := BP.norm_eval_small_sub hρ.le iz iz' hd _ tw
  rw [eval_normalize, eval_normalize, eval_sub, eval_sub, eval_add, eval_add, eval_mul,
    eval_mul, eval_mul, eval_mul, eval_xA, eval_xA, h8] at h7
  have lQ : ‖eval z (tauQ (KA j).1) - eval z' (tauQ (KA j).1)‖ ≤ ρ :=
    Univ.norm_eval_sub_le iz iz' hρ.le hd _ (intQ_of_intOK iQ)
  have lU : ‖eval z (UF j) - eval z' (UF j)‖ ≤ ρ :=
    Univ.norm_eval_sub_le iz iz' hρ.le hd _ (intQ_of_intOK iU)
  have t2 : ‖z 8 * (eval z (tauQ (KA j).1) - eval z' (tauQ (KA j).1))‖ < ρ := by
    have h := BP.slt_mul_lt hρ hτ lQ
    rw [one_mul] at h
    exact h
  have t3 : ‖(eval z (KA j).1 -
        (eval z (UF j) * eval z (Rr j) + z 8 * eval z (tauQ (KA j).1))) -
      (eval z' (KA j).1 -
        (eval z' (UF j) * eval z' (Rr j) + z 8 * eval z' (tauQ (KA j).1)))‖ < ρ := by
    refine lt_of_le_of_lt h7 ?_
    have h := mul_lt_mul_of_pos_right (show (7 : ℝ)⁻¹ < 1 by norm_num) hρ
    rw [one_mul] at h
    exact h
  have t4 : ‖(eval z (UF j) - eval z' (UF j)) * eval z' (Rr j)‖ < ρ := by
    have h := BP.slt_mul_le hρ lU hR'
    rw [mul_one] at h
    exact h
  have key : eval z (UF j) * (eval z (Rr j) - eval z' (Rr j)) =
      (eval z (KA j).1 - eval z' (KA j).1) -
        z 8 * (eval z (tauQ (KA j).1) - eval z' (tauQ (KA j).1)) -
        ((eval z (KA j).1 -
            (eval z (UF j) * eval z (Rr j) + z 8 * eval z (tauQ (KA j).1))) -
          (eval z' (KA j).1 -
            (eval z' (UF j) * eval z' (Rr j) + z 8 * eval z' (tauQ (KA j).1)))) -
        (eval z (UF j) - eval z' (UF j)) * eval z' (Rr j) := by ring
  have n : ‖eval z (UF j) * (eval z (Rr j) - eval z' (Rr j))‖ < ρ := by
    rw [key]
    exact Frob24.lt_sub (Frob24.lt_sub (Frob24.lt_sub hK t2) t3) t4
  rw [norm_mul, hU, one_mul] at n
  exact n

/-! ## The divided differences, evaluated -/

set_option maxHeartbeats 1000000 in
/-- **The exact divided differences of `R′ⱼ`**: the difference of the values at `(σ, X)` and
`(σ′, X′)` is `(σ − σ′) Q₃ⱼ + (X − X′) Q₆ⱼ` at the point with both. The coordinates `4, 5, 9`
of the three points are arbitrary. -/
theorem dd_eval {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4) (a0 a1 a2 s s' X X' a7 a8 : C7)
    (b4 b5 b9 c4 c5 c9 d9 : C7) :
    eval (ptK a0 a1 a2 s b4 b5 X a7 a8 b9) (Rr j) -
        eval (ptK a0 a1 a2 s' c4 c5 X' a7 a8 c9) (Rr j) =
      (s - s') * eval (ptK a0 a1 a2 s s' X' X a7 a8 d9) (Q3 j) +
        (X - X') * eval (ptK a0 a1 a2 s s' X' X a7 a8 d9) (Q6 j) := by
  obtain ⟨hz, -, -, f1, f2, -⟩ := dd_facts hj
  obtain ⟨W, hW⟩ : ∃ W : ℕ → C7, W = ptK a0 a1 a2 s s' X' X a7 a8 d9 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ → C7, V = ptK a0 a1 a2 s' s' X' X' a7 a8 d9 := ⟨_, rfl⟩
  rw [← hW]
  have W3 : W 3 = s := congrFun hW 3
  have W4 : W 4 = s' := congrFun hW 4
  have W5 : W 5 = X' := congrFun hW 5
  have W6 : W 6 = X := congrFun hW 6
  have V3 : V 3 = s' := congrFun hV 3
  have V4 : V 4 = s' := congrFun hV 4
  have V5 : V 5 = X' := congrFun hV 5
  have V6 : V 6 = X' := congrFun hV 6
  have e1 : eval (ptK a0 a1 a2 s b4 b5 X a7 a8 b9) (Rr j) = eval W (Rr j) := by
    refine eval_free f1 fun k hk => ?_
    rw [hW]
    by_cases hk2 : k < 10
    · interval_cases k <;> first | rfl | exact absurd (by decide) hk
    · rw [ptK_big (by omega), ptK_big (by omega)]
  have e2 : eval (ptK a0 a1 a2 s' c4 c5 X' a7 a8 c9) (Rr j) = eval V (Rr j) := by
    refine eval_free f1 fun k hk => ?_
    rw [hV]
    by_cases hk2 : k < 10
    · interval_cases k <;> first | rfl | exact absurd (by decide) hk
    · rw [ptK_big (by omega), ptK_big (by omega)]
  have h6 : eval V (xA 5) = V 6 := by
    rw [eval_xA, V5, V6]
  have h3 : eval V (xA 4) = V 3 := by
    rw [eval_xA, V4, V3]
  have e3 : eval V (RSS j) = eval V (Rr j) := by
    unfold RSS RS
    rw [eval_substVar_self (v := V) (i := 6) h6, eval_substVar_self (v := V) (i := 3) h3]
  have e4 : eval V (RSS j) = eval W (RSS j) := by
    refine eval_free f2 fun k hk => ?_
    rw [hV, hW]
    by_cases hk2 : k < 10
    · interval_cases k <;> first | rfl | exact absurd (by decide) hk
    · rw [ptK_big (by omega), ptK_big (by omega)]
  have id0 := eval_zeroP W _ hz
  rw [eval_normalize, eval_sub, eval_sub, eval_add, eval_mul, eval_mul, eval_sub, eval_sub,
    eval_xA, eval_xA, eval_xA, eval_xA, W3, W4, W6, W5] at id0
  rw [e1, e2, ← e3, e4]
  linear_combination id0

/-! ## A place at equal depth -/

/-- A product of powers of three units is a unit. -/
theorem unit3 {a b c : C7} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (m n k : ℕ) :
    ‖a ^ m * b ^ n * c ^ k‖ = 1 := by
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, ha, hb, hc]
  simp only [one_pow, mul_one]

/-- **A place at equal depth** `‖D‖ = ‖t‖`, with the reduced data of `mid_reduced`:
`T = t/D` is a unit, `S = (XY − 1)/D`, the soft factor `X − τB` is a unit, `G₀ ≡ X`, and the
reduced forms are small at the point of the place. -/
structure EqPl (t p q g B τ X Y T S : C7) : Prop where
  hX : ‖X‖ = 1
  hY : ‖Y‖ = 1
  hTD : T * hessDet (t * p) (1 + t * q) (t * g) X Y = t
  hSD : S * hessDet (t * p) (1 + t * q) (t * g) X Y = X * Y - 1
  uT : ‖T‖ = 1
  iS : ‖S‖ ≤ 1
  hG : ‖S * X + T * (p - 2 * q * X + g * X ^ 2) - X‖ < 1
  hsoft : ‖X - τ * B‖ = 1
  hR : ∀ j ∈ [2, 3, 4], ‖eval (ptK (p * T) (q * T) (g * T) S
    (hessDet (t * p) (1 + t * q) (t * g) X Y) Y X (τ * B) 0 X⁻¹) (Rr j)‖ < 1

namespace EqPl

variable {t p q g B τ X Y T S : C7}

/-- `σ = (XY − 1)/t = S/T`. -/
theorem sig (P : EqPl t p q g B τ X Y T S) (ht0 : t ≠ 0) : T * ((X * Y - 1) / t) = S := by
  have hσ : (X * Y - 1) / t * t = X * Y - 1 := div_mul_cancel₀ _ ht0
  refine mul_right_cancel₀ ht0 ?_
  linear_combination T * hσ - T * P.hSD + S * P.hTD

theorem nD (P : EqPl t p q g B τ X Y T S) :
    ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖ = ‖t‖ := by
  have h := congrArg norm P.hTD
  rw [norm_mul, P.uT, one_mul] at h
  exact h

theorem D_ne (P : EqPl t p q g B τ X Y T S) (ht0 : t ≠ 0) :
    hessDet (t * p) (1 + t * q) (t * g) X Y ≠ 0 := by
  intro h0
  have h := P.hTD
  rw [h0, mul_zero] at h
  exact ht0 h.symm

theorem isig (P : EqPl t p q g B τ X Y T S) (ht0 : t ≠ 0) : ‖(X * Y - 1) / t‖ ≤ 1 := by
  have h := congrArg norm (P.sig ht0)
  rw [norm_mul, P.uT, one_mul] at h
  rw [h]
  exact P.iS

theorem h3 (P : EqPl t p q g B τ X Y T S) (ht0 : t ≠ 0) : ‖X * Y - 1‖ ≤ ‖t‖ := by
  have hσ : (X * Y - 1) / t * t = X * Y - 1 := div_mul_cancel₀ _ ht0
  have h := Frob24.small_mul (P.isig ht0) (le_refl ‖t‖)
  rw [hσ] at h
  exact h

/-- The scaled point of the place is integral. -/
theorem int_zP (P : EqPl t p q g B τ X Y T S) (ht0 : t ≠ 0) (ht : ‖t‖ ≤ 1) (ip : ‖p‖ ≤ 1)
    (iq : ‖q‖ ≤ 1) (ig : ‖g‖ ≤ 1) (iB : ‖τ * B‖ ≤ 1) (hτ : ‖τ‖ ≤ 1) :
    ∀ k, ‖zP t p q g B τ X Y k‖ ≤ 1 := by
  have hXi : ‖X⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, P.hX, inv_one])
  have iD : ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖ ≤ 1 := by
    rw [P.nD]
    exact ht
  exact ptK_int ip iq ig (P.isig ht0) iD P.hY.le P.hX.le iB hτ hXi

/-- The unit factor `X^{eⱼ} G₀^{j+1} (X − τB)²` is a unit at the scaled point. -/
theorem unit_UF (P : EqPl t p q g B τ X Y T S) (ht0 : t ≠ 0) (j : ℕ) :
    ‖eval (zP t p q g B τ X Y) (UF j)‖ = 1 := by
  have eG : T * ((X * Y - 1) / t * X + p + g * X ^ 2 - 2 * (q * X)) =
      S * X + T * (p - 2 * q * X + g * X ^ 2) := by
    linear_combination X * P.sig ht0
  have hTG : ‖T * ((X * Y - 1) / t * X + p + g * X ^ 2 - 2 * (q * X))‖ = 1 := by
    rw [eG]
    exact Cen22.unit_of_cong P.hX P.hG
  rw [norm_mul, P.uT, one_mul] at hTG
  have e2 : eval (zP t p q g B τ X Y) (UF j) =
      zP t p q g B τ X Y 6 ^ xe j *
          (zP t p q g B τ X Y 3 * zP t p q g B τ X Y 6 + zP t p q g B τ X Y 0 +
            zP t p q g B τ X Y 2 * zP t p q g B τ X Y 6 ^ 2 -
            2 * (zP t p q g B τ X Y 1 * zP t p q g B τ X Y 6)) ^ (j + 1) *
        (zP t p q g B τ X Y 6 - zP t p q g B τ X Y 7) ^ 2 := by
    rw [eval_UF, eval_g0]
  have e : eval (zP t p q g B τ X Y) (UF j) =
      X ^ xe j * ((X * Y - 1) / t * X + p + g * X ^ 2 - 2 * (q * X)) ^ (j + 1) *
        (X - τ * B) ^ 2 := e2
  rw [e]
  exact unit3 P.hX hTG P.hsoft _ _ _

set_option maxHeartbeats 1000000 in
/-- The reduced forms are small at the scaled point of the place. -/
theorem small_Rr (P : EqPl t p q g B τ X Y T S) {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4)
    (ht0 : t ≠ 0) (ht : ‖t‖ ≤ 1) (ip : ‖p‖ ≤ 1) (iq : ‖q‖ ≤ 1) (ig : ‖g‖ ≤ 1)
    (iB : ‖τ * B‖ ≤ 1) (hτ : ‖τ‖ < 1) : ‖eval (zP t p q g B τ X Y) (Rr j)‖ < 1 := by
  obtain ⟨-, -, -, -, -, hdeg⟩ := dd_facts hj
  have hmem : j ∈ [2, 3, 4] := by
    rcases hj with rfl | rfl | rfl <;> simp
  have h0 := P.hR j hmem
  have hs : ∀ k, k ≤ 3 →
      ptK (p * T) (q * T) (g * T) S (hessDet (t * p) (1 + t * q) (t * g) X Y) Y X (τ * B) 0
          X⁻¹ k =
        T * ptK p q g ((X * Y - 1) / t) (hessDet (t * p) (1 + t * q) (t * g) X Y) Y X (τ * B)
          0 X⁻¹ k :=
    ptK_smul (mul_comm p T) (mul_comm q T) (mul_comm g T) (P.sig ht0).symm
  have ho : ∀ k, 3 < k →
      ptK (p * T) (q * T) (g * T) S (hessDet (t * p) (1 + t * q) (t * g) X Y) Y X (τ * B) 0
          X⁻¹ k =
        ptK p q g ((X * Y - 1) / t) (hessDet (t * p) (1 + t * q) (t * g) X Y) Y X (τ * B)
          0 X⁻¹ k := ptK_rest
  have sc := eval_scale hs ho (Rr j) hdeg
  rw [sc, norm_mul, norm_pow, P.uT, one_pow, one_mul] at h0
  have iz := P.int_zP ht0 ht ip iq ig iB hτ.le
  have i0 : ‖(0 : C7)‖ ≤ 1 := by
    rw [norm_zero]
    exact zero_le_one
  have hXi : ‖X⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, P.hX, inv_one])
  have iD : ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖ ≤ 1 := by
    rw [P.nD]
    exact ht
  have iv : ∀ k, ‖ptK p q g ((X * Y - 1) / t) (hessDet (t * p) (1 + t * q) (t * g) X Y) Y X
      (τ * B) 0 X⁻¹ k‖ ≤ 1 :=
    ptK_int ip iq ig (P.isig ht0) iD P.hY.le P.hX.le iB i0 hXi
  have z0 : ∀ x : C7, ‖x - x‖ ≤ ‖τ‖ := fun x => by
    rw [sub_self, norm_zero]
    exact norm_nonneg _
  have d8 : ‖τ - 0‖ ≤ ‖τ‖ := le_of_eq (by rw [sub_zero])
  have hd : ∀ k, ‖zP t p q g B τ X Y k -
      ptK p q g ((X * Y - 1) / t) (hessDet (t * p) (1 + t * q) (t * g) X Y) Y X (τ * B) 0
        X⁻¹ k‖ ≤ ‖τ‖ :=
    ptK_dle (norm_nonneg _) (z0 p) (z0 q) (z0 g) (z0 ((X * Y - 1) / t))
      (z0 (hessDet (t * p) (1 + t * q) (t * g) X Y)) (z0 Y) (z0 X) (z0 (τ * B)) d8 (z0 X⁻¹)
  have h1 := Univ.norm_eval_sub_le iz iv (norm_nonneg τ) hd (Rr j) (intQ_of_intOK (int_Rr hj))
  have e : eval (zP t p q g B τ X Y) (Rr j) =
      eval (ptK p q g ((X * Y - 1) / t) (hessDet (t * p) (1 + t * q) (t * g) X Y) Y X (τ * B)
        0 X⁻¹) (Rr j) +
      (eval (zP t p q g B τ X Y) (Rr j) -
        eval (ptK p q g ((X * Y - 1) / t) (hessDet (t * p) (1 + t * q) (t * g) X Y) Y X
          (τ * B) 0 X⁻¹) (Rr j)) := by ring
  rw [e]
  exact FlatExtra.nlt_add h0 (lt_of_le_of_lt h1 hτ)

end EqPl

/-! ## Two places -/

/-- The differences of `Y`, `XY − 1` and `D` at two places, in terms of those of `X` and
`σ = (XY − 1)/t`. -/
theorem two_bounds {t p q g X Y X' Y' σ σ' : C7} {ρ : ℝ} (ht : ‖t‖ ≤ 1) (ip : ‖p‖ ≤ 1)
    (ig : ‖g‖ ≤ 1) (hX : ‖X‖ = 1) (iY' : ‖Y'‖ ≤ 1) (hσ : σ * t = X * Y - 1)
    (hσ' : σ' * t = X' * Y' - 1) (dX : ‖X - X'‖ ≤ ρ) (dσ : ‖σ - σ'‖ ≤ ρ) :
    ‖Y - Y'‖ ≤ ρ ∧ ‖X * Y - 1 - (X' * Y' - 1)‖ ≤ ‖t‖ * ρ ∧
      ‖hessDet (t * p) (1 + t * q) (t * g) X Y - hessDet (t * p) (1 + t * q) (t * g) X' Y'‖ ≤
        ‖t‖ * ρ := by
  have eY : X * (Y - Y') = (σ - σ') * t - (X - X') * Y' := by
    linear_combination hσ' - hσ
  have dY : ‖Y - Y'‖ ≤ ρ := by
    have h := Frob24.le_sub (Frob24.mul_small dσ ht) (Frob24.mul_small dX iY')
    rw [← eY, norm_mul, hX, one_mul] at h
    exact h
  have e3 : X * Y - 1 - (X' * Y' - 1) = t * (σ - σ') := by
    linear_combination hσ' - hσ
  have e4 : hessDet (t * p) (1 + t * q) (t * g) X Y -
      hessDet (t * p) (1 + t * q) (t * g) X' Y' =
      t * (p * (Y - Y') + g * (X - X') + (σ - σ')) := by
    unfold hessDet
    linear_combination hσ' - hσ
  refine ⟨dY, ?_, ?_⟩
  · rw [e3, norm_mul]
    exact mul_le_mul_of_nonneg_left dσ (norm_nonneg _)
  · rw [e4, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (FlatExtra.nle_add (FlatExtra.nle_add (Frob24.small_mul ip dY) (Frob24.small_mul ig dX))
        dσ) (norm_nonneg _)

set_option maxHeartbeats 1000000 in
/-- **Two places at equal depth: the linear relations.** Let `ρ > 0` bound `‖X − X′‖` and
`‖σ − σ′‖`. Then for `j = 2, 3, 4` the combination `(σ − σ′) Q₃ⱼ + (X − X′) Q₆ⱼ` of the divided
differences of `R′ⱼ`, at the point with both places, is smaller than `ρ`. -/
theorem two_lin {j : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4)
    {t p q g B C τ X Y T S X' Y' T' S' : C7} {ρ : ℝ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1)
    (ip : ‖p‖ ≤ 1) (iq : ‖q‖ ≤ 1) (ig : ‖g‖ ≤ 1) (hC : τ * C = 1) (hτ : ‖τ‖ < 1)
    (iB : ‖τ * B‖ ≤ 1) (P : EqPl t p q g B τ X Y T S) (P' : EqPl t p q g B τ X' Y' T' S')
    (hΨ : Psi (t * p) (1 + t * q) (t * g) B C X Y j = 0)
    (hΨ' : Psi (t * p) (1 + t * q) (t * g) B C X' Y' j = 0) (hρ : 0 < ρ)
    (dX : ‖X - X'‖ ≤ ρ) (dσ : ‖(X * Y - 1) / t - (X' * Y' - 1) / t‖ ≤ ρ) :
    ‖((X * Y - 1) / t - (X' * Y' - 1) / t) *
          eval (ptK p q g ((X * Y - 1) / t) ((X' * Y' - 1) / t) X' X (τ * B) τ X⁻¹) (Q3 j) +
        (X - X') *
          eval (ptK p q g ((X * Y - 1) / t) ((X' * Y' - 1) / t) X' X (τ * B) τ X⁻¹) (Q6 j)‖ <
      ρ := by
  have hσ : (X * Y - 1) / t * t = X * Y - 1 := div_mul_cancel₀ _ ht0
  have hσ' : (X' * Y' - 1) / t * t = X' * Y' - 1 := div_mul_cancel₀ _ ht0
  obtain ⟨dY, d3, d4⟩ := two_bounds (q := q) ht.le ip ig P.hX P'.hY.le hσ hσ' dX dσ
  -- the form `KA j`
  have hK := ka_two hj ht0 ht.le hρ.le ip iq ig hC hτ.le iB P.hX P'.hX P.hY.le P'.hY.le
    (P.h3 ht0) (P'.h3 ht0) (le_of_eq P.nD) (le_of_eq P'.nD) (P.D_ne ht0) (P'.D_ne ht0) d3 d4 dY
    dX hΨ hΨ'
  have hlt : ‖t‖ * ρ < ρ := by
    have h := mul_lt_mul_of_pos_right ht hρ
    rw [one_mul] at h
    exact h
  have hK' : ‖eval (zP t p q g B τ X Y) (KA j).1 - eval (zP t p q g B τ X' Y') (KA j).1‖ < ρ :=
    lt_of_le_of_lt hK hlt
  -- the coordinates of the two scaled points
  have z0 : ∀ x : C7, ‖x - x‖ ≤ ρ := fun x => by
    rw [sub_self, norm_zero]
    exact hρ.le
  have d4' : ‖hessDet (t * p) (1 + t * q) (t * g) X Y -
      hessDet (t * p) (1 + t * q) (t * g) X' Y'‖ ≤ ρ := d4.trans hlt.le
  have d9 : ‖X⁻¹ - X'⁻¹‖ ≤ ρ := by
    rw [BP.norm_inv_sub P.hX P'.hX]
    exact dX
  have hd : ∀ k, ‖zP t p q g B τ X Y k - zP t p q g B τ X' Y' k‖ ≤ ρ :=
    ptK_dle hρ.le (z0 p) (z0 q) (z0 g) dσ d4' dY dX (z0 (τ * B)) (z0 τ) d9
  have h8 : zP t p q g B τ X' Y' 8 = zP t p q g B τ X Y 8 := rfl
  have hτ8 : ‖zP t p q g B τ X Y 8‖ < 1 := hτ
  -- the reduced form
  have hR : ‖eval (zP t p q g B τ X Y) (Rr j) - eval (zP t p q g B τ X' Y') (Rr j)‖ < ρ :=
    red_two hj hρ (P.int_zP ht0 ht.le ip iq ig iB hτ.le) (P'.int_zP ht0 ht.le ip iq ig iB hτ.le)
      hd h8 hτ8 hK' (P.unit_UF ht0 j) (P'.small_Rr hj ht0 ht.le ip iq ig iB hτ)
  have e : eval (zP t p q g B τ X Y) (Rr j) - eval (zP t p q g B τ X' Y') (Rr j) =
      ((X * Y - 1) / t - (X' * Y' - 1) / t) *
          eval (ptK p q g ((X * Y - 1) / t) ((X' * Y' - 1) / t) X' X (τ * B) τ X⁻¹) (Q3 j) +
        (X - X') *
          eval (ptK p q g ((X * Y - 1) / t) ((X' * Y' - 1) / t) X' X (τ * B) τ X⁻¹) (Q6 j) :=
    dd_eval hj p q g ((X * Y - 1) / t) ((X' * Y' - 1) / t) X X' (τ * B) τ
      (hessDet (t * p) (1 + t * q) (t * g) X Y) Y X⁻¹
      (hessDet (t * p) (1 + t * q) (t * g) X' Y') Y' X'⁻¹ X⁻¹
  rw [e] at hR
  exact hR

end NahmDR.Ent24
