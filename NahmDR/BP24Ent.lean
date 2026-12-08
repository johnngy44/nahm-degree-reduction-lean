import NahmDR.BP24Fld
import NahmDR.BP24EntData
import NahmDR.BP24Deep

/-!
# The boundary pairs: the entry table at a place

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.16:
"Every place enters the controlled chart". The matrix is `a = tp`, `b = 1 + tq`, `d = t` with
`‖t‖ < 1`, the shifts have a pole (`τ = 1/C` small), and the boundary pair `z = 0` (resp.
`z = −1`, written `z = 1`) means `p ≡ z`, `q ≡ −z`, `τB ≡ −z` modulo the open unit disc. `X`,
`1 + X`, `Y` (and `1 + Y`) are units, `D = (a + X)(d + Y) − b²`, and `Ψ₂ = Ψ₃ = 0`.

* `ent_unit` (row `v(D) = 0`): `‖D‖ < 1`. Otherwise the leading forms of Section 22.4 are
  small at `(X, Y)` (`Cen22.chart_small`), and the fibre of the central matrix `A₀` in the
  direction `(0 : 1)`, resp. `(1 : −1)`, has no determinant-unit point (`a0Chk_ok`).
* `ent_mid` (rows `0 < v(D) < k` and `v(D) = k`): if `‖t‖ ≤ ‖D‖ < 1`, then `‖D‖ = ‖t‖` and
  `‖XY − 1‖ < ‖t‖`. The weight-`2j` forms `KA j` (`j = 2, 3`) at the point with the small
  variables divided by `D` are at most `‖D‖` (`ka_scaled`; the remainder of `val_KA` has
  weight `≥ 2j + 1`), and they are congruent to their values at the model point
  `(z T, −z T, T, S)`, `T = t/D`, `S = (XY − 1)/D` (`model_at`). By `entChk_ok` these are
  `u₂ · Sℓ · G³` and `u₃ · S(3G + ℓe) · G⁴` modulo `7`, with `u₂, u₃, G` units, so `S` is small
  (`s_small`). Then `D − (XY − 1) = tL₀ + t²(p − q²)` with `L₀` a unit gives `‖D‖ = ‖t‖`.
* `ent_R` (the first equation on `G₁`): if moreover `λ₁ = r`, then `‖tτ²r − 1/2‖ < 1`. Here
  `KA 1 ≡ 4 u₁ G²` at the model point `(z, −z, 1, 0)`, and `u₁ G² ≡ X³ (D/t)³`.

The deep row `v(D) > k` is `BP24Deep.lean`. Only `Ψ₂`, `Ψ₃` and `λ₁` are used.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.Lemma223

namespace NahmDR.BP

/-! ## The row `v(D) = 0` -/

/-- **No determinant-unit place at the central matrix** in the two boundary directions. -/
theorem a0_empty {a b d B C X Y θ r : C7} {β : ℝ} {u0 v0 r0 : ℕ}
    (huv : (u0 = 0 ∧ v0 = 1) ∨ (u0 = 1 ∧ v0 = 6)) (hr0 : r0 < 7)
    (ha : ‖a‖ < 1) (hb : ‖b - 1‖ < 1) (hd : ‖d‖ < 1)
    (hu : ‖θ * B - (u0 : C7)‖ < 1) (hv : ‖θ * C - (v0 : C7)‖ < 1)
    (hρ : ‖θ ^ 2 * r - (r0 : C7)‖ < 1)
    (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1) (hY1 : ‖1 + Y‖ = 1)
    (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β)
    (hC : ‖C‖ ≤ β) (h1 : lam a b d B C X Y 1 = r) (h2 : lam a b d B C X Y 2 = 0)
    (h3 : lam a b d B C X Y 3 = 0) : False := by
  have h0 : a0Chk = true := a0Chk_ok
  unfold a0Chk at h0
  have hc0 : (a0One 0 1 r0 && a0One 1 6 r0) = true :=
    List.all_eq_true.mp h0 r0 (List.mem_range.mpr hr0)
  rw [Bool.and_eq_true] at hc0
  have hone : a0One u0 v0 r0 = true := by
    rcases huv with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
      exact hc0.1
    · rw [e1, e2]
      exact hc0.2
  unfold a0One at hone
  rw [Bool.and_eq_true] at hone
  obtain ⟨hchk, hnone⟩ := hone
  have ha' : ‖a - ((0 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_zero, sub_zero]
    exact ha
  have hb' : ‖b - ((1 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_one]
    exact hb
  have hd' : ‖d - ((0 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_zero, sub_zero]
    exact hd
  obtain ⟨-, -, -, hiE, hi2, hi3, hiD, -⟩ := Cen22.chart_facts
  have ia := Cen22.int_of_cong ha'
  have ib := Cen22.int_of_cong hb'
  have idd := Cen22.int_of_cong hd'
  have iu := Cen22.int_of_cong hu
  have iv := Cen22.int_of_cong hv
  have iρ := Cen22.int_of_cong hρ
  obtain ⟨sE, sF2, sF3⟩ := Cen22.chart_small ia ib idd hX hY hD hβ hθ hB hC h1 h2 h3
  obtain ⟨W, hW⟩ : ∃ W : ℕ → C7, W = Cen22.wC a b d (θ * B) (θ * C) (θ ^ 2 * r) X Y :=
    ⟨_, rfl⟩
  obtain ⟨W0, hW0⟩ : ∃ W0 : ℕ → C7, W0 = Cen22.wC ((0 : ℕ) : C7) ((1 : ℕ) : C7)
      ((0 : ℕ) : C7) (u0 : C7) (v0 : C7) (r0 : C7) X Y := ⟨_, rfl⟩
  have uD : ‖eval W Cen22.Dch‖ = 1 := by rw [hW, Cen22.eval_Dch, hD]
  rw [← hW] at sE sF2 sF3
  have hWi : ∀ i, ‖W i‖ ≤ 1 := by
    rw [hW]
    exact Cen22.wC_le ia ib idd iu iv iρ hX.le hY.le
  have hW0i : ∀ i, ‖W0 i‖ ≤ 1 := by
    rw [hW0]
    exact Cen22.wC_le (TPoint.norm_nat_le_one 0) (TPoint.norm_nat_le_one 1)
      (TPoint.norm_nat_le_one 0) (TPoint.norm_nat_le_one u0) (TPoint.norm_nat_le_one v0)
      (TPoint.norm_nat_le_one r0) hX.le hY.le
  have hWd : ∀ i, ‖W i - W0 i‖ < 1 := by
    rw [hW0, hW]
    exact Cen22.wC_sub_lt ha' hb' hd' hu hv hρ
  have cong : ∀ p : QPoly, intOK p = true → ‖eval W p - eval W0 p‖ < 1 :=
    fun p hp => UCensus.norm_eval_sub_lt hWi hW0i hWd p hp
  have tE : ‖eval W0 Cen22.cE0‖ < 1 := small_of_sub sE (cong Cen22.cE0 hiE)
  have t2 : ‖eval W0 Cen22.cF2‖ < 1 := small_of_sub sF2 (cong Cen22.cF2 hi2)
  have t3 : ‖eval W0 Cen22.cF3‖ < 1 := small_of_sub sF3 (cong Cen22.cF3 hi3)
  have tD : ‖eval W0 Cen22.Dch‖ = 1 := by
    have h := cong Cen22.Dch hiD
    rw [norm_sub_rev] at h
    exact Cen22.unit_of_cong uD h
  rw [hW0] at tE t2 t3 tD
  obtain ⟨xy, hpt, -, -⟩ := Cen22.fibre_point (f := ⟨0, 1, 0, u0, v0, r0⟩) hchk hX hX1 hY hY1
    tE t2 t3 tD
  rw [hpt] at hnone
  simp at hnone

/-- **The row `v(D) = 0` of the entry table**: the determinant is not a unit. -/
theorem ent_unit {z : ℕ} (hz : z = 0 ∨ z = 1) {a b d B C X Y τ r : C7} (ha : ‖a‖ < 1)
    (hb : ‖b - 1‖ < 1) (hd : ‖d‖ < 1) (hC : τ * C = 1) (hβ : 7 ≤ ‖C‖)
    (hB : ‖τ * B + (z : C7)‖ < 1) (qρ : IsRat (τ ^ 2 * r)) (hX : ‖X‖ = 1)
    (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1) (hY1 : ‖1 + Y‖ = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0) :
    ‖hessDet a b d X Y‖ < 1 := by
  have ia : ‖a‖ ≤ 1 := ha.le
  have ib : ‖b‖ ≤ 1 := by
    have e : b = (b - 1) + 1 := by ring
    rw [e]
    exact FlatExtra.nle_add hb.le (le_of_eq norm_one)
  have idd : ‖d‖ ≤ 1 := hd.le
  have iD : ‖hessDet a b d X Y‖ ≤ 1 := by
    unfold hessDet
    exact Frob24.le_sub (Cubic22.i_mul (Cubic22.i_add ia hX.le) (Cubic22.i_add idd hY.le))
      (Cubic22.i_pow ib 2)
  by_contra hcon
  have hD : ‖hessDet a b d X Y‖ = 1 := le_antisymm iD (not_lt.mp hcon)
  have hθ : ‖τ‖ * ‖C‖ = 1 := by rw [← norm_mul, hC, norm_one]
  have iz : ‖(z : C7)‖ ≤ 1 := TPoint.norm_nat_le_one z
  have iB : ‖τ * B‖ ≤ 1 := by
    have e : τ * B = (τ * B + (z : C7)) - (z : C7) := by ring
    rw [e]
    exact Frob24.le_sub hB.le iz
  have hBβ : ‖B‖ ≤ ‖C‖ := by
    have e : B = τ * B * C := by linear_combination (-B) * hC
    rw [e, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) iB
  have iv : ‖τ * C‖ ≤ 1 := by
    rw [hC]
    exact le_of_eq norm_one
  have iρ : ‖τ ^ 2 * r‖ ≤ 1 := rho_int ia ib idd hX hY hD hβ hθ hBβ le_rfl iB iv h1
  obtain ⟨r0, hr0, cr⟩ := res_rat qρ iρ
  rcases hz with rfl | rfl
  · -- the direction `(0 : 1)`, `θ = τ`
    have hu : ‖τ * B - ((0 : ℕ) : C7)‖ < 1 := by
      rw [Nat.cast_zero, add_zero] at hB
      rw [Nat.cast_zero, sub_zero]
      exact hB
    have hv : ‖τ * C - ((1 : ℕ) : C7)‖ < 1 := by
      rw [hC, Nat.cast_one, sub_self, norm_zero]
      exact zero_lt_one
    exact a0_empty (Or.inl ⟨rfl, rfl⟩) hr0 ha hb hd hu hv cr hX hX1 hY hY1 hD hβ hθ hBβ le_rfl
      h1 h2 h3
  · -- the direction `(1 : −1)`, `θ = −τ`
    have hθ' : ‖-τ‖ * ‖C‖ = 1 := by
      rw [norm_neg]
      exact hθ
    have hu : ‖-τ * B - ((1 : ℕ) : C7)‖ < 1 := by
      have e : -τ * B - ((1 : ℕ) : C7) = -(τ * B + ((1 : ℕ) : C7)) := by ring
      rw [e, norm_neg]
      exact hB
    have hv : ‖-τ * C - ((6 : ℕ) : C7)‖ < 1 := by
      have e : -τ * C - ((6 : ℕ) : C7) = -(7 : C7) := by
        push_cast
        linear_combination (-1 : C7) * hC
      rw [e, norm_neg, Frob24.norm_seven]
      norm_num
    have cr' : ‖(-τ) ^ 2 * r - (r0 : C7)‖ < 1 := by
      have e : (-τ) ^ 2 * r = τ ^ 2 * r := by ring
      rw [e]
      exact cr
    exact a0_empty (Or.inr ⟨rfl, rfl⟩) hr0 ha hb hd hu hv cr' hX hX1 hY hY1 hD hβ hθ' hBβ
      le_rfl h1 h2 h3

/-! ## Points of the computation `KA` -/

/-- A point of the computation `KA`: ten entries, then `1`. -/
def ptK (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : C7) : ℕ → C7 :=
  fun k => [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9].getD k 1

section Pts

variable {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : C7}

theorem ptK_big {k : ℕ} (hk : 10 ≤ k) : ptK x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 k = 1 :=
  List.getD_eq_default _ _ (by simpa using hk)

/-- The sizes of a point whose first five entries are at most `c`. -/
theorem ptK_sig {c : ℝ} (h0 : ‖x0‖ ≤ c) (h1 : ‖x1‖ ≤ c) (h2 : ‖x2‖ ≤ c) (h3 : ‖x3‖ ≤ c)
    (h4 : ‖x4‖ ≤ c) (h5 : ‖x5‖ ≤ 1) (h6 : ‖x6‖ ≤ 1) (h7 : ‖x7‖ ≤ 1) (h8 : ‖x8‖ ≤ 1)
    (h9 : ‖x9‖ ≤ 1) : ∀ k, ‖ptK x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 k‖ ≤ sigA c k := by
  intro k
  by_cases hk : k < 10
  · interval_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
  · rw [ptK_big (by omega)]
    unfold sigA
    rw [if_neg (by omega), norm_one]

theorem ptK_int (h0 : ‖x0‖ ≤ 1) (h1 : ‖x1‖ ≤ 1) (h2 : ‖x2‖ ≤ 1) (h3 : ‖x3‖ ≤ 1)
    (h4 : ‖x4‖ ≤ 1) (h5 : ‖x5‖ ≤ 1) (h6 : ‖x6‖ ≤ 1) (h7 : ‖x7‖ ≤ 1) (h8 : ‖x8‖ ≤ 1)
    (h9 : ‖x9‖ ≤ 1) : ∀ k, ‖ptK x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 k‖ ≤ 1 := by
  intro k
  by_cases hk : k < 10
  · interval_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
  · rw [ptK_big (by omega), norm_one]

theorem ptK_cong (c0 : ‖x0 - y0‖ < 1) (c1 : ‖x1 - y1‖ < 1) (c2 : ‖x2 - y2‖ < 1)
    (c3 : ‖x3 - y3‖ < 1) (c4 : ‖x4 - y4‖ < 1) (c5 : ‖x5 - y5‖ < 1) (c6 : ‖x6 - y6‖ < 1)
    (c7 : ‖x7 - y7‖ < 1) (c8 : ‖x8 - y8‖ < 1) (c9 : ‖x9 - y9‖ < 1) :
    ∀ k, ‖ptK x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 k - ptK y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 k‖ < 1 := by
  intro k
  by_cases hk : k < 10
  · interval_cases k
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · exact c9
  · rw [ptK_big (by omega), ptK_big (by omega), sub_self, norm_zero]
    exact zero_lt_one

theorem ptK_scale {sc : C7} (hsc : sc ≠ 0) :
    ∀ k, k ≤ 3 → ptK x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 k =
      sc * ptK (x0 / sc) (x1 / sc) (x2 / sc) (x3 / sc) x4 x5 x6 x7 x8 x9 k := by
  intro k hk
  have e : ∀ x : C7, x = sc * (x / sc) := fun x => by
    rw [mul_comm, div_mul_cancel₀ x hsc]
  interval_cases k
  · exact e x0
  · exact e x1
  · exact e x2
  · exact e x3

theorem ptK_tail {sc : C7} : ∀ k, 3 < k → ptK x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 k =
    ptK (x0 / sc) (x1 / sc) (x2 / sc) (x3 / sc) x4 x5 x6 x7 x8 x9 k := by
  intro k hk
  by_cases hk2 : k < 10
  · interval_cases k <;> rfl
  · rw [ptK_big (by omega), ptK_big (by omega)]

end Pts

/-- The chart of `BP24Val.lean` at a point. -/
theorem chartK {a b d B C X Y τ : C7} (hX0 : X ≠ 0) (hC : τ * C = 1) :
    ChartA (ptK a (b - 1) d (X * Y - 1) (hessDet a b d X Y) Y X (τ * B) τ X⁻¹) a b d B C X Y
      τ where
  h0 := rfl
  h1 := rfl
  h2 := rfl
  h3 := rfl
  h4 := rfl
  h5 := rfl
  h6 := rfl
  h7 := rfl
  h8 := rfl
  h9 := mul_inv_cancel₀ hX0
  hC := hC

/-! ## The forms `KA j` at a point -/

/-- The facts from the compiled checks, for `j = 1, 2, 3`. -/
theorem ka_facts {j : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3) :
    (KA j).2 = true ∧ (∀ m ∈ (KA j).1, wdegA m.1 = 2 * j ∧ m.1.getD 4 0 = 0) ∧
      intOK (KA j).1 = true ∧
      smallOK (normalize (sub (specM 0 (KA j).1) (litM 0 j))) = true ∧
      smallOK (normalize (sub (specM 1 (KA j).1) (litM 1 j))) = true := by
  have hd : (KA j).2 = true ∧ ordOK j (KA j).1 = true := by
    rcases hj with rfl | rfl | rfl
    · obtain ⟨a1, a2, -⟩ := data_of (z := 0) (i := 0) (by norm_num) (Or.inl rfl)
      exact ⟨a1, a2⟩
    · obtain ⟨a1, a2, -⟩ := data_of (z := 0) (i := 1) (by norm_num) (Or.inl rfl)
      exact ⟨a1, a2⟩
    · obtain ⟨a1, a2, -⟩ := data_of (z := 0) (i := 2) (by norm_num) (Or.inl rfl)
      exact ⟨a1, a2⟩
  have hord : ∀ m ∈ (KA j).1, wdegA m.1 = 2 * j ∧ m.1.getD 4 0 = 0 := by
    intro m hm
    have h := List.all_eq_true.mp hd.2 m hm
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2⟩
  have hmem : j ∈ [1, 2, 3] := by
    rcases hj with rfl | rfl | rfl <;> simp
  have h0 : entChk = true := entChk_ok
  unfold entChk at h0
  have he : entOne j = true := List.all_eq_true.mp h0 j hmem
  simp only [entOne, Bool.and_eq_true] at he
  exact ⟨hd.1, hord, he.1.1, he.1.2, he.2⟩

/-- **The form `KA j` at a point whose small variables are at most `c`**: it is
`τ^{j+1} X^{3j} Ψⱼ` up to `c^{2j+1}`. -/
theorem ka_le {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) (hflag : (KA j).2 = true)
    {a b d B C X Y τ : C7} {v : ℕ → C7} (H : ChartA v a b d B C X Y τ)
    (hD0 : hessDet a b d X Y ≠ 0) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hv : ∀ k, ‖v k‖ ≤ sigA c k) :
    ‖τ ^ (j + 1) * X ^ (3 * j) * Psi a b d B C X Y j - eval v (KA j).1‖ ≤ c ^ (2 * j + 1) := by
  obtain ⟨Rm, hR, hx⟩ := val_KA hj (fun _ : Unit => v) (fun _ => a) (fun _ => b) (fun _ => d)
    (fun _ => B) (fun _ => C) (fun _ => X) (fun _ => Y) (fun _ => τ) (fun _ => H)
    (fun _ => hD0) hflag
  have h : τ ^ (j + 1) * X ^ (3 * j) * Psi a b d B C X Y j =
      eval v (KA j).1 + eval v Rm := hx ()
  have e : τ ^ (j + 1) * X ^ (3 * j) * Psi a b d B C X Y j - eval v (KA j).1 = eval v Rm := by
    linear_combination h
  rw [e]
  refine norm_eval_le (pow_nonneg hc0 _) Rm fun t ht => ?_
  obtain ⟨hDr, hI⟩ := hR t ht
  have hw1 : 2 * j + 1 ≤ wdegA t.1 := by simpa [dropA] using hDr
  have hm : ‖evalMon v t.1‖ ≤ sizeMon (sigA c) t.1 := norm_evalMonAux_le_size hv 0 t.1
  exact ⟨hI, hm.trans ((size_sigA hc0 hc1 t.1).trans (pow_le_pow_of_le_one hc0 hc1 hw1))⟩

/-- **The form `KA j` at the point with the small variables divided by `sc`.** If
`τ^{j+1} X^{3j} Ψⱼ = sc^{2j} x` and the small variables are at most `‖sc‖`, then `x` is the value
of `KA j` at the scaled point, up to `‖sc‖`. -/
theorem ka_scaled {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) (hflag : (KA j).2 = true)
    (hord : ∀ m ∈ (KA j).1, wdegA m.1 = 2 * j ∧ m.1.getD 4 0 = 0)
    {a b d B C X Y τ sc x : C7} (hX : ‖X‖ = 1) (hC : τ * C = 1)
    (hD0 : hessDet a b d X Y ≠ 0) (hsc0 : sc ≠ 0) (hsc1 : ‖sc‖ ≤ 1) (h0 : ‖a‖ ≤ ‖sc‖)
    (h1 : ‖b - 1‖ ≤ ‖sc‖) (h2 : ‖d‖ ≤ ‖sc‖) (h3 : ‖X * Y - 1‖ ≤ ‖sc‖)
    (h4 : ‖hessDet a b d X Y‖ ≤ ‖sc‖) (h5 : ‖Y‖ ≤ 1) (h7 : ‖τ * B‖ ≤ 1) (h8 : ‖τ‖ ≤ 1)
    (hx : τ ^ (j + 1) * X ^ (3 * j) * Psi a b d B C X Y j = sc ^ (2 * j) * x) :
    ‖x - eval (ptK (a / sc) ((b - 1) / sc) (d / sc) ((X * Y - 1) / sc) (hessDet a b d X Y) Y X
      (τ * B) τ X⁻¹) (KA j).1‖ ≤ ‖sc‖ := by
  have hX0 : X ≠ 0 := Val7.ne_zero_of_unit hX
  have hXi : ‖X⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, hX, inv_one])
  have kl := ka_le hj hflag (chartK (a := a) (b := b) (d := d) (B := B) (Y := Y) hX0 hC) hD0
    (norm_nonneg sc) hsc1 (ptK_sig h0 h1 h2 h3 h4 h5 hX.le h7 h8 hXi)
  have es : eval (ptK a (b - 1) d (X * Y - 1) (hessDet a b d X Y) Y X (τ * B) τ X⁻¹) (KA j).1 =
      sc ^ (2 * j) * eval (ptK (a / sc) ((b - 1) / sc) (d / sc) ((X * Y - 1) / sc)
        (hessDet a b d X Y) Y X (τ * B) τ X⁻¹) (KA j).1 :=
    eval_scale (ptK_scale hsc0) ptK_tail (KA j).1 hord
  rw [hx, es, ← mul_sub, norm_mul, norm_pow, pow_succ] at kl
  exact le_of_mul_le_mul_left kl (pow_pos (norm_pos_iff.mpr hsc0) _)

/-! ## The model point -/

theorem eval_substVar_self {v : ℕ → C7} {i : ℕ} {s : QPoly} (h : eval v s = v i) (p : QPoly) :
    eval v (substVar i s p) = eval v p := by
  rw [eval_substVar, h, Function.update_eq_self]

theorem eval_specM0 {w : ℕ → C7} (h0 : w 0 = 0) (h1 : w 1 = 0) (h7 : w 7 = 0) (h8 : w 8 = 0)
    (p : QPoly) : eval w (specM 0 p) = eval w p := by
  have en : eval w ([] : QPoly) = 0 := rfl
  unfold specM
  rw [if_pos rfl, eval_substVar_self (v := w) (i := 0) (en.trans h0.symm),
    eval_substVar_self (v := w) (i := 1) (en.trans h1.symm),
    eval_substVar_self (v := w) (i := 7) (en.trans h7.symm),
    eval_substVar_self (v := w) (i := 8) (en.trans h8.symm)]

theorem eval_specM1 {w : ℕ → C7} (h0 : w 0 = w 2) (h1 : w 1 = -w 2) (h7 : w 7 = -1)
    (h8 : w 8 = 0) (p : QPoly) : eval w (specM 1 p) = eval w p := by
  have en : eval w ([] : QPoly) = 0 := rfl
  have e0 : eval w (xA 2) = w 0 := by rw [eval_xA, h0]
  have e1 : eval w (neg (xA 2)) = w 1 := by rw [eval_neg, eval_xA, h1]
  have e7 : eval w (cA (-1)) = w 7 := by rw [eval_cA, map_neg, map_one, h7]
  unfold specM
  rw [if_neg (by omega), eval_substVar_self (v := w) (i := 0) e0,
    eval_substVar_self (v := w) (i := 1) e1, eval_substVar_self (v := w) (i := 7) e7,
    eval_substVar_self (v := w) (i := 8) (en.trans h8.symm)]

/-- Congruent integral points, and a specialization that is a literal modulo `7`. -/
theorem model_core {p q L : QPoly} (hp : intOK p = true)
    (hsm : smallOK (normalize (sub q L)) = true) {v w : ℕ → C7} (hv : ∀ k, ‖v k‖ ≤ 1)
    (hw : ∀ k, ‖w k‖ ≤ 1) (hd : ∀ k, ‖v k - w k‖ < 1) (hspec : eval w q = eval w p) :
    ‖eval v p - eval w L‖ < 1 := by
  have a1 : ‖eval v p - eval w p‖ < 1 := UCensus.norm_eval_sub_lt hv hw hd p hp
  have a2 : ‖eval w (normalize (sub q L))‖ < 1 := Deriv7.norm_eval_small hw _ hsm
  rw [eval_normalize, eval_sub, hspec] at a2
  have e : eval v p - eval w L = (eval v p - eval w p) + (eval w p - eval w L) := by ring
  rw [e]
  exact FlatExtra.nlt_add a1 a2

/-- **The form `KA j` at a point of a boundary pair** is congruent to the literal at the model
point. -/
theorem model_at {z : ℕ} (hz : z = 0 ∨ z = 1) {j : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3)
    {p q T S D Y X b7 τ : C7} (ip : ‖p‖ ≤ 1) (iq : ‖q‖ ≤ 1) (iT : ‖T‖ ≤ 1) (iS : ‖S‖ ≤ 1)
    (iD : ‖D‖ ≤ 1) (iY : ‖Y‖ ≤ 1) (hX : ‖X‖ = 1) (i7 : ‖b7‖ ≤ 1)
    (hp : ‖p - (z : C7)‖ < 1) (hq : ‖q + (z : C7)‖ < 1) (hB : ‖b7 + (z : C7)‖ < 1)
    (hτ : ‖τ‖ < 1) :
    ‖eval (ptK (p * T) (q * T) T S D Y X b7 τ X⁻¹) (KA j).1 -
      eval (ptK ((z : C7) * T) (-((z : C7) * T)) T S D Y X (-(z : C7)) 0 X⁻¹)
        (litM z j)‖ < 1 := by
  obtain ⟨-, -, hint, hs0, hs1⟩ := ka_facts hj
  have iz : ‖(z : C7)‖ ≤ 1 := TPoint.norm_nat_le_one z
  have hXi : ‖X⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, hX, inv_one])
  have z1 : ∀ x : C7, ‖x - x‖ < 1 := fun x => by
    rw [sub_self, norm_zero]
    exact zero_lt_one
  have i0 : ‖(0 : C7)‖ ≤ 1 := by
    rw [norm_zero]
    exact zero_le_one
  have hv := ptK_int (Cubic22.i_mul ip iT) (Cubic22.i_mul iq iT) iT iS iD iY hX.le i7 hτ.le hXi
  have hw := ptK_int (Cubic22.i_mul iz iT) (Cubic22.i_neg (Cubic22.i_mul iz iT)) iT iS iD iY
    hX.le (Cubic22.i_neg iz) i0 hXi
  have c0 : ‖p * T - (z : C7) * T‖ < 1 := by
    have e : p * T - (z : C7) * T = (p - (z : C7)) * T := by ring
    rw [e]
    exact lt_of_le_of_lt (Frob24.mul_small le_rfl iT) hp
  have c1 : ‖q * T - -((z : C7) * T)‖ < 1 := by
    have e : q * T - -((z : C7) * T) = (q + (z : C7)) * T := by ring
    rw [e]
    exact lt_of_le_of_lt (Frob24.mul_small le_rfl iT) hq
  have c7 : ‖b7 - -(z : C7)‖ < 1 := by
    have e : b7 - -(z : C7) = b7 + (z : C7) := by ring
    rw [e]
    exact hB
  have c8 : ‖τ - 0‖ < 1 := by
    rw [sub_zero]
    exact hτ
  have hd := ptK_cong c0 c1 (z1 T) (z1 S) (z1 D) (z1 Y) (z1 X) c7 c8 (z1 X⁻¹)
  rcases hz with rfl | rfl
  · refine model_core hint hs0 hv hw hd (eval_specM0 ?_ ?_ ?_ rfl _)
    · show ((0 : ℕ) : C7) * T = 0
      rw [Nat.cast_zero, zero_mul]
    · show -(((0 : ℕ) : C7) * T) = 0
      rw [Nat.cast_zero, zero_mul, neg_zero]
    · show -((0 : ℕ) : C7) = 0
      rw [Nat.cast_zero, neg_zero]
  · refine model_core hint hs1 hv hw hd (eval_specM1 ?_ ?_ ?_ rfl _)
    · show ((1 : ℕ) : C7) * T = T
      rw [Nat.cast_one, one_mul]
    · show -(((1 : ℕ) : C7) * T) = -T
      rw [Nat.cast_one, one_mul]
    · show -((1 : ℕ) : C7) = -1
      rw [Nat.cast_one]

/-! ## The literals at a point -/

theorem eval_litM1 (z : ℕ) (w : ℕ → C7) :
    eval w (litM z 1) = 4 * (eval w (uM z 1) * eval w (gM z) ^ 2) := by
  unfold litM
  rw [if_pos rfl, eval_mul, eval_cA, map_ofNat, eval_mul, eval_pow]

theorem eval_litM2 (z : ℕ) (w : ℕ → C7) :
    eval w (litM z 2) = eval w (uM z 2) * (w 3 * eval w (lM z)) * eval w (gM z) ^ 3 := by
  unfold litM
  rw [if_neg (by omega), if_pos rfl, eval_mul, eval_mul, eval_mul, eval_xA, eval_pow]

theorem eval_litM3 (z : ℕ) (w : ℕ → C7) :
    eval w (litM z 3) = eval w (uM z 3) *
      (w 3 * (3 * eval w (gM z) + eval w (lM z) * eval w (eM z))) * eval w (gM z) ^ 4 := by
  unfold litM
  rw [if_neg (by omega), if_neg (by omega), eval_mul, eval_mul, eval_mul, eval_add,
    eval_mul, eval_mul, eval_xA, eval_cA, map_ofNat, eval_pow]

theorem eval_gM0 (w : ℕ → C7) : eval w (gM 0) = w 3 + w 6 * w 2 := by
  unfold gM
  rw [if_pos rfl, eval_add, eval_mul, eval_xA, eval_xA, eval_xA]

theorem eval_gM1 (w : ℕ → C7) : eval w (gM 1) = w 3 * w 6 + w 2 * (w 6 + 1) ^ 2 := by
  unfold gM
  rw [if_neg (by omega), eval_add, eval_mul, eval_mul, eval_pow, eval_add, eval_xA, eval_xA,
    eval_xA, eval_cA, map_one]

theorem eval_uM0 (w : ℕ → C7) (j : ℕ) : eval w (uM 0 j) = w 6 ^ (3 * j + 1) := by
  unfold uM
  rw [if_pos rfl, eval_pow, eval_xA]

theorem eval_uM11 (w : ℕ → C7) : eval w (uM 1 1) = (w 6 + 1) ^ 2 := by
  unfold uM
  rw [if_neg (by omega), if_pos rfl, eval_pow, eval_add, eval_xA, eval_cA, map_one]

/-- The prefactors `uⱼ` are units. -/
theorem unit_uM {z : ℕ} (hz : z = 0 ∨ z = 1) (j : ℕ) {w : ℕ → C7} (h6 : ‖w 6‖ = 1)
    (h61 : ‖w 6 + 1‖ = 1) : ‖eval w (uM z j)‖ = 1 := by
  rcases hz with rfl | rfl
  · rw [eval_uM0, norm_pow, h6, one_pow]
  · have e1 : eval w (add (xA 6) (cA 1)) = w 6 + 1 := by
      rw [eval_add, eval_xA, eval_cA, map_one]
    unfold uM
    rw [if_neg (by omega)]
    split_ifs with hj
    · rw [eval_pow, e1, norm_pow, h61, one_pow]
    · rw [eval_mul, eval_pow, e1, eval_xA, norm_mul, norm_pow, h6, h61, one_pow, one_mul]

theorem lit_int : (intOK (lM 0) && intOK (eM 0) && intOK (lM 1) && intOK (eM 1)) = true := by
  native_decide

theorem eM_int {z : ℕ} (hz : z = 0 ∨ z = 1) : intOK (eM z) = true := by
  have h := lit_int
  simp only [Bool.and_eq_true] at h
  rcases hz with rfl | rfl
  · exact h.1.1.2
  · exact h.2

/-! ## Norms -/

theorem lt_one_of_mul {g D : C7} (hD : 0 < ‖D‖) (h : ‖g * D‖ < ‖D‖) : ‖g‖ < 1 := by
  rw [norm_mul] at h
  by_contra hcon
  have h1 : (1 : ℝ) * ‖D‖ ≤ ‖g‖ * ‖D‖ := mul_le_mul_of_nonneg_right (not_lt.mp hcon) hD.le
  rw [one_mul] at h1
  exact absurd h (not_lt.mpr h1)

theorem t_small {t c : C7} (ht : t ≠ 0) (hc : ‖c‖ < 1) : ‖t * c‖ < ‖t‖ := by
  rw [norm_mul]
  calc ‖t‖ * ‖c‖ < ‖t‖ * 1 := mul_lt_mul_of_pos_left hc (norm_pos_iff.mpr ht)
    _ = ‖t‖ := mul_one _

theorem norm_three : ‖(3 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 3) (by decide)

theorem norm_four : ‖(4 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 4) (by decide)

/-- `S ℓ ≡ 0` and `S(3G + ℓe) ≡ 0` give `S ≡ 0`. -/
theorem s_small {U2 U3 S l e G : C7} (u2 : ‖U2‖ = 1) (u3 : ‖U3‖ = 1) (uG : ‖G‖ = 1)
    (ie : ‖e‖ ≤ 1) (h2 : ‖U2 * (S * l) * G ^ 3‖ < 1)
    (h3 : ‖U3 * (S * (3 * G + l * e)) * G ^ 4‖ < 1) : ‖S‖ < 1 := by
  rw [norm_mul, norm_mul, norm_pow, u2, uG, one_pow, one_mul, mul_one] at h2
  rw [norm_mul, norm_mul, norm_pow, u3, uG, one_pow, one_mul, mul_one] at h3
  have e3 : 3 * (S * G) = S * (3 * G + l * e) - S * l * e := by ring
  have h : ‖(3 : C7) * (S * G)‖ < 1 := by
    rw [e3]
    exact Frob24.lt_sub h3 (lt_of_le_of_lt (Frob24.mul_small le_rfl ie) h2)
  rw [norm_mul, norm_mul, norm_three, uG, one_mul, mul_one] at h
  exact h

/-! ## The rows `0 < v(D) ≤ k` -/

section Mid

variable {z : ℕ} {t p q B C X Y τ : C7}

/-- `L₀ = pY + X − 2q` is a unit for a boundary direction, if `XY ≡ 1`. -/
theorem unit_L0 (hz : z = 0 ∨ z = 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1)
    (hp : ‖p - (z : C7)‖ < 1) (hq : ‖q + (z : C7)‖ < 1) (hXY : ‖X * Y - 1‖ < 1) :
    ‖p * Y + X - 2 * q‖ = 1 := by
  rcases hz with rfl | rfl
  · rw [Nat.cast_zero, sub_zero] at hp
    rw [Nat.cast_zero, add_zero] at hq
    have hlt : ‖(p * Y + X - 2 * q) - X‖ < ‖X‖ := by
      have e : (p * Y + X - 2 * q) - X = p * Y - 2 * q := by ring
      rw [e, hX]
      exact Frob24.lt_sub (lt_of_le_of_lt (Frob24.mul_small le_rfl hY.le) hp)
        (lt_of_le_of_lt (Frob24.small_mul Cubic22.n2 le_rfl) hq)
    rw [UCensus.norm_eq_of_sub_lt hlt, hX]
  · rw [Nat.cast_one] at hp hq
    have hlt : ‖X * (p * Y + X - 2 * q) - (1 + X) ^ 2‖ < ‖(1 + X) ^ 2‖ := by
      have e : X * (p * Y + X - 2 * q) - (1 + X) ^ 2 =
          (X * Y - 1) + X * ((p - 1) * Y - 2 * (q + 1)) := by ring
      rw [e, norm_pow, hX1, one_pow]
      refine FlatExtra.nlt_add hXY (lt_of_le_of_lt (Frob24.small_mul hX.le le_rfl) ?_)
      exact Frob24.lt_sub (lt_of_le_of_lt (Frob24.mul_small le_rfl hY.le) hp)
        (lt_of_le_of_lt (Frob24.small_mul Cubic22.n2 le_rfl) hq)
    have h := UCensus.norm_eq_of_sub_lt hlt
    rw [norm_mul, hX, one_mul, norm_pow, hX1, one_pow] at h
    exact h

set_option maxHeartbeats 1000000 in
/-- **The rows `0 < v(D) < k` and `v(D) = k` of the entry table.** If `‖t‖ ≤ ‖D‖ < 1`, then
`‖D‖ = ‖t‖` and `‖XY − 1‖ < ‖t‖`: the place is in the chart `G₁`. -/
theorem ent_mid (hz : z = 0 ∨ z = 1) (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hC : τ * C = 1)
    (hτ : ‖τ‖ < 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1)
    (hp : ‖p - (z : C7)‖ < 1) (hq : ‖q + (z : C7)‖ < 1) (hB : ‖τ * B + (z : C7)‖ < 1)
    (h2 : Psi (t * p) (1 + t * q) t B C X Y 2 = 0)
    (h3 : Psi (t * p) (1 + t * q) t B C X Y 3 = 0)
    (hlow : ‖t‖ ≤ ‖hessDet (t * p) (1 + t * q) t X Y‖)
    (hup : ‖hessDet (t * p) (1 + t * q) t X Y‖ < 1) :
    ‖hessDet (t * p) (1 + t * q) t X Y‖ = ‖t‖ ∧ ‖X * Y - 1‖ < ‖t‖ := by
  obtain ⟨D, hDd⟩ : ∃ D : C7, D = hessDet (t * p) (1 + t * q) t X Y := ⟨_, rfl⟩
  have hD0' : hessDet (t * p) (1 + t * q) t X Y ≠ 0 := by
    intro h
    rw [h, norm_zero] at hlow
    exact absurd (le_antisymm hlow (norm_nonneg t)) (norm_ne_zero_iff.mpr ht0)
  have h4' : ‖hessDet (t * p) (1 + t * q) t X Y‖ ≤ ‖D‖ := le_of_eq (by rw [hDd])
  rw [← hDd] at hlow hup ⊢
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have hDpos : 0 < ‖D‖ := lt_of_lt_of_le htpos hlow
  have hD0 : D ≠ 0 := norm_pos_iff.mp hDpos
  have iz : ‖(z : C7)‖ ≤ 1 := TPoint.norm_nat_le_one z
  have ip : ‖p‖ ≤ 1 := Cen22.int_of_cong hp
  have iq : ‖q‖ ≤ 1 := by
    have e : q = (q + (z : C7)) - (z : C7) := by ring
    rw [e]
    exact Frob24.le_sub hq.le iz
  have iB : ‖τ * B‖ ≤ 1 := by
    have e : τ * B = (τ * B + (z : C7)) - (z : C7) := by ring
    rw [e]
    exact Frob24.le_sub hB.le iz
  -- the determinant
  have hdet : D = (X * Y - 1) + t * (p * Y + X - 2 * q) + t ^ 2 * (p - q ^ 2) := by
    rw [hDd]
    unfold hessDet
    ring
  have nc : ‖p - q ^ 2‖ ≤ 1 := Frob24.le_sub ip (Cubic22.i_pow iq 2)
  have nL : ‖p * Y + X - 2 * q‖ ≤ 1 :=
    Frob24.le_sub (Cubic22.i_add (Cubic22.i_mul ip hY.le) hX.le) (Cubic22.i_mul Cubic22.n2 iq)
  have nt2 : ∀ c : C7, ‖c‖ ≤ 1 → ‖t ^ 2 * c‖ < ‖t‖ := by
    intro c hc
    refine lt_of_le_of_lt (Frob24.mul_small le_rfl hc) ?_
    rw [norm_pow, pow_two]
    calc ‖t‖ * ‖t‖ < 1 * ‖t‖ := mul_lt_mul_of_pos_right ht htpos
      _ = ‖t‖ := one_mul _
  have ntL : ‖t * (p * Y + X - 2 * q)‖ ≤ ‖t‖ := Frob24.mul_small le_rfl nL
  have i3 : ‖X * Y - 1‖ ≤ ‖D‖ := by
    have e : X * Y - 1 = D - t * (p * Y + X - 2 * q) - t ^ 2 * (p - q ^ 2) := by
      linear_combination -hdet
    rw [e]
    exact Frob24.le_sub (Frob24.le_sub le_rfl (ntL.trans hlow)) ((nt2 _ nc).le.trans hlow)
  have hXY1 : ‖X * Y - 1‖ < 1 := lt_of_le_of_lt i3 hup
  -- the scaled variables
  obtain ⟨T, hT⟩ : ∃ T : C7, T = t / D := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : C7, S = (X * Y - 1) / D := ⟨_, rfl⟩
  have hTD : T * D = t := by
    rw [hT]
    exact div_mul_cancel₀ t hD0
  have hSD : S * D = X * Y - 1 := by
    rw [hS]
    exact div_mul_cancel₀ _ hD0
  have iT : ‖T‖ ≤ 1 := by
    rw [hT, norm_div]
    exact (div_le_one hDpos).mpr hlow
  have iS : ‖S‖ ≤ 1 := by
    rw [hS, norm_div]
    exact (div_le_one hDpos).mpr i3
  have e0 : t * p / D = p * T := by
    rw [hT]
    ring
  have e1 : (1 + t * q - 1) / D = q * T := by
    rw [hT]
    ring
  have h0' : ‖t * p‖ ≤ ‖D‖ := (Frob24.mul_small le_rfl ip).trans hlow
  have h1' : ‖1 + t * q - 1‖ ≤ ‖D‖ := by
    have e : 1 + t * q - 1 = t * q := by ring
    rw [e]
    exact (Frob24.mul_small le_rfl iq).trans hlow
  -- the forms `KA 2`, `KA 3` at the scaled point
  obtain ⟨hK2, hord2, -⟩ := ka_facts (j := 2) (Or.inr (Or.inl rfl))
  obtain ⟨hK3, hord3, -⟩ := ka_facts (j := 3) (Or.inr (Or.inr rfl))
  have k2 := ka_scaled (j := 2) (by simp) hK2 hord2 (B := B) (x := 0) hX hC hD0' hD0 hup.le h0'
    h1' hlow i3 h4' hY.le iB hτ.le (by rw [h2, mul_zero, mul_zero])
  have k3 := ka_scaled (j := 3) (by simp) hK3 hord3 (B := B) (x := 0) hX hC hD0' hD0 hup.le h0'
    h1' hlow i3 h4' hY.le iB hτ.le (by rw [h3, mul_zero, mul_zero])
  rw [e0, e1, ← hT, ← hS, ← hDd, zero_sub, norm_neg] at k2 k3
  -- the model point
  have m2 := model_at hz (j := 2) (Or.inr (Or.inl rfl)) ip iq iT iS hup.le hY.le hX iB hp hq hB
    hτ
  have m3 := model_at hz (j := 3) (Or.inr (Or.inr rfl)) ip iq iT iS hup.le hY.le hX iB hp hq hB
    hτ
  obtain ⟨w, hw⟩ : ∃ w : ℕ → C7,
      w = ptK ((z : C7) * T) (-((z : C7) * T)) T S D Y X (-(z : C7)) 0 X⁻¹ := ⟨_, rfl⟩
  rw [← hw] at m2 m3
  have l2 : ‖eval w (litM z 2)‖ < 1 := small_of_sub (lt_of_le_of_lt k2 hup) m2
  have l3 : ‖eval w (litM z 3)‖ < 1 := small_of_sub (lt_of_le_of_lt k3 hup) m3
  have w2 : w 2 = T := congrFun hw 2
  have w3 : w 3 = S := congrFun hw 3
  have w6 : w 6 = X := congrFun hw 6
  rw [eval_litM2, w3] at l2
  rw [eval_litM3, w3] at l3
  have u6 : ‖w 6‖ = 1 := by
    rw [w6]
    exact hX
  have u61 : ‖w 6 + 1‖ = 1 := by
    rw [w6, add_comm]
    exact hX1
  have hXi : ‖X⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, hX, inv_one])
  have i0 : ‖(0 : C7)‖ ≤ 1 := by
    rw [norm_zero]
    exact zero_le_one
  have iw : ∀ k, ‖w k‖ ≤ 1 := by
    rw [hw]
    exact ptK_int (Cubic22.i_mul iz iT) (Cubic22.i_neg (Cubic22.i_mul iz iT)) iT iS hup.le
      hY.le hX.le (Cubic22.i_neg iz) i0 hXi
  have ie : ‖eval w (eM z)‖ ≤ 1 := Deriv7.norm_eval_int iw _ (eM_int hz)
  -- `G` is a unit
  have uG : ‖eval w (gM z)‖ = 1 := by
    rcases hz with rfl | rfl
    · rw [Nat.cast_zero, sub_zero] at hp
      rw [Nat.cast_zero, add_zero] at hq
      rw [eval_gM0, w3, w6, w2]
      have e : (S + X * T - 1) * D = t * (2 * q - p * Y) - t ^ 2 * (p - q ^ 2) := by
        linear_combination hSD + X * hTD - hdet
      have hs : ‖2 * q - p * Y‖ < 1 :=
        Frob24.lt_sub (lt_of_le_of_lt (Frob24.small_mul Cubic22.n2 le_rfl) hq)
          (lt_of_le_of_lt (Frob24.mul_small le_rfl hY.le) hp)
      have hlt : ‖(S + X * T - 1) * D‖ < ‖D‖ := by
        rw [e]
        exact Frob24.lt_sub (lt_of_lt_of_le (t_small ht0 hs) hlow)
          (lt_of_lt_of_le (nt2 _ nc) hlow)
      exact Cen22.unit_of_cong norm_one (lt_one_of_mul hDpos hlt)
    · rw [Nat.cast_one] at hp hq
      rw [eval_gM1, w3, w6, w2]
      have e : (S * X + T * (X + 1) ^ 2 - X) * D =
          t * ((1 - X * Y) + (1 - p) * (X * Y) + 2 * ((1 + q) * X)) -
            t ^ 2 * (X * (p - q ^ 2)) := by
        linear_combination X * hSD + (X + 1) ^ 2 * hTD - X * hdet
      have iXY : ‖X * Y‖ ≤ 1 := Cubic22.i_mul hX.le hY.le
      have s1 : ‖1 - X * Y‖ < 1 := by
        rw [norm_sub_rev]
        exact hXY1
      have s2 : ‖(1 - p) * (X * Y)‖ < 1 := by
        refine lt_of_le_of_lt (Frob24.mul_small le_rfl iXY) ?_
        rw [norm_sub_rev]
        exact hp
      have s3 : ‖2 * ((1 + q) * X)‖ < 1 := by
        refine lt_of_le_of_lt (Frob24.small_mul Cubic22.n2 le_rfl) ?_
        refine lt_of_le_of_lt (Frob24.mul_small le_rfl hX.le) ?_
        rw [add_comm]
        exact hq
      have hs : ‖(1 - X * Y) + (1 - p) * (X * Y) + 2 * ((1 + q) * X)‖ < 1 :=
        FlatExtra.nlt_add (FlatExtra.nlt_add s1 s2) s3
      have hlt : ‖(S * X + T * (X + 1) ^ 2 - X) * D‖ < ‖D‖ := by
        rw [e]
        exact Frob24.lt_sub (lt_of_lt_of_le (t_small ht0 hs) hlow)
          (lt_of_lt_of_le (nt2 _ (Cubic22.i_mul hX.le nc)) hlow)
      exact Cen22.unit_of_cong hX (lt_one_of_mul hDpos hlt)
  -- `S` is small
  have sS : ‖S‖ < 1 := s_small (unit_uM hz 2 u6 u61) (unit_uM hz 3 u6 u61) uG ie l2 l3
  have hXYlt : ‖X * Y - 1‖ < ‖D‖ := by
    rw [← hSD, norm_mul]
    calc ‖S‖ * ‖D‖ < 1 * ‖D‖ := mul_lt_mul_of_pos_right sS hDpos
      _ = ‖D‖ := one_mul _
  -- `‖D‖ = ‖t‖`
  have uL : ‖p * Y + X - 2 * q‖ = 1 := unit_L0 hz hX hX1 hY hp hq hXY1
  have ntL' : ‖t * (p * Y + X - 2 * q)‖ = ‖t‖ := by rw [norm_mul, uL, mul_one]
  have n1 : ‖t * (p * Y + X - 2 * q) + t ^ 2 * (p - q ^ 2)‖ = ‖t‖ := by
    have hlt : ‖t ^ 2 * (p - q ^ 2)‖ < ‖t * (p * Y + X - 2 * q)‖ := by
      rw [ntL']
      exact nt2 _ nc
    rw [FlatExtra.nadd_of_lt hlt, ntL']
  have nDt : ‖D‖ = ‖t‖ := by
    have e : t * (p * Y + X - 2 * q) + t ^ 2 * (p - q ^ 2) = D + -(X * Y - 1) := by
      linear_combination -hdet
    have hlt : ‖-(X * Y - 1)‖ < ‖D‖ := by
      rw [norm_neg]
      exact hXYlt
    have n2 := FlatExtra.nadd_of_lt hlt
    rw [← e, n1] at n2
    exact n2.symm
  refine ⟨nDt, ?_⟩
  rw [← nDt]
  exact hXYlt

set_option maxHeartbeats 1000000 in
/-- **The first equation on `G₁`**: `R = tτ²r ≡ 1/2`. -/
theorem ent_R {r : C7} (hz : z = 0 ∨ z = 1) (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hC : τ * C = 1)
    (hτ : ‖τ‖ < 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1)
    (hp : ‖p - (z : C7)‖ < 1) (hq : ‖q + (z : C7)‖ < 1) (hB : ‖τ * B + (z : C7)‖ < 1)
    (h1 : lam (t * p) (1 + t * q) t B C X Y 1 = r)
    (hDt : ‖hessDet (t * p) (1 + t * q) t X Y‖ = ‖t‖) (hQ : ‖X * Y - 1‖ < ‖t‖) :
    ‖t * τ ^ 2 * r - 1 / 2‖ < 1 := by
  obtain ⟨D, hDd⟩ : ∃ D : C7, D = hessDet (t * p) (1 + t * q) t X Y := ⟨_, rfl⟩
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have hD0' : hessDet (t * p) (1 + t * q) t X Y ≠ 0 := by
    intro h
    rw [h, norm_zero] at hDt
    exact absurd hDt.symm (norm_ne_zero_iff.mpr ht0)
  have nD : ‖D‖ = ‖t‖ := by
    rw [hDd]
    exact hDt
  have iz : ‖(z : C7)‖ ≤ 1 := TPoint.norm_nat_le_one z
  have ip : ‖p‖ ≤ 1 := Cen22.int_of_cong hp
  have iq : ‖q‖ ≤ 1 := by
    have e : q = (q + (z : C7)) - (z : C7) := by ring
    rw [e]
    exact Frob24.le_sub hq.le iz
  have iB : ‖τ * B‖ ≤ 1 := by
    have e : τ * B = (τ * B + (z : C7)) - (z : C7) := by ring
    rw [e]
    exact Frob24.le_sub hB.le iz
  have hdet : D = (X * Y - 1) + t * (p * Y + X - 2 * q) + t ^ 2 * (p - q ^ 2) := by
    rw [hDd]
    unfold hessDet
    ring
  have nc : ‖p - q ^ 2‖ ≤ 1 := Frob24.le_sub ip (Cubic22.i_pow iq 2)
  have hXY1 : ‖X * Y - 1‖ < 1 := lt_trans hQ ht
  -- `δ = D/t` and `Q = (XY − 1)/t`
  obtain ⟨δ, hδd⟩ : ∃ δ : C7, δ = D / t := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q : C7, Q = (X * Y - 1) / t := ⟨_, rfl⟩
  have hδ : δ * t = D := by
    rw [hδd]
    exact div_mul_cancel₀ D ht0
  have hQt : Q * t = X * Y - 1 := by
    rw [hQd]
    exact div_mul_cancel₀ _ ht0
  have nδ : ‖δ‖ = 1 := by
    rw [hδd, norm_div, nD]
    exact div_self htpos.ne'
  have sQ : ‖Q‖ < 1 := by
    rw [hQd, norm_div]
    exact (div_lt_one htpos).mpr hQ
  have hδ' : δ = Q + (p * Y + X - 2 * q) + t * (p - q ^ 2) := by
    refine mul_right_cancel₀ ht0 ?_
    linear_combination hδ + hdet - hQt
  -- the form `KA 1` at the point scaled by `t`
  obtain ⟨hK1, hord1, -⟩ := ka_facts (j := 1) (Or.inl rfl)
  have e0 : t * p / t = p * 1 := (div_eq_iff ht0).mpr (by ring)
  have e1 : (1 + t * q - 1) / t = q * 1 := (div_eq_iff ht0).mpr (by ring)
  have e2 : t / t = 1 := div_self ht0
  have h0' : ‖t * p‖ ≤ ‖t‖ := Frob24.mul_small le_rfl ip
  have h1' : ‖1 + t * q - 1‖ ≤ ‖t‖ := by
    have e : 1 + t * q - 1 = t * q := by ring
    rw [e]
    exact Frob24.mul_small le_rfl iq
  have hx : τ ^ (1 + 1) * X ^ (3 * 1) * Psi (t * p) (1 + t * q) t B C X Y 1 =
      t ^ (2 * 1) * (t * τ ^ 2 * r * X ^ 3 * δ ^ 3) := by
    unfold Psi
    rw [h1, ← hDd, ← hδ]
    ring
  have k1 := ka_scaled (j := 1) (by simp) hK1 hord1 (B := B) hX hC hD0' ht0 ht.le h0' h1' le_rfl
    hQ.le (le_of_eq hDt) hY.le iB hτ.le hx
  rw [e0, e1, e2, ← hQd, ← hDd] at k1
  have i1 : ‖(1 : C7)‖ ≤ 1 := le_of_eq norm_one
  have iD : ‖D‖ ≤ 1 := by
    rw [nD]
    exact ht.le
  have m1 := model_at hz (j := 1) (Or.inl rfl) ip iq i1 sQ.le iD hY.le hX iB hp hq hB hτ
  obtain ⟨w, hw⟩ : ∃ w : ℕ → C7,
      w = ptK ((z : C7) * 1) (-((z : C7) * 1)) 1 Q D Y X (-(z : C7)) 0 X⁻¹ := ⟨_, rfl⟩
  rw [← hw] at m1
  have w2 : w 2 = 1 := congrFun hw 2
  have w3 : w 3 = Q := congrFun hw 3
  have w6 : w 6 = X := congrFun hw 6
  -- `R X³ δ³ ≡ 4 u₁ G²`
  have c1 : ‖t * τ ^ 2 * r * X ^ 3 * δ ^ 3 - eval w (litM z 1)‖ < 1 := by
    have e : t * τ ^ 2 * r * X ^ 3 * δ ^ 3 - eval w (litM z 1) =
        (t * τ ^ 2 * r * X ^ 3 * δ ^ 3 -
          eval (ptK (p * 1) (q * 1) 1 Q D Y X (τ * B) τ X⁻¹) (KA 1).1) +
        (eval (ptK (p * 1) (q * 1) 1 Q D Y X (τ * B) τ X⁻¹) (KA 1).1 -
          eval w (litM z 1)) := by ring
    rw [e]
    exact FlatExtra.nlt_add (lt_of_le_of_lt k1 ht) m1
  rw [eval_litM1] at c1
  -- `u₁ G² ≡ X³ δ³`
  have iX1 : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact hX1
  have c2 : ‖eval w (uM z 1) * eval w (gM z) ^ 2 - X ^ 3 * δ ^ 3‖ < 1 := by
    rcases hz with rfl | rfl
    · rw [Nat.cast_zero, sub_zero] at hp
      rw [Nat.cast_zero, add_zero] at hq
      rw [eval_uM0, eval_gM0, w3, w6, w2]
      have cG : ‖(Q + X * 1) - X‖ < 1 := by
        have e : (Q + X * 1) - X = Q := by ring
        rw [e]
        exact sQ
      have cδ : ‖δ - X‖ < 1 := by
        have e : δ - X = Q + (p * Y - 2 * q) + t * (p - q ^ 2) := by
          rw [hδ']
          ring
        rw [e]
        refine FlatExtra.nlt_add (FlatExtra.nlt_add sQ ?_) ?_
        · exact Frob24.lt_sub (lt_of_le_of_lt (Frob24.mul_small le_rfl hY.le) hp)
            (lt_of_le_of_lt (Frob24.small_mul Cubic22.n2 le_rfl) hq)
        · exact lt_of_le_of_lt (Frob24.mul_small le_rfl nc) ht
      have iG : ‖Q + X * 1‖ ≤ 1 := by
        rw [mul_one]
        exact FlatExtra.nle_add sQ.le hX.le
      have a1 := UCensus.norm_pow_sub_pow_lt iG hX.le cG 2
      have a2 := UCensus.norm_pow_sub_pow_lt nδ.le hX.le cδ 3
      have e : X ^ (3 * 1 + 1) * (Q + X * 1) ^ 2 - X ^ 3 * δ ^ 3 =
          X ^ 4 * ((Q + X * 1) ^ 2 - X ^ 2) - X ^ 3 * (δ ^ 3 - X ^ 3) := by ring
      rw [e]
      exact Frob24.lt_sub (lt_of_le_of_lt (Frob24.small_mul (Cubic22.i_pow hX.le 4) le_rfl) a1)
        (lt_of_le_of_lt (Frob24.small_mul (Cubic22.i_pow hX.le 3) le_rfl) a2)
    · rw [Nat.cast_one] at hp hq
      rw [eval_uM11, eval_gM1, w3, w6, w2]
      have iM : ‖(X + 1) ^ 2‖ ≤ 1 := Cubic22.i_pow iX1.le 2
      have cG : ‖(Q * X + 1 * (X + 1) ^ 2) - (X + 1) ^ 2‖ < 1 := by
        have e : (Q * X + 1 * (X + 1) ^ 2) - (X + 1) ^ 2 = Q * X := by ring
        rw [e]
        exact lt_of_le_of_lt (Frob24.mul_small le_rfl hX.le) sQ
      have cδ : ‖X * δ - (X + 1) ^ 2‖ < 1 := by
        have e : X * δ - (X + 1) ^ 2 =
            X * Q + ((X * Y - 1) + X * ((p - 1) * Y - 2 * (q + 1))) +
              t * (X * (p - q ^ 2)) := by
          rw [hδ']
          ring
        rw [e]
        refine FlatExtra.nlt_add (FlatExtra.nlt_add ?_ (FlatExtra.nlt_add hXY1 ?_)) ?_
        · exact lt_of_le_of_lt (Frob24.small_mul hX.le le_rfl) sQ
        · refine lt_of_le_of_lt (Frob24.small_mul hX.le le_rfl) ?_
          exact Frob24.lt_sub (lt_of_le_of_lt (Frob24.mul_small le_rfl hY.le) hp)
            (lt_of_le_of_lt (Frob24.small_mul Cubic22.n2 le_rfl) hq)
        · exact lt_of_le_of_lt (Frob24.mul_small le_rfl (Cubic22.i_mul hX.le nc)) ht
      have iG : ‖Q * X + 1 * (X + 1) ^ 2‖ ≤ 1 := by
        rw [one_mul]
        exact FlatExtra.nle_add (Cubic22.i_mul sQ.le hX.le) iM
      have iXδ : ‖X * δ‖ ≤ 1 := Cubic22.i_mul hX.le nδ.le
      have a1 := UCensus.norm_pow_sub_pow_lt iG iM cG 2
      have a2 := UCensus.norm_pow_sub_pow_lt iXδ iM cδ 3
      have e : (X + 1) ^ 2 * (Q * X + 1 * (X + 1) ^ 2) ^ 2 - X ^ 3 * δ ^ 3 =
          (X + 1) ^ 2 * ((Q * X + 1 * (X + 1) ^ 2) ^ 2 - ((X + 1) ^ 2) ^ 2) -
            ((X * δ) ^ 3 - ((X + 1) ^ 2) ^ 3) := by ring
      rw [e]
      exact Frob24.lt_sub (lt_of_le_of_lt (Frob24.small_mul iM le_rfl) a1) a2
  -- `R ≡ 1/2`
  have u3 : ‖X ^ 3 * δ ^ 3‖ = 1 := by
    rw [norm_mul, norm_pow, norm_pow, hX, nδ, one_pow, one_mul]
  have h47 : ‖(4 : C7) - 1 / 2‖ < 1 := by
    have e : (4 : C7) - 1 / 2 = 7 * (1 / 2) := by norm_num
    rw [e, norm_mul, Frob24.norm_seven, norm_div, norm_one, Val7.norm_two, div_one, mul_one]
    norm_num
  have i4 : ‖(4 : C7)‖ ≤ 1 := le_of_eq norm_four
  have hfin : ‖(t * τ ^ 2 * r - 1 / 2) * (X ^ 3 * δ ^ 3)‖ < 1 := by
    have e : (t * τ ^ 2 * r - 1 / 2) * (X ^ 3 * δ ^ 3) =
        (t * τ ^ 2 * r * X ^ 3 * δ ^ 3 - 4 * (eval w (uM z 1) * eval w (gM z) ^ 2)) +
          4 * (eval w (uM z 1) * eval w (gM z) ^ 2 - X ^ 3 * δ ^ 3) +
          (4 - 1 / 2) * (X ^ 3 * δ ^ 3) := by ring
    rw [e]
    refine FlatExtra.nlt_add (FlatExtra.nlt_add c1 ?_) ?_
    · exact lt_of_le_of_lt (Frob24.small_mul i4 le_rfl) c2
    · exact lt_of_le_of_lt (Frob24.mul_small le_rfl (le_of_eq u3)) h47
  rw [norm_mul, u3, mul_one] at hfin
  exact hfin

end Mid

end NahmDR.BP
