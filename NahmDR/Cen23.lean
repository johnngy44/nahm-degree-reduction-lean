import NahmDR.Cen23Data
import NahmDR.Cen22

/-!
# The leading census of Lemma 23.8: from the fibres to the places

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.8.
`leading_point23` is `Cen22.leading_point` for the matrix residues `M23` of Section 23.7: let
`(a, b; b, d)` be integral in `ℂ₇` with residue in `M23`, let `X, Y` be a point with
`X, 1 + X, Y, 1 + Y, D` units, and let the shifts have a pole, `‖B‖, ‖C‖ ≤ β`, `β ≥ 7`,
`‖θ‖ β = 1`. Suppose `λ₁ = r`, `λ₂ = λ₃ = 0`. Let `f` be the fibre of the residues of `a, b, d`,
of the direction `(θB, θC)` and of `ρ = θ² r`. If `f` is not one of the 81 curve fibres, then the
fibre has a point `(x₀, y₀)` and `X ≡ x₀`, `Y ≡ y₀`: all such places have the same residue point.

The chart and the leading forms are those of `Cen22.lean` (`Cen22.chart_small`, which does not
use the regularity of the residue); only the census changes (`Cen23Data.census23All_ok`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.QPoly NahmDR.Deriv7 NahmDR.Cen22

namespace NahmDR.Cen23

/-! ## The census -/

/-- **The leading census of Lemma 23.8**: a fibre with matrix residue in `M23` is a curve fibre
or is checked. -/
theorem fib_ok23 {a b d u v rho : ℕ} (ha : a < 7) (hb : b < 7) (hd : d < 7)
    (huv : (u, v) ∈ dirs) (hr : rho < 7) (hm : inM a b d = true) :
    isCurve23 ⟨a, b, d, u, v, rho⟩ = true ∨ fibCheckW23 cp0 ⟨a, b, d, u, v, rho⟩ = true := by
  have h0 : census23All = true := census23All_ok
  unfold census23All at h0
  have h1 : census23A cp0 a = true := List.all_eq_true.mp h0 a (List.mem_range.mpr ha)
  unfold census23A at h1
  have h2 : (!inM a b d ||
      census23ABD (specABD a b d cp0.E0) (specABD a b d cp0.F2) (specABD a b d cp0.F3)
        (specABD a b d cp0.D) a b d) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp h1 b (List.mem_range.mpr hb)) d
      (List.mem_range.mpr hd)
  rw [hm, Bool.not_true, Bool.false_or] at h2
  unfold census23ABD at h2
  have h4 : census23UV (specUV u v (specABD a b d cp0.E0)) (specUV u v (specABD a b d cp0.F2))
      (specUV u v (specABD a b d cp0.F3)) (specUV u v (specABD a b d cp0.D)) a b d u v = true :=
    List.all_eq_true.mp h2 (u, v) huv
  unfold census23UV at h4
  have h5 : (isCurve23 ⟨a, b, d, u, v, rho⟩ ||
      fibCheckP23 (specR rho (specUV u v (specABD a b d cp0.E0)))
        (specR rho (specUV u v (specABD a b d cp0.F2)))
        (specR rho (specUV u v (specABD a b d cp0.F3)))
        (specR rho (specUV u v (specABD a b d cp0.D))) ⟨a, b, d, u, v, rho⟩) = true :=
    List.all_eq_true.mp h4 rho (List.mem_range.mpr hr)
  rw [Bool.or_eq_true] at h5
  rcases h5 with h6 | h6
  · exact Or.inl h6
  · right
    rw [fibCheckW23, specF_eq, specF_eq, specF_eq, specF_eq]
    exact h6

/-! ## The places -/

/-- **A checked fibre at a point** (`Cen22.fibre_point` for the builder of `Cen23Defs.lean`). -/
theorem fibre_point23 {f : Fib} (hchk : fibCheckW23 cp0 f = true) {X Y : C7} (hX : ‖X‖ = 1)
    (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1) (hY1 : ‖1 + Y‖ = 1)
    (sE : ‖eval (wC (f.a : C7) (f.b : C7) (f.d : C7) (f.u : C7) (f.v : C7) (f.rho : C7) X Y)
      cE0‖ < 1)
    (s2 : ‖eval (wC (f.a : C7) (f.b : C7) (f.d : C7) (f.u : C7) (f.v : C7) (f.rho : C7) X Y)
      cF2‖ < 1)
    (s3 : ‖eval (wC (f.a : C7) (f.b : C7) (f.d : C7) (f.u : C7) (f.v : C7) (f.rho : C7) X Y)
      cF3‖ < 1)
    (uD : ‖eval (wC (f.a : C7) (f.b : C7) (f.d : C7) (f.u : C7) (f.v : C7) (f.rho : C7) X Y)
      Dch‖ = 1) :
    ∃ xy : ℕ × ℕ, (buildW23 cp0 f).pt = some xy ∧
      ‖X - (xy.1 : C7)‖ < 1 ∧ ‖Y - (xy.2 : C7)‖ < 1 := by
  obtain ⟨W0, hW0⟩ : ∃ W0 : ℕ → C7, W0 = wC (f.a : C7) (f.b : C7) (f.d : C7) (f.u : C7)
      (f.v : C7) (f.rho : C7) X Y := ⟨_, rfl⟩
  rw [← hW0] at sE s2 s3 uD
  have hW0i : ∀ i, ‖W0 i‖ ≤ 1 := by
    rw [hW0]
    exact wC_le (TPoint.norm_nat_le_one f.a) (TPoint.norm_nat_le_one f.b)
      (TPoint.norm_nat_le_one f.d) (TPoint.norm_nat_le_one f.u) (TPoint.norm_nat_le_one f.v)
      (TPoint.norm_nat_le_one f.rho) hX.le hY.le
  have W00 : W0 0 = X := by rw [hW0, wC0]
  have W01 : W0 1 = Y := by rw [hW0, wC1]
  unfold fibCheckW23 fibCheckP23 at hchk
  rw [cp0_E0, cp0_F2, cp0_F3, cp0_D] at hchk
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨oE, o2⟩, o3⟩, oD⟩, hB'⟩ := hchk
  have vE : eval W0 (sh (specF f cE0)) = eval W0 cE0 := by
    rw [eval_sh _ _ oE, hW0, eval_specF]
  have v2 : eval W0 (sh (specF f cF2)) = eval W0 cF2 := by
    rw [eval_sh _ _ o2, hW0, eval_specF]
  have v3 : eval W0 (sh (specF f cF3)) = eval W0 cF3 := by
    rw [eval_sh _ _ o3, hW0, eval_specF]
  have vD : eval W0 (sh (specF f Dch)) = eval W0 Dch := by
    rw [eval_sh _ _ oD, hW0, eval_specF]
  have hS : ∀ s ∈ [sh (specF f cE0), sh (specF f cF2), sh (specF f cF3)],
      ‖eval W0 s‖ < 1 := by
    intro s hs
    rcases List.mem_cons.mp hs with h | hs
    · rw [h, vE]
      exact sE
    rcases List.mem_cons.mp hs with h | hs
    · rw [h, v2]
      exact s2
    rw [List.mem_singleton.mp hs, v3]
    exact s3
  have hU : ∀ s ∈ [vX, add vX one, vY, add vY one, sh (specF f Dch)], ‖eval W0 s‖ = 1 := by
    intro s hs
    rcases List.mem_cons.mp hs with h | hs
    · rw [h, vX, eval_var, W00]
      exact hX
    rcases List.mem_cons.mp hs with h | hs
    · rw [h, eval_add, vX, eval_var, W00, one, eval_const, map_one, add_comm]
      exact hX1
    rcases List.mem_cons.mp hs with h | hs
    · rw [h, vY, eval_var, W01]
      exact hY
    rcases List.mem_cons.mp hs with h | hs
    · rw [h, eval_add, vY, eval_var, W01, one, eval_const, map_one, add_comm]
      exact hY1
    rw [List.mem_singleton.mp hs, vD]
    exact uD
  obtain ⟨xy, hpt, hx, hy⟩ := fibCheckB_sound hW0i hB' hS hU
  rw [W00] at hx
  rw [W01] at hy
  refine ⟨xy, ?_, hx, hy⟩
  rw [buildP23] at hpt
  rw [buildW23, cp0_F2, cp0_F3, cp0_D]
  exact hpt

/-- **The leading census of Lemma 23.8 at a place.** Under the hypotheses of the header, the
residue point of `(X, Y)` is the point of the fibre. -/
theorem leading_point23 {a b d B C X Y θ r : C7} {β : ℝ} {a0 b0 d0 u0 v0 r0 : ℕ}
    (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7) (huv : (u0, v0) ∈ dirs) (hr0 : r0 < 7)
    (hm : inM a0 b0 d0 = true)
    (hnc : isCurve23 ⟨a0, b0, d0, u0, v0, r0⟩ = false)
    (ha : ‖a - (a0 : C7)‖ < 1) (hb : ‖b - (b0 : C7)‖ < 1) (hd : ‖d - (d0 : C7)‖ < 1)
    (hu : ‖θ * B - (u0 : C7)‖ < 1) (hv : ‖θ * C - (v0 : C7)‖ < 1)
    (hρ : ‖θ ^ 2 * r - (r0 : C7)‖ < 1)
    (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1) (hY1 : ‖1 + Y‖ = 1)
    (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β)
    (hC : ‖C‖ ≤ β) (h1 : lam a b d B C X Y 1 = r) (h2 : lam a b d B C X Y 2 = 0)
    (h3 : lam a b d B C X Y 3 = 0) :
    ∃ xy : ℕ × ℕ, (buildW23 cp0 ⟨a0, b0, d0, u0, v0, r0⟩).pt = some xy ∧
      ‖X - (xy.1 : C7)‖ < 1 ∧ ‖Y - (xy.2 : C7)‖ < 1 := by
  obtain ⟨-, -, -, hiE, hi2, hi3, hiD, -⟩ := chart_facts
  have ia := int_of_cong ha
  have ib := int_of_cong hb
  have idd := int_of_cong hd
  have iu := int_of_cong hu
  have iv := int_of_cong hv
  have iρ := int_of_cong hρ
  obtain ⟨sE, sF2, sF3⟩ := chart_small ia ib idd hX hY hD hβ hθ hB hC h1 h2 h3
  obtain ⟨W, hW⟩ : ∃ W : ℕ → C7, W = wC a b d (θ * B) (θ * C) (θ ^ 2 * r) X Y := ⟨_, rfl⟩
  obtain ⟨W0, hW0⟩ : ∃ W0 : ℕ → C7, W0 = wC (a0 : C7) (b0 : C7) (d0 : C7) (u0 : C7)
      (v0 : C7) (r0 : C7) X Y := ⟨_, rfl⟩
  have uD : ‖eval W Dch‖ = 1 := by rw [hW, eval_Dch, hD]
  rw [← hW] at sE sF2 sF3
  have hWi : ∀ i, ‖W i‖ ≤ 1 := by
    rw [hW]
    exact wC_le ia ib idd iu iv iρ hX.le hY.le
  have hW0i : ∀ i, ‖W0 i‖ ≤ 1 := by
    rw [hW0]
    exact wC_le (TPoint.norm_nat_le_one a0) (TPoint.norm_nat_le_one b0)
      (TPoint.norm_nat_le_one d0) (TPoint.norm_nat_le_one u0) (TPoint.norm_nat_le_one v0)
      (TPoint.norm_nat_le_one r0) hX.le hY.le
  have hWd : ∀ i, ‖W i - W0 i‖ < 1 := by
    rw [hW0, hW]
    exact wC_sub_lt ha hb hd hu hv hρ
  have cong : ∀ p : QPoly, intOK p = true → ‖eval W p - eval W0 p‖ < 1 :=
    fun p hp => UCensus.norm_eval_sub_lt hWi hW0i hWd p hp
  have hchk : fibCheckW23 cp0 ⟨a0, b0, d0, u0, v0, r0⟩ = true := by
    rcases fib_ok23 ha0 hb0 hd0 huv hr0 hm with h | h
    · rw [hnc] at h
      exact absurd h Bool.false_ne_true
    · exact h
  have tE : ‖eval W0 cE0‖ < 1 := small_of_sub sE (cong cE0 hiE)
  have t2 : ‖eval W0 cF2‖ < 1 := small_of_sub sF2 (cong cF2 hi2)
  have t3 : ‖eval W0 cF3‖ < 1 := small_of_sub sF3 (cong cF3 hi3)
  have tD : ‖eval W0 Dch‖ = 1 := by
    have h := cong Dch hiD
    rw [norm_sub_rev] at h
    exact unit_of_cong uD h
  rw [hW0] at tE t2 t3 tD
  exact fibre_point23 hchk hX hX1 hY hY1 tE t2 t3 tD

end NahmDR.Cen23
