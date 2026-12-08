import NahmDR.Flat24F

/-!
# The flat fibres: a datum on the exact locus

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 15.17, the
local part. At a conic place over the exact locus `p*` itself (`τ = 0`) the point lies on the
curve `Γ = 0`: `δ = g(h)` (`flat_exact`), so `XY = 1` for `X = h − tα*` and
`Y = ((1 + tβ*)² + tδ)/h − t` (`exact_XY`). Indeed `Fⱼ(h, δ; p*) = u (aⱼ + u rⱼ)` with
`u = δ − g` (`fo_val` with `w = 0`); if `u ≠ 0` all `āⱼ = ν̄ⱼ(h̄)` vanish, against `fib_nu`.

(For families 1, 2, `α* = 0` means `a = 0`, excluded by positive definiteness; for families 3, 4
`XY = 1` means `x + y = 1`, so the real point is `x = y = 1/2` and `K = ℚ`: Section 17.)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Top5 NahmDR.Deriv7 NahmDR.Cen22 NahmDR.Cusp24 NahmDR.Res22 NahmDR.FPoly

namespace NahmDR.Con24

namespace Flat

/-- On the curve: `((1 + tβ*)² + t g)/h − t = 1/(h − tα*)`. -/
theorem locus_Y {f : ℕ} {t h : C7} (ht : ‖t‖ < 1) (hh : ‖h‖ = 1) :
    ((1 + t * bS f) ^ 2 + t * gOf f t h) * h⁻¹ - t = (h - t * aS f)⁻¹ := by
  have h0 : h ≠ 0 := by
    intro e
    rw [e, norm_zero] at hh
    exact zero_ne_one hh
  have hhi : h * h⁻¹ = 1 := mul_inv_cancel₀ h0
  have hu0 : h - t ≠ 0 := by
    intro e
    have := nhs ht hh
    rw [e, norm_zero] at this
    exact zero_ne_one this
  have hui : (h - t) * (h - t)⁻¹ = 1 := mul_inv_cancel₀ hu0
  unfold aS bS gOf
  split_ifs
  · simp only [mul_zero, sub_zero, add_zero, one_pow]
    linear_combination t * hhi
  · rw [mul_one]
    linear_combination ((h - t)⁻¹ * (h * t - t ^ 2 + 1)) * hhi +
      (-h⁻¹ * t ^ 2 + 2 * h⁻¹ * t - h⁻¹ + t) * hui

/-- **On the exact locus the place lies on the curve** (Lemma 15.17): `δ = g(h)`. -/
theorem flat_exact {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {c : ℕ}
    (hfib : flatFib f (c : ZMod 7) = true)
    (k1 : chk2With 1 (hP 1) sH1 = true) (k2 : chk2With 2 (hP 2) sH2 = true)
    (k3 : chk2With 3 (hP 3) sH3 = true) (k4 : chk2With 4 (hP 4) sH4 = true)
    (v1 : Norm22.varsOK vP (hP 1) = true) (v2 : Norm22.varsOK vP (hP 2) = true)
    (v3 : Norm22.varsOK vP (hP 3) = true) (v4 : Norm22.varsOK vP (hP 4) = true)
    {t h δ C : C7} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hh : ‖h‖ = 1) (hh1 : ‖h + 1‖ = 1)
    (iδ : ‖δ‖ ≤ 1) (hδ0 : δ ≠ 0) (hδg : ‖δ - gOf f t h‖ < 1) (iC : ‖C‖ ≤ 1)
    (cC : (f = 1 ∨ f = 3) → ‖C - (c : C7)‖ < 1)
    (hF : ∀ j ∈ [1, 2, 3, 4], Fv j t h δ (aS f) (bS f) (lBs f C) (lCs f t C) (lR f t C) = 0) :
    δ = gOf f t h := by
  have z0 : ‖(0 : C7) - ((0 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_zero, sub_zero, norm_zero]
    exact zero_lt_one
  have w1 : ‖(0 : C7)‖ < 1 := by
    rw [norm_zero]
    exact zero_lt_one
  have L := fun {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) {s : String} (hc : chk2With j (hP j) s = true)
      (hv : Norm22.varsOK vP (hP j) = true) =>
    fo_val hf (c := c) hj hc hv (w := 0) (η0 := 0) (η1 := 0) (η3 := 0) (η4 := 0) (η5 := 0)
      ht0 ht hh hh1 iδ hδ0 hδg iC cC w1 z0 z0 z0 z0 z0
  have hu : ∀ {j : ℕ}, j ∈ [1, 2, 3, 4] → ∀ {s : String}, chk2With j (hP j) s = true →
      Norm22.varsOK vP (hP j) = true → δ - gOf f t h ≠ 0 →
      (toD (litP2 (famBase f (c : ZMod 7)) (resC h) (resC (gOf f t h)) (parseN2 s))).2 = 0 := by
    intro j hj s hc hv hne
    obtain ⟨a, b, r, q, ia, ib, ir, iq, E, ra, rb⟩ := L hj hc hv
    have e0 : Fv j t h δ (aS f + 0 * 0) (bS f + 0 * 0) (lBs f C + 0 * 0) (lCs f t C + 0 * 0)
        (lR f t C + 0 * 0) = 0 := by
      simp only [mul_zero, add_zero]
      exact hF j hj
    rw [E] at e0
    simp only [zero_mul, add_zero] at e0
    have e1 : a + (δ - gOf f t h) * r = 0 := (mul_eq_zero.mp e0).resolve_left hne
    have e2 : a = -((δ - gOf f t h) * r) := by linear_combination e1
    rw [← ra, e2]
    refine resC_eq_zero ?_
    rw [norm_neg, mul_comm]
    exact nlt_mul ir hδg
  by_contra hne
  have hne' : δ - gOf f t h ≠ 0 := fun e => hne (sub_eq_zero.mp e)
  have hξ : resC h ≠ 0 := resC_ne_zero hh
  have hξ1 : resC h + 1 ≠ 0 := by
    rw [← resC_one, ← resC_add hh.le (le_of_eq norm_one)]
    exact resC_ne_zero hh1
  obtain ⟨hgA, hgB⟩ := res_g hf ht hh hh1
  obtain ⟨M, hM, hnz⟩ := fib_nu hfib hξ hξ1 hgA hgB
  simp only [litH_eq, List.mem_cons, List.mem_nil_iff, or_false] at hM
  rcases hM with hM | hM | hM | hM
  · rw [hM] at hnz
    exact hnz (hu (by simp) k1 v1 hne')
  · rw [hM] at hnz
    exact hnz (hu (by simp) k2 v2 hne')
  · rw [hM] at hnz
    exact hnz (hu (by simp) k3 v3 hne')
  · rw [hM] at hnz
    exact hnz (hu (by simp) k4 v4 hne')

/-- **On the exact locus `XY = 1`.** -/
theorem exact_XY {f : ℕ} {t h δ : C7} (ht : ‖t‖ < 1) (hh : ‖h‖ = 1) (hδ : δ = gOf f t h) :
    (h - t * aS f) * (((1 + t * bS f) ^ 2 + t * δ) * h⁻¹ - t) = 1 := by
  have hq : h - t * aS f ≠ 0 := by
    have hn : ‖h - t * aS f‖ = 1 := by
      rw [← hh]
      refine UCensus.norm_eq_of_sub_lt ?_
      rw [show h - t * aS f - h = -(t * aS f) by ring, norm_neg, hh, mul_comm]
      refine nlt_mul ?_ ht
      unfold aS
      split_ifs
      · rw [norm_zero]
        exact zero_le_one
      · exact le_of_eq norm_one
    intro e
    rw [e, norm_zero] at hn
    exact zero_ne_one hn
  rw [hδ, locus_Y ht hh]
  exact mul_inv_cancel₀ hq

end Flat

end NahmDR.Con24
