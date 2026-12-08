import NahmDR.Cubic22
import NahmDR.Branch7
import NahmDR.FlatExtra

/-!
# Exact centres: a root of the determinant cubic near an approximate root (Section 14.4)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.4.
The valuation analysis takes place at an *exact* root `H` of the determinant cubic
`q(h) = d(d - 1)h³ - b²(b + 2d - 1)h² + b³(2a - 1 + b)h - b³a(a - 1)`.

**Statement (`root_near`).** If `a, b, d` are rational with `‖a‖, ‖b‖, ‖d‖ ≤ 1` in `ℂ₇`, `‖z‖ ≤ 1`,
`‖q(z)‖ < 1` and `‖q'(z)‖ = 1`, then `q` has a root `H` with `‖H - z‖ ≤ ‖q(z)‖`.

**Proof.** No Newton iteration: `q` splits over the algebraic closure, `q(x) = c ∏ (x - rᵢ)`
(`qcub_factor`). If every root had `‖rᵢ - z‖ > ε = ‖q(z)‖`, then at the Newton step
`w = -q(z)/q'(z)` (`‖w‖ = ε`) every factor keeps its norm, so `‖q(z + w)‖ = ε`; but the Taylor
expansion gives `‖q(z + w)‖ ≤ ε²`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Polynomial NahmDR.Strassmann NahmDR.Branch7

namespace NahmDR.Root14

/-- The cubic as a polynomial over `ℚ`. -/
def qPol (a b d : ℚ) : ℚ[X] :=
  C (d * (d - 1)) * X ^ 3 - C (b ^ 2 * (b + 2 * d - 1)) * X ^ 2 + C (b ^ 3 * (2 * a - 1 + b)) * X -
    C (b ^ 3 * (a * (a - 1)))

theorem eval_qPol (a b d : ℚ) (x : C7) :
    ((qPol a b d).map (algebraMap ℚ C7)).eval x = Cubic22.qcub (a : C7) b d x := by
  simp only [qPol, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  unfold Cubic22.qcub
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, eq_ratCast]

theorem norm_mprod (s : Multiset C7) (f : C7 → C7) :
    ‖(s.map f).prod‖ = (s.map fun r => ‖f r‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [norm_mul, ih]

theorem nle_add1 {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (C7.isNonarchimedean _ _).trans (max_le hx hy)

theorem nle_sub1 {x y : C7} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact nle_add1 hx (by rwa [norm_neg])

/-- **The cubic splits.** -/
theorem qcub_factor (a b d : ℚ) (hne : qPol a b d ≠ 0) :
    ∃ (c : C7) (s : Multiset C7),
      ∀ x : C7, Cubic22.qcub (a : C7) b d x = c * (s.map fun r => x - r).prod := by
  set PA := (qPol a b d).map (algebraMap ℚ (PadicAlgCl 7)) with hPA
  have hsplit : PA.Splits (RingHom.id _) := IsAlgClosed.splits PA
  have hfac := Polynomial.eq_prod_roots_of_splits_id hsplit
  refine ⟨ιA PA.leadingCoeff, PA.roots.map ιA, fun x => ?_⟩
  have hcomp : (algebraMap ℚ C7) = ιA.comp (algebraMap ℚ (PadicAlgCl 7)) := RingHom.ext_rat _ _
  have e1 : (qPol a b d).map (algebraMap ℚ C7) = PA.map ιA := by
    rw [hPA, Polynomial.map_map, ← hcomp]
  have key : (PA.map ιA).eval x =
      ιA PA.leadingCoeff * ((PA.roots.map ιA).map fun r => x - r).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, eval_mul, eval_C,
      Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map, Multiset.map_map]
    congr 1
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => ?_)
    simp [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [← eval_qPol, e1, key]

/-- **A root of `q` near an approximate root.** -/
theorem root_near {a b d : ℚ} (ha : ‖(a : C7)‖ ≤ 1) (hb : ‖(b : C7)‖ ≤ 1) (hd : ‖(d : C7)‖ ≤ 1)
    {z : C7} (hz : ‖z‖ ≤ 1) (hq : ‖Cubic22.qcub (a : C7) b d z‖ < 1)
    (hdq : ‖Cubic22.dqcub (a : C7) b d z‖ = 1) :
    ∃ H : C7, Cubic22.qcub (a : C7) b d H = 0 ∧ ‖H - z‖ ≤ ‖Cubic22.qcub (a : C7) b d z‖ := by
  by_cases h0 : ‖Cubic22.qcub (a : C7) b d z‖ = 0
  · exact ⟨z, norm_eq_zero.mp h0, by rw [sub_self, norm_zero, h0]⟩
  have hεp : 0 < ‖Cubic22.qcub (a : C7) b d z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  by_cases hne : qPol a b d = 0
  · exfalso
    have e := eval_qPol a b d z
    rw [hne, Polynomial.map_zero, eval_zero] at e
    rw [← e, norm_zero] at h0
    exact h0 rfl
  obtain ⟨c, s, hfac⟩ := qcub_factor a b d hne
  -- the Newton step
  have hdq0 : Cubic22.dqcub (a : C7) b d z ≠ 0 := fun h => by
    rw [h, norm_zero] at hdq
    norm_num at hdq
  obtain ⟨w, hw⟩ : ∃ w : C7, w = -Cubic22.qcub (a : C7) b d z / Cubic22.dqcub (a : C7) b d z :=
    ⟨_, rfl⟩
  have nw : ‖w‖ = ‖Cubic22.qcub (a : C7) b d z‖ := by rw [hw, norm_div, norm_neg, hdq, div_one]
  have hw1 : ‖w‖ ≤ 1 := by rw [nw]; exact hq.le
  have hlin : Cubic22.qcub (a : C7) b d z + Cubic22.dqcub (a : C7) b d z * w = 0 := by
    have e : Cubic22.dqcub (a : C7) b d z * w = -Cubic22.qcub (a : C7) b d z := by
      rw [hw, mul_div_assoc', div_eq_iff hdq0]
      ring
    rw [e, add_neg_cancel]
  have htay : Cubic22.qcub (a : C7) b d (z + w) = Cubic22.qcub (a : C7) b d z +
      Cubic22.dqcub (a : C7) b d z * w +
        w ^ 2 * ((3 * ((d : C7) * (d - 1)) * z - (b : C7) ^ 2 * (b + 2 * d - 1)) +
          (d : C7) * (d - 1) * w) := by
    unfold Cubic22.qcub Cubic22.dqcub
    ring
  have hsmall : ‖Cubic22.qcub (a : C7) b d (z + w)‖ ≤ ‖Cubic22.qcub (a : C7) b d z‖ ^ 2 := by
    rw [htay, hlin, zero_add, norm_mul, norm_pow, nw]
    refine mul_le_of_le_one_right (by positivity) ?_
    have n1 : ‖(1 : C7)‖ ≤ 1 := by simp
    have n2 : ‖(2 : C7)‖ ≤ 1 := by simpa using UCensus.nnat_le_one 2
    have n3 : ‖(3 : C7)‖ ≤ 1 := by simpa using UCensus.nnat_le_one 3
    have i1 : ‖(d : C7) - 1‖ ≤ 1 := nle_sub1 hd n1
    have i2 : ‖(d : C7) * (d - 1)‖ ≤ 1 := by
      rw [norm_mul]; exact mul_le_one₀ hd (norm_nonneg _) i1
    have i2d : ‖2 * (d : C7)‖ ≤ 1 := by
      rw [norm_mul]; exact mul_le_one₀ n2 (norm_nonneg _) hd
    have i3 : ‖(b : C7) + 2 * d - 1‖ ≤ 1 := nle_sub1 (nle_add1 hb i2d) n1
    have i4 : ‖3 * ((d : C7) * (d - 1)) * z‖ ≤ 1 := by
      rw [norm_mul, norm_mul]
      exact mul_le_one₀ (mul_le_one₀ n3 (norm_nonneg _) i2) (norm_nonneg _) hz
    have i5 : ‖(b : C7) ^ 2 * (b + 2 * d - 1)‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hb) (norm_nonneg _) i3
    have i6 : ‖(d : C7) * (d - 1) * w‖ ≤ 1 := by
      rw [norm_mul]; exact mul_le_one₀ i2 (norm_nonneg _) hw1
    exact nle_add1 (nle_sub1 i4 i5) i6
  -- some root is close
  by_contra hfar
  push_neg at hfar
  have hr0 : ∀ r ∈ s, Cubic22.qcub (a : C7) b d r = 0 := by
    intro r hr
    rw [hfac r]
    exact mul_eq_zero_of_right _ (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r, hr, sub_self r⟩))
  have hall : ∀ r ∈ s, ‖Cubic22.qcub (a : C7) b d z‖ < ‖z - r‖ := by
    intro r hr
    have h := hfar r (hr0 r hr)
    rwa [norm_sub_rev] at h
  have hkeep : ‖Cubic22.qcub (a : C7) b d (z + w)‖ = ‖Cubic22.qcub (a : C7) b d z‖ := by
    rw [hfac (z + w), hfac z, norm_mul, norm_mul, norm_mprod, norm_mprod]
    congr 1
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr => ?_)
    have hlt : ‖w‖ < ‖z - r‖ := by rw [nw]; exact hall r hr
    have e : z + w - r = (z - r) + w := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt), max_eq_left hlt.le]
  have hle : ‖Cubic22.qcub (a : C7) b d z‖ ≤ ‖Cubic22.qcub (a : C7) b d z‖ ^ 2 :=
    hkeep ▸ hsmall
  nlinarith

end NahmDR.Root14
