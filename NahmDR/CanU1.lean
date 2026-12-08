import NahmDR.Iface22Pt
import NahmDR.Bdry22
import NahmDR.Con23

/-!
# Canonical shift poles: no nonsoft determinant place (Sections 11.18–11.19)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.18:
at a simple admissible root of the cubic, every determinant point that is not soft is excluded,
in the whole range `0 < v(D)`. Section 22 (four global units) excludes the nonsoft points with
`v(D) < k` and `v(D) > k` and leaves at most one on the interface `v(D) = k`; the canonical rows
have only two global units and need the interface as well.

The weighted identities `h^{3j} Ψⱼ = Cⱼ(L, T, W) + Eⱼ` of `Wt22.lean` give it directly. On the
interface `‖L‖ = 1`. If the point is cubic (`T` small) then `L³T` would dominate `C₂` unless
`‖T‖ ≤ ‖D‖`, and then `L⁴W` dominates `C₃` (`iface_cubic_none`); if it is not cubic, `C₂` and
`C₃` have no common unit root modulo `7` (`Con23.unit_abs`). This replaces the paper's Hensel
argument against the exact branch `(h₀, 0)`, as `Iface22.shallow_abs` does below the interface.

* `iface_cubic_none`: the abstract interface argument;
* `nonsoft_shallow_none`: no nonsoft point with `0 < v(D) ≤ k`, at a point where `q(h)` small
  forces `q'(h)` a unit (`Iface22.shallow_chart` with this hypothesis in place of the
  discriminant, and the interface included);
* `nonsoft_none`: no nonsoft point with `v(D) > 0` at all (with `Bdry22.deep_chart7` for
  `v(D) > k`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.Wt22 NahmDR.Deep22 NahmDR.Iface22

open NahmDR.Cubic22 (qcub dqcub discQ)

namespace NahmDR.CanU

/-- `C₂`: apart from `L³T`, every term contains `W` or `T²`. -/
def chkS2W : Bool :=
  (cTab 2).all fun t => isL31 t || decide (1 ≤ t.2.2.2) || decide (2 ≤ t.2.2.1)

theorem chkS2W_ok : chkS2W = true := by decide

theorem tab_S2W {t : ℚ × ℕ × ℕ × ℕ} (ht : t ∈ cTab 2) (hl : isL31 t = false) :
    1 ≤ t.2.2.2 ∨ 2 ≤ t.2.2.1 := by
  have h : (isL31 t || decide (1 ≤ t.2.2.2) || decide (2 ≤ t.2.2.1)) = true :=
    List.all_eq_true.mp chkS2W_ok t ht
  rw [hl, Bool.false_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl (of_decide_eq_true h)
  · exact Or.inr (of_decide_eq_true h)

/-- **No cubic nonsoft point on the interface.** `‖L‖ = 1`, `‖T‖ < 1`, `‖W‖ = δ < 1` (the
point is cubic, `q'(h)` a unit), and the errors of the weighted identities. -/
theorem iface_cubic_none {L T W E2 E3 : C7} {δ : ℝ} (h2 : cVal 2 L T W + E2 = 0)
    (h3 : cVal 3 L T W + E3 = 0) (uL : ‖L‖ = 1) (hT1 : ‖T‖ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hWδ : ‖W‖ = δ) (b2 : ‖E2‖ ≤ δ) (b3 : ‖T‖ ≤ δ → ‖E3‖ ≤ δ ^ 2) : False := by
  have hT0 : 0 ≤ ‖T‖ := norm_nonneg _
  -- `‖T‖ ≤ δ`: otherwise `L³T` dominates in `C₂`
  have hTδ : ‖T‖ ≤ δ := by
    by_contra hcon
    have hlt : δ < ‖T‖ := not_le.mp hcon
    have hTpos : 0 < ‖T‖ := lt_trans hδ0 hlt
    have hM : max (‖T‖ ^ 2) δ < ‖T‖ := by
      refine max_lt ?_ hlt
      have e : ‖T‖ ^ 2 = ‖T‖ * ‖T‖ := by ring
      rw [e]
      exact mul_lt_of_lt_one_right hTpos hT1
    have hrest : ‖cVal 2 L T W - L ^ 3 * T‖ ≤ max (‖T‖ ^ 2) δ := by
      rw [← lead31 L T W]
      refine cVal_dom 2 isL31 L T W (le_trans hδ0.le (le_max_right _ _)) fun t ht hl => ?_
      refine le_trans (norm_tmv_le L T W (tab_int (j := 2) (by decide) ht)) ?_
      rw [uL, one_pow, one_mul]
      rcases tab_S2W ht hl with hw | hk
      · -- a factor `W`
        have h1 : ‖T‖ ^ t.2.2.1 ≤ 1 := pow_le_one₀ hT0 hT1.le
        have h2 : ‖W‖ ^ t.2.2.2 ≤ δ := by
          rw [hWδ]
          obtain ⟨n, hn⟩ : ∃ n, t.2.2.2 = n + 1 := ⟨t.2.2.2 - 1, by omega⟩
          rw [hn, pow_succ]
          exact mul_le_of_le_one_left hδ0.le (pow_le_one₀ hδ0.le hδ1.le)
        calc ‖T‖ ^ t.2.2.1 * ‖W‖ ^ t.2.2.2 ≤ 1 * δ :=
              mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) zero_le_one
          _ = δ := one_mul δ
          _ ≤ max (‖T‖ ^ 2) δ := le_max_right _ _
      · -- a factor `T²`
        have h1 : ‖T‖ ^ t.2.2.1 ≤ ‖T‖ ^ 2 := pow_le_pow_of_le_one hT0 hT1.le hk
        have h2 : ‖W‖ ^ t.2.2.2 ≤ 1 := by
          rw [hWδ]
          exact pow_le_one₀ hδ0.le hδ1.le
        calc ‖T‖ ^ t.2.2.1 * ‖W‖ ^ t.2.2.2 ≤ ‖T‖ ^ 2 * 1 :=
              mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) (pow_nonneg hT0 _)
          _ = ‖T‖ ^ 2 := mul_one _
          _ ≤ max (‖T‖ ^ 2) δ := le_max_left _ _
    have hlead : ‖L ^ 3 * T‖ = ‖T‖ := by rw [norm_mul, norm_pow, uL, one_pow, one_mul]
    have e : L ^ 3 * T + ((cVal 2 L T W - L ^ 3 * T) + E2) = 0 := by linear_combination h2
    refine no_dom e ?_
    rw [hlead]
    exact nlt_add (lt_of_le_of_lt hrest hM) (lt_of_le_of_lt b2 hlt)
  -- `L⁴W` dominates in `C₃`
  have hrest : ‖cVal 3 L T W - L ^ 4 * W‖ ≤ ‖L‖ ^ 4 * δ ^ 2 := by
    rw [← lead41 L T W]
    refine cVal_dom 3 isL41 L T W (by positivity) fun t ht hl => ?_
    obtain ⟨c1, c2⟩ := tab_S3 ht hl
    exact le_trans (norm_tmv_le L T W (tab_int (j := 3) (by decide) ht))
      (mono_bound (le_of_eq uL.symm) hT0 hTδ (norm_nonneg _) (le_of_eq hWδ) hδ1.le c1 c2)
  rw [uL, one_pow, one_mul] at hrest
  have hlead : ‖L ^ 4 * W‖ = δ := by rw [norm_mul, norm_pow, uL, one_pow, one_mul, hWδ]
  have s1 : δ ^ 2 < δ := by
    have e : δ ^ 2 = δ * δ := by ring
    rw [e]
    exact mul_lt_of_lt_one_right hδ0 hδ1
  have e : L ^ 4 * W + ((cVal 3 L T W - L ^ 4 * W) + E3) = 0 := by linear_combination h3
  refine no_dom e ?_
  rw [hlead]
  exact nlt_add (lt_of_le_of_lt hrest s1) (lt_of_le_of_lt (b3 hTδ) s1)

variable {a b d B C θ r X Y : C7} {β : ℝ}

set_option maxHeartbeats 1000000 in
/-- **No nonsoft point with `0 < v(D) ≤ k`** (Section 11.18, the whole range up to the
interface). The point has `b`, `X`, `1 + X`, `h = a + X` units, `Y` integral, `D` small and
nonzero, `S = b(θB) − h(θC)` a unit, `1 ≤ ‖D‖ β`, and `q(h)` small forces `q'(h)` a unit. -/
theorem nonsoft_shallow_none (ia : ‖a‖ ≤ 1) (ub : ‖b‖ = 1) (id : ‖d‖ ≤ 1) (uh : ‖a + X‖ = 1)
    (uX : ‖X‖ = 1) (uX1 : ‖1 + X‖ = 1) (iY : ‖Y‖ ≤ 1) (hD0 : hessDet a b d X Y ≠ 0)
    (sD : ‖hessDet a b d X Y‖ < 1) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β)
    (hS : ‖b * (θ * B) - (a + X) * (θ * C)‖ = 1) (hsh : 1 ≤ ‖hessDet a b d X Y‖ * β)
    (hreg : ‖qof a b d X Y‖ < 1 → ‖dqW b (a + X) X (Y0of a b d X Y)‖ = 1)
    (hP : ∀ j ∈ [2, 3], Psi a b d B C X Y j = 0) : False := by
  have hh : a + X ≠ 0 := ne_of_unit uh
  have ib : ‖b‖ ≤ 1 := le_of_eq ub
  have ih : ‖a + X‖ ≤ 1 := le_of_eq uh
  have iX : ‖X‖ ≤ 1 := le_of_eq uX
  obtain ⟨ihi, iY0, iq, nT, nL, iU, iV, nW, idq⟩ :=
    ns_facts (d := d) (B := B) (C := C) ub uh uX uX1 iY sD hθ hB hC hS
  have hDpos : 0 < ‖hessDet a b d X Y‖ := norm_pos_iff.mpr hD0
  have hR : 1 ≤ ‖Lof a b d B C X Y‖ := by
    rw [nL]
    exact hsh
  have mem : ∀ j ∈ [2, 3], j ∈ [1, 2, 3, 4] := by
    intro j hj
    have hc : j = 2 ∨ j = 3 := by simpa using hj
    rcases hc with h | h <;> simp [h]
  have eqn : ∀ j ∈ [2, 3], cVal j (Lof a b d B C X Y) (Tof a b d X Y) (Wof a b d X Y) +
      eval (ptOf a b d B C X Y) (errN j) = 0 := by
    intro j hj
    have h := weighted_pt (B := B) (C := C) hh hD0 (mem j hj)
    rw [hP j hj, mul_zero] at h
    exact h.symm
  have err : ∀ j ∈ [2, 3], ∀ M : ℝ,
      (∀ n1 n2 n3 : ℕ, n2 ≤ j + 1 → 1 ≤ n3 → 2 * j + 1 ≤ n1 + n2 + 2 * n3 →
        ‖qof a b d X Y‖ ^ n1 * ‖Lof a b d B C X Y‖ ^ n2 * ‖hessDet a b d X Y‖ ^ n3 ≤ M) →
      ‖eval (ptOf a b d B C X Y) (errN j)‖ ≤ M := by
    intro j hj M hM
    exact Wt22.err_le (wtChk_ok (mem j hj)) ih ihi iq ib iX iY0 sD.le iU iV hM
  have b2 : ‖eval (ptOf a b d B C X Y) (errN 2)‖ ≤
      ‖Lof a b d B C X Y‖ ^ 3 * ‖hessDet a b d X Y‖ :=
    err 2 (by decide) _ fun n1 n2 n3 h2 h3 _ =>
      prof_one (norm_nonneg _) iq hR (norm_nonneg _) sD.le (by omega) h3
  have b3 : ‖eval (ptOf a b d B C X Y) (errN 3)‖ ≤
      ‖Lof a b d B C X Y‖ ^ 4 * ‖hessDet a b d X Y‖ :=
    err 3 (by decide) _ fun n1 n2 n3 h2 h3 _ =>
      prof_one (norm_nonneg _) iq hR (norm_nonneg _) sD.le (by omega) h3
  have b3' : ‖Tof a b d X Y‖ ≤ ‖hessDet a b d X Y‖ →
      ‖eval (ptOf a b d B C X Y) (errN 3)‖ ≤
        ‖Lof a b d B C X Y‖ ^ 4 * ‖hessDet a b d X Y‖ ^ 2 := by
    intro hT
    rw [nT] at hT
    exact err 3 (by decide) _ fun n1 n2 n3 h2 h3 hw =>
      prof_two (norm_nonneg _) hT hR sD.le (by omega) (by omega)
  rcases lt_or_eq_of_le hsh with hlt | heq
  · -- below the interface: `Iface22.shallow_abs`
    have hR' : 1 < ‖Lof a b d B C X Y‖ := by
      rw [nL]
      exact hlt
    refine shallow_abs (δ := ‖hessDet a b d X Y‖) (eqn 2 (by decide)) (eqn 3 (by decide)) hR' ?_
      hDpos sD ?_ ?_ b2 b3'
    · rw [nT]
      exact iq
    · rw [nW]
      exact mul_le_of_le_one_left (norm_nonneg _) idq
    · intro hT
      rw [nT] at hT
      rw [nW, hreg hT, one_mul]
  · -- the interface
    have uL : ‖Lof a b d B C X Y‖ = 1 := by
      rw [nL]
      exact heq.symm
    rw [uL, one_pow, one_mul] at b2 b3 b3'
    by_cases hT : ‖Tof a b d X Y‖ < 1
    · -- a cubic point
      have hq : ‖qof a b d X Y‖ < 1 := by
        rw [← nT]
        exact hT
      refine iface_cubic_none (eqn 2 (by decide)) (eqn 3 (by decide)) uL hT hDpos sD ?_ b2 b3'
      rw [nW, hreg hq, one_mul]
    · -- not cubic: `C₂` and `C₃` have no common unit root
      have uT : ‖Tof a b d X Y‖ = 1 := by
        refine le_antisymm ?_ (not_lt.mp hT)
        rw [nT]
        exact iq
      refine Con23.unit_abs (eqn 2 (by decide)) (eqn 3 (by decide)) uL uT ?_
        (lt_of_le_of_lt b2 sD) (lt_of_le_of_lt b3 sD)
      rw [nW]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) idq) sD

/-- **No nonsoft point with a small determinant** (Sections 11.18–11.19): at a point where
`q(h)` small forces `q'(h)` a unit, `Ψ₂ = Ψ₃ = Ψ₄ = 0` exclude every nonsoft place with
`0 < v(D)`: `nonsoft_shallow_none` up to the interface, `Bdry22.deep_chart7` beyond it. -/
theorem nonsoft_none (ia : ‖a‖ ≤ 1) (ub : ‖b‖ = 1) (id : ‖d‖ ≤ 1) (uh : ‖a + X‖ = 1)
    (uX : ‖X‖ = 1) (uX1 : ‖1 + X‖ = 1) (iY : ‖Y‖ ≤ 1) (hD0 : hessDet a b d X Y ≠ 0)
    (sD : ‖hessDet a b d X Y‖ < 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β)
    (hC : ‖C‖ ≤ β) (hS : ‖b * (θ * B) - (a + X) * (θ * C)‖ = 1)
    (hreg : ‖qof a b d X Y‖ < 1 → ‖dqW b (a + X) X (Y0of a b d X Y)‖ = 1)
    (hP : ∀ j ∈ [2, 3, 4], Psi a b d B C X Y j = 0) : False := by
  rcases le_or_lt 1 (‖hessDet a b d X Y‖ * β) with hsh | hdeep
  · refine nonsoft_shallow_none ia ub id uh uX uX1 iY hD0 sD hθ hB hC hS hsh hreg ?_
    intro j hj
    have hc : j = 2 ∨ j = 3 := by simpa using hj
    rcases hc with h | h
    · exact hP j (by simp [h])
    · exact hP j (by simp [h])
  · exact Bdry22.deep_chart7 ub uh uX uX1 iY hD0 hβ hθ hB hC hS hdeep hreg hP

end NahmDR.CanU
