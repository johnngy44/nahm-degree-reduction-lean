import NahmDR.D24J3

/-!
# The decoupled degenerate cases `b = 0`, `a = 1` or `d = 1`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4, proof of Theorem 4.1, degenerate cases.

For `b = 0` and `a = 1` the first Nahm equation reads `1 - x = x`, so `X₀ = x/(1 - x) = 1`. The
line `X - 1` is irreducible, passes through the Nahm point, and does not divide `f_r`: at
`(1, -d)` the determinant vanishes and `f_r = R₁ = (5/24) d²(d - 1)² · 8 ≠ 0` (`R1_lineD`), since
`d ≠ 1` outside the fully degenerate case. The count (`bound_of_not_dvd`) gives
`[ℚ(x, y) : ℚ] ≤ 1·3 + 0·3 = 3`. The case `d = 1` is the same with `Y - 1` and `R1_lineA`.

* `irreducible_line0`, `irreducible_line1`: `X - c` and `Y - c` are irreducible in `ℚ[X, Y]`
  (degree `1` in one variable and `0` in the other; `D24Count` gives additivity of degrees).
* `decoupled_bound : DecoupledBound`.
-/

noncomputable section

namespace NahmDR.D24

open MvPolynomial

/-! ## Lines are irreducible -/

/-- A polynomial in `ℚ[X, Y]` of degree `0` in `X` and in `Y` is a constant. -/
theorem eq_C_of_degreeOf_eq_zero {q : MvPolynomial (Fin 2) ℚ} (h0 : degreeOf 0 q = 0)
    (h1 : degreeOf 1 q = 0) : q = MvPolynomial.C (q.coeff 0) := by
  ext m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · rw [← hm]
  · by_contra hne
    have hmem : m ∈ q.support := MvPolynomial.mem_support_iff.mpr hne
    have e0 := monomial_le_degreeOf 0 hmem
    have e1 := monomial_le_degreeOf 1 hmem
    rw [h0] at e0
    rw [h1] at e1
    apply hm
    refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    · simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega

/-- A nonzero polynomial in `ℚ[X, Y]` whose degrees in `X` and in `Y` add up to `1` is
irreducible. -/
theorem irreducible_of_degreeOf {p : MvPolynomial (Fin 2) ℚ} (hp : p ≠ 0)
    (hd : degreeOf 0 p + degreeOf 1 p = 1) : Irreducible p := by
  have hmul : ∀ u v : MvPolynomial (Fin 2) ℚ, u ≠ 0 → v ≠ 0 →
      degreeOf 0 (u * v) + degreeOf 1 (u * v) =
        (degreeOf 0 u + degreeOf 1 u) + (degreeOf 0 v + degreeOf 1 v) := by
    intro u v hu hv
    rw [degreeOf_zero_mul' hu hv, degreeOf_one_mul hu hv]
    ring
  have hconst : ∀ u : MvPolynomial (Fin 2) ℚ, u ≠ 0 → degreeOf 0 u + degreeOf 1 u = 0 →
      IsUnit u := by
    intro u hu h
    have e := eq_C_of_degreeOf_eq_zero (q := u) (by omega) (by omega)
    have hc : u.coeff 0 ≠ 0 := fun h0 => hu (by rw [e, h0, map_zero])
    rw [e]
    exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨q, hq⟩ := isUnit_iff_exists_inv.mp hu
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact zero_ne_one hq
    have h1 := hmul p q hp hq0
    have e0 : degreeOf (0 : Fin 2) (1 : MvPolynomial (Fin 2) ℚ) = 0 := by
      rw [← C_1, degreeOf_C]
    have e1 : degreeOf (1 : Fin 2) (1 : MvPolynomial (Fin 2) ℚ) = 0 := by
      rw [← C_1, degreeOf_C]
    rw [hq, hd, e0, e1] at h1
    omega
  · intro u v huv
    have hu : u ≠ 0 := by
      rintro rfl
      rw [zero_mul] at huv
      exact hp huv
    have hv : v ≠ 0 := by
      rintro rfl
      rw [mul_zero] at huv
      exact hp huv
    have h := hmul u v hu hv
    rw [← huv, hd] at h
    by_cases h0 : degreeOf 0 u + degreeOf 1 u = 0
    · exact Or.inl (hconst u hu h0)
    · exact Or.inr (hconst v hv (by omega))

theorem degreeOf_line0 (c : ℚ) :
    degreeOf 0 (X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) ℚ) = 1 ∧
      degreeOf 1 (X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) ℚ) = 0 := by
  have e00 : degreeOf (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℚ) = 1 := by
    rw [degreeOf_X, if_pos rfl]
  have e10 : degreeOf (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℚ) = 0 := by
    rw [degreeOf_X, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  have hmem : Finsupp.single (0 : Fin 2) (1 : ℕ) ∈
      (X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) ℚ).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
      MvPolynomial.coeff_C, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm, sub_zero]
    exact one_ne_zero
  have hge : 1 ≤ degreeOf 0 (X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) ℚ) := by
    simpa using monomial_le_degreeOf 0 hmem
  refine ⟨le_antisymm ?_ hge, Nat.le_zero.mp ?_⟩
  · exact (degreeOf_sub_le _ _ _).trans (max_le e00.le ((degreeOf_C _ _).le.trans (Nat.zero_le _)))
  · exact (degreeOf_sub_le _ _ _).trans (max_le e10.le (degreeOf_C _ _).le)

theorem degreeOf_line1 (c : ℚ) :
    degreeOf 0 (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℚ) = 0 ∧
      degreeOf 1 (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℚ) = 1 := by
  have e01 : degreeOf (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
    rw [degreeOf_X, if_neg (show (0 : Fin 2) ≠ 1 by decide)]
  have e11 : degreeOf (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) ℚ) = 1 := by
    rw [degreeOf_X, if_pos rfl]
  have hmem : Finsupp.single (1 : Fin 2) (1 : ℕ) ∈
      (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℚ).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
      MvPolynomial.coeff_C, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm, sub_zero]
    exact one_ne_zero
  have hge : 1 ≤ degreeOf 1 (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℚ) := by
    simpa using monomial_le_degreeOf 1 hmem
  refine ⟨Nat.le_zero.mp ?_, le_antisymm ?_ hge⟩
  · exact (degreeOf_sub_le _ _ _).trans (max_le e01.le (degreeOf_C _ _).le)
  · exact (degreeOf_sub_le _ _ _).trans (max_le e11.le ((degreeOf_C _ _).le.trans (Nat.zero_le _)))

theorem line_ne_zero (i : Fin 2) (c : ℚ) : (X i - MvPolynomial.C c : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
  intro h
  have e := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) h
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
    if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm, sub_zero, MvPolynomial.coeff_zero] at e
  exact one_ne_zero e

theorem irreducible_line0 (c : ℚ) :
    Irreducible (X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) ℚ) := by
  obtain ⟨h0, h1⟩ := degreeOf_line0 c
  exact irreducible_of_degreeOf (line_ne_zero 0 c) (by rw [h0, h1])

theorem irreducible_line1 (c : ℚ) :
    Irreducible (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℚ) := by
  obtain ⟨h0, h1⟩ := degreeOf_line1 c
  exact irreducible_of_degreeOf (line_ne_zero 1 c) (by rw [h0, h1])

/-! ## The decoupled cases -/

/-- **The decoupled degenerate cases** `b = 0`, `a = 1` or `d = 1`: `[ℚ(x, y) : ℚ] ≤ 3`. -/
theorem decoupled_bound : DecoupledBound := by
  unfold DecoupledBound
  intro a b d B C r x y G hyp hdec
  unfold CaseHyp at hyp
  obtain ⟨ha, hΔ, hdeg, hx, hy, hN1, hN2, h1, -, -, -, -, -, -⟩ := hyp
  obtain ⟨rfl, had⟩ := hdec
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  have hD :=
    (hessDet_pos ha hΔ (div_pos hx.1 (sub_pos.mpr hx.2)) (div_pos hy.1 (sub_pos.mpr hy.2))).ne'
  have hfP := aeval_fr_eq_zero hD h1
  unfold Bound24
  rcases had with rfl | rfl
  · -- `a = 1`: the Nahm point lies on the line `X = 1`
    have hd : 0 < d := by linarith
    have hd1 : d ≠ 1 := fun h => hdeg ⟨rfl, rfl, h⟩
    simp only [Rat.cast_zero, Rat.cast_one, Real.rpow_zero, Real.rpow_one, mul_one] at hN1
    have hX : x / (1 - x) = 1 := by
      rw [div_eq_one_iff_eq hx1]
      linarith
    have hGP : aeval ![x / (1 - x), y / (1 - y)]
        (X 0 - MvPolynomial.C 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
      simp only [map_sub, aeval_X, Matrix.cons_val_zero, hX, map_one, sub_self]
    have hnd : ¬ (X 0 - MvPolynomial.C 1 : MvPolynomial (Fin 2) ℚ) ∣ fr 1 0 d B C r := by
      rintro ⟨h, hh⟩
      have e := congrArg (aeval (![1, -d] : Fin 2 → ℚ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ) hh
      rw [aeval_fr_rat, R1_lineD, map_mul, map_sub, aeval_X, aeval_C, Matrix.cons_val_zero,
        Algebra.algebraMap_self_apply] at e
      have e2 : d ^ 2 * (d - 1) ^ 2 = 0 := by linear_combination (3 / 5) * e
      rcases mul_eq_zero.mp e2 with h2 | h2
      · exact hd.ne' ((pow_eq_zero_iff two_ne_zero).mp h2)
      · exact hd1 (by linarith [(pow_eq_zero_iff two_ne_zero).mp h2])
    obtain ⟨hfin, hdim⟩ := bound_of_not_dvd hx1 hy1 (irreducible_line0 1) hnd hGP hfP
    refine ⟨hfin, hdim.trans ?_⟩
    obtain ⟨-, hf1⟩ := deg_fr 1 0 d B C r
    obtain ⟨hl0, hl1⟩ := degreeOf_line0 (1 : ℚ)
    rw [hl0, hl1]
    omega
  · -- `d = 1`: the Nahm point lies on the line `Y = 1`
    have ha1 : a ≠ 1 := fun h => hdeg ⟨rfl, h, rfl⟩
    simp only [Rat.cast_zero, Rat.cast_one, Real.rpow_zero, Real.rpow_one, one_mul] at hN2
    have hY : y / (1 - y) = 1 := by
      rw [div_eq_one_iff_eq hy1]
      linarith
    have hGP : aeval ![x / (1 - x), y / (1 - y)]
        (X 1 - MvPolynomial.C 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
      simp only [map_sub, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, hY, map_one,
        sub_self]
    have hnd : ¬ (X 1 - MvPolynomial.C 1 : MvPolynomial (Fin 2) ℚ) ∣ fr a 0 1 B C r := by
      rintro ⟨h, hh⟩
      have e := congrArg (aeval (![-a, 1] : Fin 2 → ℚ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ) hh
      rw [aeval_fr_rat, R1_lineA, map_mul, map_sub, aeval_X, aeval_C, Matrix.cons_val_one,
        Matrix.cons_val_zero, Algebra.algebraMap_self_apply] at e
      have e2 : a ^ 2 * (a - 1) ^ 2 = 0 := by linear_combination (3 / 5) * e
      rcases mul_eq_zero.mp e2 with h2 | h2
      · exact ha.ne' ((pow_eq_zero_iff two_ne_zero).mp h2)
      · exact ha1 (by linarith [(pow_eq_zero_iff two_ne_zero).mp h2])
    obtain ⟨hfin, hdim⟩ := bound_of_not_dvd hx1 hy1 (irreducible_line1 1) hnd hGP hfP
    refine ⟨hfin, hdim.trans ?_⟩
    obtain ⟨hf0, -⟩ := deg_fr a 0 1 B C r
    obtain ⟨hl0, hl1⟩ := degreeOf_line1 (1 : ℚ)
    rw [hl0, hl1]
    omega

end NahmDR.D24
