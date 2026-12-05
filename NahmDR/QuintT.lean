import NahmDR.QuintTDefs

/-!
# Family T: `[K : ℚ] ≤ 4` in every chart

Row E1a.T of Table 6 (Section 7 of the paper). We use the quintic `F_T` of Section 7.1 as the
minimal polynomial: if `[K : ℚ] = 5`, then `μ = F_T / c₅` (`quint_setup`), where `μ ∈ ℤ[X]` is the
minimal polynomial of the algebraic integer `X` (`X^{N-M} (1 + X)^M = 1`). Write
`μ = H + ψ W_l` (`QuintTDefs`). There are three charts.

* **Matrix pole** (`7 ∣ den h`, `caseII`): two identities between the coefficients of `F_T` in
  `Y = 1 + X` (`idI`, `idII`) give `X₂ (4h - 1) = h (h - 4) X₁` with `X₁ = h⁴ + O(h²)`,
  `X₂ = O(h⁴)` (integer coefficients); comparing `7`-adic norms gives `‖h‖ ≤ 1`.
* **Integral chart** (`h, B, C` `7`-integral, `caseZero`): outside the eleven classes of
  `FamilyT.famTExc` this is `FamilyT.famT_int_depth0`; on them, either `1 - 12 r ≡ 0` and then
  `W̄ = 0`, impossible (`case0_wnz`), or `μ̄ = H̄ + ψ̄ W̄` with `ψ = 1/(1 - 12 r)` integral, which
  is incompatible with `Q̄₂, Q̄₃, Q̄₄` (`case0_table`).
* **Shift pole** (`h` integral, `B` or `C` not, `caseI`): scale `B̂ = 7^k B`, `Ĉ = 7^k C` with `k`
  least such that both are integral; then `(B̂̄, Ĉ̄) ≠ 0`, `ψ = 1/((1 - 12 r) 7^{2k})` is integral
  (the coefficient of `X⁴` gives `6 (B̂² + Ĉ²) - 7^{2k}`, a unit), and `μ̄ = H̄ + ψ̄ W̄₀` is
  incompatible with the top forms in `B, C` of `Q₂, Q₃, Q₄` (`top_dvd`) or has a triple root,
  which `X^k (X + 1)^M - 1` does not have modulo seven when `7 ∤ N` (`no_triple`).

Together: `famT_finrank_le_four`.
-/

set_option linter.unusedSectionVars false

namespace NahmDR

namespace QuintT

open Polynomial FPoly Residue7 QPoly FamilyT

/-! ## Seven-adic helpers -/

theorem norm_natQ_le_one (n : ℕ) : ‖((n : ℚ) : ℚ_[7])‖ ≤ 1 := by
  have := Padic.norm_int_le_one (p := 7) (n : ℤ)
  simpa using this

theorem num_dvd_of_norm_lt {q : ℚ} (h : ‖(q : ℚ_[7])‖ < 1) : ((7 : ℕ) : ℤ) ∣ q.num := by
  have hnum : ((q.num : ℤ) : ℚ_[7]) = (q : ℚ_[7]) * ((q.den : ℚ) : ℚ_[7]) := by
    rw [← Rat.cast_mul, Rat.mul_den_eq_num, Rat.cast_intCast]
  have hlt : ‖((q.num : ℤ) : ℚ_[7])‖ < 1 := by
    rw [hnum, norm_mul]
    calc ‖(q : ℚ_[7])‖ * ‖((q.den : ℚ) : ℚ_[7])‖ ≤ ‖(q : ℚ_[7])‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_natQ_le_one _) (norm_nonneg _)
      _ < 1 := by rwa [mul_one]
  exact Padic.norm_intCast_lt_one_iff.mp hlt

theorem not_dvd_den_of_norm {q : ℚ} (h : ‖(q : ℚ_[7])‖ ≤ 1) : ¬ 7 ∣ q.den := by
  intro h7
  have hden : ‖((q.den : ℚ) : ℚ_[7])‖ < 1 := by
    rw [Rat.cast_natCast]
    exact Padic.norm_natCast_lt_one_iff.mpr h7
  have hnum : ((q.num : ℤ) : ℚ_[7]) = (q : ℚ_[7]) * ((q.den : ℚ) : ℚ_[7]) := by
    rw [← Rat.cast_mul, Rat.mul_den_eq_num, Rat.cast_intCast]
  have hlt : ‖((q.num : ℤ) : ℚ_[7])‖ < 1 := by
    rw [hnum, norm_mul]
    calc ‖(q : ℚ_[7])‖ * ‖((q.den : ℚ) : ℚ_[7])‖ ≤ 1 * ‖((q.den : ℚ) : ℚ_[7])‖ :=
          mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ < 1 := by rwa [one_mul]
  have h7n : ((7 : ℕ) : ℤ) ∣ q.num := Padic.norm_intCast_lt_one_iff.mp hlt
  have h1 : 7 ∣ q.num.natAbs := Int.ofNat_dvd_left.mp h7n
  have hg : 7 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h1 h7
  rw [Nat.Coprime.gcd_eq_one q.reduced] at hg
  exact absurd hg (by norm_num)

theorem one_lt_norm_of_dvd_den {q : ℚ} (h : 7 ∣ q.den) : 1 < ‖(q : ℚ_[7])‖ :=
  lt_of_not_le fun hle => not_dvd_den_of_norm hle h

theorem red_eq_zero_of_norm_lt {q : ℚ} (h : ‖(q : ℚ_[7])‖ < 1) : red q = 0 := by
  unfold red
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd q.num 7).mpr (num_dvd_of_norm_lt h), zero_mul]

theorem res7_eq_zero_iff (s : S7) : res7 s = 0 ↔ ‖((s : ℚ) : ℚ_[7])‖ < 1 := by
  show PadicInt.toZMod (toZ7 s) = 0 ↔ _
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits] <;> rfl

theorem norm_S7 (s : S7) : ‖((s : ℚ) : ℚ_[7])‖ ≤ 1 := mem_S7.mp s.2

/-- `norm_S7` for `S7.subtype` (avoids unfolding `S7.subtype` during unification). -/
theorem norm_subtype7 (s : S7) : ‖((S7.subtype s : ℚ) : ℚ_[7])‖ ≤ 1 := norm_S7 s

theorem norm_eq_one_of_res7 {s : S7} (h : res7 s ≠ 0) : ‖((s : ℚ) : ℚ_[7])‖ = 1 :=
  le_antisymm (norm_S7 s) (not_lt.mp fun hlt => h ((res7_eq_zero_iff s).mpr hlt))

theorem norm_lt_of_red {q : ℚ} (h7 : ¬ 7 ∣ q.den) (h : red q = 0) : ‖(q : ℚ_[7])‖ < 1 := by
  have := (res7_eq_zero_iff ⟨q, mem_S7_of_den h7⟩).mp (by rw [res7_mk q _ h7]; exact h)
  simpa using this

theorem norm_seven : ‖(7 : ℚ_[7])‖ = 7⁻¹ := by
  have := Padic.norm_p (p := 7)
  simpa using this

theorem norm_le_seventh {x : ℚ_[7]} (h : ‖x‖ < 1) : ‖x‖ ≤ 7⁻¹ := by
  have h' : ‖x‖ < ((7 : ℕ) : ℝ) ^ (0 : ℤ) := by
    rw [zpow_zero]
    exact h
  have h2 := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one x 0).mp h'
  rw [zero_sub, zpow_neg_one, Nat.cast_ofNat] at h2
  exact h2

theorem norm_sevenpow_lt {k : ℕ} (hk : 1 ≤ k) : ‖(((7 : ℚ) ^ k : ℚ) : ℚ_[7])‖ < 1 := by
  rw [Rat.cast_pow, Rat.cast_ofNat, norm_pow, norm_seven]
  calc (7⁻¹ : ℝ) ^ k ≤ (7⁻¹ : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    _ < 1 := by norm_num

theorem den_sevenpow (n : ℕ) : ¬ 7 ∣ ((7 : ℚ) ^ n).den := by
  apply not_dvd_den_of_norm
  rw [Rat.cast_pow, Rat.cast_ofNat, norm_pow, norm_seven]
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem intQ_mul {c c' : ℚ} (h : ¬ 7 ∣ c.den) (h' : ¬ 7 ∣ c'.den) : ¬ 7 ∣ (c * c').den := by
  intro h7
  have hd : (c * c').den ∣ c.den * c'.den := Rat.mul_den_dvd c c'
  rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 7)).mp (h7.trans hd) with h1 | h1
  · exact h h1
  · exact h' h1

theorem nadd_le {x y : ℚ_[7]} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) : ‖x + y‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem nadd_eq_left {x y : ℚ_[7]} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

/-! ## The triple root -/

/-- `X^k (X + 1)^M - 1` has no triple root over `𝔽₇` when `7 ∤ k + M`. -/
theorem no_triple {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hN : ((k + M : ℕ) : ZMod 7) ≠ 0)
    {μ : (ZMod 7)[X]} (hμ : μ ∣ X ^ k * (X + 1) ^ M - 1) {c : ZMod 7}
    (h3 : (X - C c) ^ 3 ∣ μ) : False := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hdf : (X - C c) ^ 3 ∣ (X ^ (k' + 1) * (X + 1) ^ (M' + 1) - 1 : (ZMod 7)[X]) :=
    h3.trans hμ
  have hroot : c ^ (k' + 1) * (c + 1) ^ (M' + 1) = 1 := by
    have h1 : X - C c ∣ (X ^ (k' + 1) * (X + 1) ^ (M' + 1) - 1 : (ZMod 7)[X]) :=
      (dvd_pow_self _ (by norm_num)).trans hdf
    have h2 := (Polynomial.dvd_iff_isRoot).mp h1
    simpa [Polynomial.IsRoot, sub_eq_zero] using h2
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hroot
  have hc1 : c + 1 ≠ 0 := by
    intro h0
    rw [h0] at hroot
    simp at hroot
  have hd2 : (X - C c) ^ 2 ∣
      derivative (X ^ (k' + 1) * (X + 1) ^ (M' + 1) - 1 : (ZMod 7)[X]) :=
    pow_sub_one_dvd_derivative_of_pow_dvd hdf
  have hder : derivative (X ^ (k' + 1) * (X + 1) ^ (M' + 1) - 1 : (ZMod 7)[X]) =
      X ^ k' * (X + 1) ^ M' *
        (C ((k' + 1 + (M' + 1) : ℕ) : ZMod 7) * X + C ((k' + 1 : ℕ) : ZMod 7)) := by
    simp only [derivative_sub, derivative_one, sub_zero, derivative_mul, derivative_X_pow,
      derivative_pow, derivative_add, derivative_X, add_zero, mul_one, Nat.add_sub_cancel,
      map_natCast]
    push_cast
    ring
  rw [hder] at hd2
  have c1 : IsCoprime (X - C c) (X : (ZMod 7)[X]) := by
    refine ⟨-C c⁻¹, C c⁻¹, ?_⟩
    have e : C c⁻¹ * C c = (1 : (ZMod 7)[X]) := by rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
    linear_combination e
  have c2 : IsCoprime (X - C c) (X + 1 : (ZMod 7)[X]) := by
    refine ⟨-C (c + 1)⁻¹, C (c + 1)⁻¹, ?_⟩
    have e : C (c + 1)⁻¹ * (C c + 1) = (1 : (ZMod 7)[X]) := by
      rw [← C_1, ← C_add, ← C_mul, inv_mul_cancel₀ hc1]
    linear_combination e
  have hcop : IsCoprime ((X - C c) ^ 2) (X ^ k' * (X + 1) ^ M' : (ZMod 7)[X]) :=
    (c1.pow_right.mul_right c2.pow_right).pow_left
  have hdl := hcop.dvd_of_dvd_mul_left hd2
  have hL0 : (C ((k' + 1 + (M' + 1) : ℕ) : ZMod 7) * X + C ((k' + 1 : ℕ) : ZMod 7) :
      (ZMod 7)[X]) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p => Polynomial.coeff p 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_zero] at h1
    rw [Polynomial.coeff_C, if_neg Nat.one_ne_zero, add_zero] at h1
    exact hN h1
  have hdeg := Polynomial.natDegree_le_of_dvd hdl hL0
  have h2 : ((X - C c) ^ 2 : (ZMod 7)[X]).natDegree = 2 := by
    compute_degree!
  have h1 : (C ((k' + 1 + (M' + 1) : ℕ) : ZMod 7) * X + C ((k' + 1 : ℕ) : ZMod 7) :
      (ZMod 7)[X]).natDegree ≤ 1 := by
    compute_degree
  omega

/-! ## The minimal polynomial is `F_T / c₅` -/

theorem quint_setup (h B C r : ℚ) {Xv : ℝ} (hint : IsIntegral ℤ Xv)
    (hroot : Polynomial.aeval Xv (FamilyOne.FTpoly h B C r) = 0)
    (h5 : 5 ≤ (minpoly ℤ Xv).natDegree) :
    (minpoly ℤ Xv).natDegree = 5 ∧ FamilyOne.cT5 h B C r ≠ 0 ∧
      ∀ i ≤ 5, cTf h B C r i = FamilyOne.cT5 h B C r * ((minpoly ℤ Xv).coeff i : ℚ) := by
  have hmon : (minpoly ℤ Xv).Monic := minpoly.monic hint
  have hmin : minpoly ℚ Xv = (minpoly ℤ Xv).map (Int.castRingHom ℚ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, algebraMap_int_eq]
  have hdvd : (minpoly ℤ Xv).map (Int.castRingHom ℚ) ∣ FamilyOne.FTpoly h B C r := by
    rw [← hmin]
    exact minpoly.dvd ℚ Xv hroot
  have hne := FamilyOne.FTpoly_ne_zero h B C r
  have hdegF := FamilyOne.FTpoly_natDegree_le h B C r
  have hmon' : ((minpoly ℤ Xv).map (Int.castRingHom ℚ)).Monic := hmon.map _
  have hdegm : ((minpoly ℤ Xv).map (Int.castRingHom ℚ)).natDegree =
      (minpoly ℤ Xv).natDegree := hmon.natDegree_map _
  have hle := Polynomial.natDegree_le_of_dvd hdvd hne
  have hm5 : (minpoly ℤ Xv).natDegree = 5 := by omega
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hne hq
  have hdq : (FamilyOne.FTpoly h B C r).natDegree = 5 + q.natDegree := by
    rw [hq, hmon'.natDegree_mul' hq0, hdegm, hm5]
  have hqd : q.natDegree = 0 := by omega
  have hqC : q = Polynomial.C (q.coeff 0) := eq_C_of_natDegree_eq_zero hqd
  rw [hqC] at hq
  have hcoef : ∀ i, (FamilyOne.FTpoly h B C r).coeff i =
      ((minpoly ℤ Xv).coeff i : ℚ) * q.coeff 0 := by
    intro i
    rw [hq, coeff_mul_C, coeff_map, eq_intCast]
  have hm5c : (minpoly ℤ Xv).coeff 5 = 1 := by
    have := hmon.leadingCoeff
    rwa [Polynomial.leadingCoeff, hm5] at this
  have hq5 : q.coeff 0 = FamilyOne.cT5 h B C r := by
    have := hcoef 5
    rw [FTpoly_coeff h B C r (i := 5) (by norm_num), hm5c, Int.cast_one, one_mul] at this
    simp only [cTf] at this
    exact this.symm
  refine ⟨hm5, ?_, ?_⟩
  · intro h0
    apply hne
    rw [hq, hq5, h0, C_0, mul_zero]
  · intro i hi
    rw [← FTpoly_coeff h B C r hi, hcoef i, hq5, mul_comm]

/-! ## The reduction of `μ` -/

theorem mu_eq_quintL {Xv : ℝ} (hm5 : (minpoly ℤ Xv).natDegree = 5) (hS BS CS lS ψS : S7)
    (hrel : ∀ n ≤ 5, ((minpoly ℤ Xv).coeff n : ℚ) =
      Hf (hS : ℚ) n + (ψS : ℚ) * Wf (hS : ℚ) (BS : ℚ) (CS : ℚ) (lS : ℚ) n) :
    (minpoly ℤ Xv).map (Int.castRingHom (ZMod 7)) =
      toPoly (quintL (res7 hS) (res7 BS) (res7 CS) (res7 lS) (res7 ψS)) := by
  apply Polynomial.ext
  intro n
  by_cases hn : n ≤ 5
  · rw [coeff_map, coeff_toPoly, eq_intCast, quintL_getD _ _ _ _ _ hn]
    have hS7 : (((minpoly ℤ Xv).coeff n : ℤ) : S7) = Hf hS n + ψS * Wf hS BS CS lS n := by
      apply Subtype.ext
      have e1 : S7.subtype (Hf hS n + ψS * Wf hS BS CS lS n) =
          Hf (hS : ℚ) n + (ψS : ℚ) * Wf (hS : ℚ) (BS : ℚ) (CS : ℚ) (lS : ℚ) n := by
        rw [map_add, map_mul, map_Hf _ _ hn, map_Wf _ _ _ _ _ hn] <;> rfl
      have e2 : S7.subtype (((minpoly ℤ Xv).coeff n : ℤ) : S7) =
          ((minpoly ℤ Xv).coeff n : ℚ) := map_intCast _ _
      exact e2.trans ((hrel n hn).trans e1.symm)
    have h1 := congrArg res7 hS7
    rw [map_intCast, map_add, map_mul, map_Hf _ _ hn, map_Wf _ _ _ _ _ hn] at h1
    exact h1
  · push_neg at hn
    have hlt : (toPoly (quintL (res7 hS) (res7 BS) (res7 CS) (res7 lS) (res7 ψS))).natDegree
        < n := by
      have := natDegree_toPoly_le (quintL (res7 hS) (res7 BS) (res7 CS) (res7 lS) (res7 ψS))
      rw [quintL_length] at this
      omega
    rw [coeff_eq_zero_of_natDegree_lt hlt, coeff_map,
      coeff_eq_zero_of_natDegree_lt (by omega : (minpoly ℤ Xv).natDegree < n), map_zero]

/-! ## The contradiction from a table entry -/

theorem quint_contra {μ : (ZMod 7)[X]} {L : FP} {Qs : List FP} {k M : ℕ} (hk : 1 ≤ k)
    (hM : 1 ≤ M) (hN : ((k + M : ℕ) : ZMod 7) ≠ 0) (hμL : μ = toPoly L)
    (hdeg : μ.natDegree = 5) (hQ : ∀ Q ∈ Qs, μ ∣ toPoly Q) (hX : IsCoprime μ X)
    (hX1 : IsCoprime μ (X + 1)) (hf : μ ∣ X ^ k * (X + 1) ^ M - 1)
    (hok : caseOK L Qs = true) : False := by
  have hor : quintOK L Qs = true ∨ tripleOK L = true := by simpa [caseOK] using hok
  rcases hor with hq | ht
  · obtain ⟨Q, hQm, hc⟩ := List.any_eq_true.mp hq
    have hP : ∀ P ∈ [L, Q, Q], μ ∣ toPoly P := by
      intro P hP
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
      rcases hP with e | e | e
      · rw [e]
        exact dvd_of_eq hμL
      · rw [e]
        exact hQ _ hQm
      · rw [e]
        exact hQ _ hQm
    have := natDegree_le_of_checkPs hc hP hX hX1
    omega
  · obtain ⟨c, -, hc⟩ := List.any_eq_true.mp ht
    have h3 : (X - C c) ^ 3 ∣ μ := by
      rw [hμL]
      have e := toPoly_eq_of_feq hc
      rw [toPoly_fmul, toPoly_fpow] at e
      have hlin : toPoly [-c, 1] = X - C c := by
        simp only [toPoly_cons, toPoly_nil, map_neg, map_one, mul_zero, add_zero, mul_one]
        ring
      rw [hlin] at e
      exact ⟨_, e.symm⟩
    exact no_triple hk hM hN hf h3

/-! ## Top forms in the shift-pole chart -/

theorem evalMonAux_scale (X h B C l : ℝ) : ∀ (i : ℕ) (m : Mon),
    evalMonAux (FamilyOne.wT X h (l * B) (l * C)) i m =
      l ^ deg45 i m * evalMonAux (FamilyOne.wT X h B C) i m
  | i, [] => by simp [evalMonAux, deg45]
  | i, e :: es => by
    simp only [evalMonAux, deg45]
    rw [evalMonAux_scale X h B C l (i + 1) es, pow_add]
    by_cases h4 : i = 4
    · subst h4
      simp [FamilyOne.wT] <;> ring
    · by_cases h5 : i = 5
      · subst h5
        simp [FamilyOne.wT] <;> ring
      · have hw : FamilyOne.wT X h (l * B) (l * C) i = FamilyOne.wT X h B C i := by
          simp [FamilyOne.wT, h4, h5]
        rw [hw, if_neg (show ¬(i = 4 ∨ i = 5) by omega)]
        ring

/-- The coefficients scaled by `l^{D - deg}`. -/
def scaleQ (l : ℚ) (D : ℕ) (Q : QPoly) : QPoly :=
  Q.map fun t => (t.1, t.2 * l ^ (D - deg45 0 t.1))

theorem eval_scaleQ (X h B C : ℝ) (l : ℚ) (D : ℕ) : ∀ Q : QPoly, (∀ t ∈ Q, deg45 0 t.1 ≤ D) →
    QPoly.eval (FamilyOne.wT X h (algebraMap ℚ ℝ l * B) (algebraMap ℚ ℝ l * C)) (scaleQ l D Q) =
      algebraMap ℚ ℝ l ^ D * QPoly.eval (FamilyOne.wT X h B C) Q
  | [], _ => by simp [scaleQ, QPoly.eval]
  | (m, c) :: Q, hQ => by
    have hm : deg45 0 m ≤ D := hQ (m, c) (List.mem_cons.mpr (Or.inl rfl))
    have ih := eval_scaleQ X h B C l D Q fun t ht => hQ t (List.mem_cons.mpr (Or.inr ht))
    simp only [scaleQ, List.map_cons, QPoly.eval] at ih ⊢
    rw [ih, evalMon, evalMon, evalMonAux_scale, map_mul, map_pow]
    rw [show algebraMap ℚ ℝ l ^ D = algebraMap ℚ ℝ l ^ (D - deg45 0 m) *
        algebraMap ℚ ℝ l ^ deg45 0 m by rw [← pow_add, Nat.sub_add_cancel hm]]
    ring

theorem spec_scaleQ (v : ℕ → (ZMod 7)[X]) (l : ℚ)
    (hl : ∀ c : ℚ, ¬ 7 ∣ c.den → ∀ e : ℕ, 1 ≤ e → red (c * l ^ e) = 0) (D : ℕ) :
    ∀ Q : QPoly, (∀ t ∈ Q, ¬ 7 ∣ t.2.den) → (∀ t ∈ Q, deg45 0 t.1 ≤ D) →
      spec red v (scaleQ l D Q) = spec red v (topQ D Q)
  | [], _, _ => rfl
  | t :: Q, h7, hD => by
    have ih := spec_scaleQ v l hl D Q (fun s hs => h7 s (List.mem_cons.mpr (Or.inr hs)))
      (fun s hs => hD s (List.mem_cons.mpr (Or.inr hs)))
    have ht7 := h7 t (List.mem_cons.mpr (Or.inl rfl))
    have htD := hD t (List.mem_cons.mpr (Or.inl rfl))
    have key : red (t.2 * l ^ (D - deg45 0 t.1)) = red (if deg45 0 t.1 = D then t.2 else 0) := by
      by_cases hd : deg45 0 t.1 = D
      · rw [if_pos hd, hd, Nat.sub_self, pow_zero, mul_one]
      · rw [if_neg hd, hl t.2 ht7 (D - deg45 0 t.1) (by omega)]
        simp [red]
    simp only [scaleQ, topQ, List.map_cons, spec] at ih ⊢
    rw [key, ih]

/-- **The top form.** If `X` (an algebraic integer) is a root of `Q(X; h, B, C)`, the terms of
`Q` have degree `≤ D` in `B, C`, and `7^k B, 7^k C` (`k ≥ 1`) and `h` are `7`-integral, then `μ̄`
divides the reduction of the degree-`D` part of `Q` at `(h̄, 7^k B, 7^k C)`. -/
theorem top_dvd {Xv : ℝ} (hint : IsIntegral ℤ Xv) (Q : QPoly) (D : ℕ)
    (hQ7 : ∀ t ∈ Q, ¬ 7 ∣ t.2.den) (hQD : ∀ t ∈ Q, deg45 0 t.1 ≤ D)
    (h B C : ℚ) (k : ℕ) (hk : 1 ≤ k) (h7 : ¬ 7 ∣ h.den)
    (hB7 : ¬ 7 ∣ ((7 : ℚ) ^ k * B).den) (hC7 : ¬ 7 ∣ ((7 : ℚ) ^ k * C).den)
    (hroot : Polynomial.aeval Xv (spec id (ptT h B C) Q) = 0) :
    (minpoly ℤ Xv).map (Int.castRingHom (ZMod 7)) ∣
      toPoly (redQ (red h) (red ((7 : ℚ) ^ k * B)) (red ((7 : ℚ) ^ k * C)) (topQ D Q)) := by
  have hl : ∀ c : ℚ, ¬ 7 ∣ c.den → ∀ e : ℕ, 1 ≤ e → red (c * ((7 : ℚ) ^ k) ^ e) = 0 := by
    intro c hc e he
    apply red_eq_zero_of_norm_lt
    rw [Rat.cast_mul, norm_mul, Rat.cast_pow, norm_pow]
    have h1 : ‖(c : ℚ_[7])‖ ≤ 1 := Padic.norm_rat_le_one hc
    have h2 := norm_sevenpow_lt hk
    calc ‖(c : ℚ_[7])‖ * ‖(((7 : ℚ) ^ k : ℚ) : ℚ_[7])‖ ^ e
        ≤ 1 * ‖(((7 : ℚ) ^ k : ℚ) : ℚ_[7])‖ ^ e :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg _) _)
      _ = ‖(((7 : ℚ) ^ k : ℚ) : ℚ_[7])‖ ^ e := one_mul _
      _ ≤ ‖(((7 : ℚ) ^ k : ℚ) : ℚ_[7])‖ ^ 1 :=
          pow_le_pow_of_le_one (norm_nonneg _) h2.le he
      _ < 1 := by rwa [pow_one]
  have hS7 : ∀ t ∈ scaleQ ((7 : ℚ) ^ k) D Q, ¬ 7 ∣ t.2.den := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    refine intQ_mul (hQ7 s hs) ?_
    rw [← pow_mul]
    exact den_sevenpow _
  have hroot' : Polynomial.aeval Xv
      (spec id (ptT h ((7 : ℚ) ^ k * B) ((7 : ℚ) ^ k * C)) (scaleQ ((7 : ℚ) ^ k) D Q)) = 0 := by
    rw [FamilyT.aeval_spec_ptT]
    have e := eval_scaleQ Xv (h : ℝ) (B : ℝ) (C : ℝ) ((7 : ℚ) ^ k) D Q hQD
    rw [eq_ratCast (algebraMap ℚ ℝ) ((7 : ℚ) ^ k)] at e
    rw [Rat.cast_mul, Rat.cast_mul, e, ← FamilyT.aeval_spec_ptT, hroot, mul_zero]
  have hd := minpoly_map_dvd Xv hint (scaleQ ((7 : ℚ) ^ k) D Q) hS7 h ((7 : ℚ) ^ k * B)
    ((7 : ℚ) ^ k * C) h7 hB7 hC7 hroot'
  rwa [toPoly_redQ, spec_scaleQ _ ((7 : ℚ) ^ k) hl D Q hQ7 hQD, ← toPoly_redQ] at hd

/-! ## The three charts -/

/-- The data of a degree-five datum. -/
structure Quint (h B C r : ℚ) (Xv : ℝ) (k M : ℕ) : Prop where
  hint : IsIntegral ℤ Xv
  hk : 1 ≤ k
  hM : 1 ≤ M
  hkM : k + M = h.den
  hrel : Xv ^ k * (Xv + 1) ^ M = 1
  hFT : Polynomial.aeval Xv (FamilyOne.FTpoly h B C r) = 0
  hQ : ∀ Q ∈ [Q2lit, Q3lit, Q4lit], Polynomial.aeval Xv (spec id (ptT h B C) Q) = 0
  h5 : 5 ≤ (minpoly ℤ Xv).natDegree

section Charts

variable {h B C r : ℚ} {Xv : ℝ} {k M : ℕ}

theorem Quint.facts (D : Quint h B C r Xv k M) :
    (minpoly ℤ Xv).natDegree = 5 ∧ FamilyOne.cT5 h B C r ≠ 0 ∧
      (∀ i ≤ 5, cTf h B C r i = FamilyOne.cT5 h B C r * ((minpoly ℤ Xv).coeff i : ℚ)) ∧
      (∀ i ≤ 5, (1 - 12 * r) * (((minpoly ℤ Xv).coeff i : ℚ) - Hf h i) = Wf h B C 1 i) := by
  obtain ⟨hm5, hc5, hcoef⟩ := quint_setup h B C r D.hint D.hFT D.h5
  refine ⟨hm5, hc5, hcoef, ?_⟩
  intro i hi
  have h1 := cT_rel h B C r hi
  have h2 := hcoef i hi
  have h3 : 12 * FamilyOne.cT5 h B C r = 1 - 12 * r := by
    simp only [FamilyOne.cT5]
    ring
  linear_combination h1 - 12 * h2 - ((minpoly ℤ Xv).coeff i : ℚ) * h3

/-- The residue facts of `μ̄`. -/
theorem Quint.mod7 (D : Quint h B C r Xv k M) :
    IsCoprime ((minpoly ℤ Xv).map (Int.castRingHom (ZMod 7))) X ∧
      IsCoprime ((minpoly ℤ Xv).map (Int.castRingHom (ZMod 7))) (X + 1) ∧
      (minpoly ℤ Xv).map (Int.castRingHom (ZMod 7)) ∣ X ^ k * (X + 1) ^ M - 1 := by
  have hcop := coprime_of_rel Xv k M D.hk D.hM D.hrel
  refine ⟨hcop.1, hcop.2, ?_⟩
  obtain ⟨hint, haeval⟩ := isIntegral_of_rel Xv k M D.hk D.hrel
  have hdvd := minpoly.isIntegrallyClosed_dvd hint haeval
  have hdvd7 := Polynomial.map_dvd (Int.castRingHom (ZMod 7)) hdvd
  have hf7 : (X ^ k * (X + 1) ^ M - 1 : ℤ[X]).map (Int.castRingHom (ZMod 7)) =
      X ^ k * (X + 1) ^ M - 1 := by simp
  rwa [hf7] at hdvd7

theorem Quint.natDegree_mod7 (D : Quint h B C r Xv k M) (hm5 : (minpoly ℤ Xv).natDegree = 5) :
    ((minpoly ℤ Xv).map (Int.castRingHom (ZMod 7))).natDegree = 5 := by
  rw [(minpoly.monic D.hint).natDegree_map, hm5]

theorem Quint.hN (D : Quint h B C r Xv k M) (h7 : ¬ 7 ∣ h.den) :
    ((k + M : ℕ) : ZMod 7) ≠ 0 := by
  rw [D.hkM, Ne, ZMod.natCast_eq_zero_iff]
  exact h7

/-- **Matrix pole.** -/
theorem caseII (D : Quint h B C r Xv k M) (hh7 : 7 ∣ h.den) : False := by
  obtain ⟨-, hc5, hcoef, -⟩ := D.facts
  have c0 := hcoef 0 (by norm_num)
  have c1 := hcoef 1 (by norm_num)
  have c2 := hcoef 2 (by norm_num)
  have c3 := hcoef 3 (by norm_num)
  have c4 := hcoef 4 (by norm_num)
  simp only [cTf] at c0 c1 c2 c3 c4
  have hI := idI h B C r
  have hII := idII h B C r
  rw [c1, c2, c3, c4] at hI
  rw [c0, c1, c2, c3, c4] at hII
  obtain ⟨w1, hw1⟩ : ∃ w : ℤ, (w : ℚ) = ((minpoly ℤ Xv).coeff 1 : ℚ)
      - 2 * ((minpoly ℤ Xv).coeff 2 : ℚ) + 3 * ((minpoly ℤ Xv).coeff 3 : ℚ)
      - 4 * ((minpoly ℤ Xv).coeff 4 : ℚ) + 5 :=
    ⟨(minpoly ℤ Xv).coeff 1 - 2 * (minpoly ℤ Xv).coeff 2 + 3 * (minpoly ℤ Xv).coeff 3
      - 4 * (minpoly ℤ Xv).coeff 4 + 5, by simp⟩
  obtain ⟨w3, hw3⟩ : ∃ w : ℤ, (w : ℚ) = ((minpoly ℤ Xv).coeff 3 : ℚ)
      - 4 * ((minpoly ℤ Xv).coeff 4 : ℚ) + 10 :=
    ⟨(minpoly ℤ Xv).coeff 3 - 4 * (minpoly ℤ Xv).coeff 4 + 10, by simp⟩
  obtain ⟨w0, hw0⟩ : ∃ w : ℤ, (w : ℚ) = ((minpoly ℤ Xv).coeff 0 : ℚ)
      - ((minpoly ℤ Xv).coeff 1 : ℚ) + ((minpoly ℤ Xv).coeff 2 : ℚ)
      - ((minpoly ℤ Xv).coeff 3 : ℚ) + ((minpoly ℤ Xv).coeff 4 : ℚ) - 1 :=
    ⟨(minpoly ℤ Xv).coeff 0 - (minpoly ℤ Xv).coeff 1 + (minpoly ℤ Xv).coeff 2
      - (minpoly ℤ Xv).coeff 3 + (minpoly ℤ Xv).coeff 4 - 1, by simp⟩
  obtain ⟨w2, hw2⟩ : ∃ w : ℤ, (w : ℚ) = ((minpoly ℤ Xv).coeff 2 : ℚ)
      - 3 * ((minpoly ℤ Xv).coeff 3 : ℚ) + 6 * ((minpoly ℤ Xv).coeff 4 : ℚ) - 10 :=
    ⟨(minpoly ℤ Xv).coeff 2 - 3 * (minpoly ℤ Xv).coeff 3 + 6 * (minpoly ℤ Xv).coeff 4 - 10,
      by simp⟩
  obtain ⟨w4, hw4⟩ : ∃ w : ℤ, (w : ℚ) = ((minpoly ℤ Xv).coeff 4 : ℚ) - 5 :=
    ⟨(minpoly ℤ Xv).coeff 4 - 5, by simp⟩
  have e1 : FamilyOne.cT5 h B C r * (h ^ 4 + h ^ 2 * (w3 : ℚ) + (w1 : ℚ)) =
      h ^ 3 * (4 * h - 1) * (h - 1) / 12 := by
    rw [hw1, hw3]
    linear_combination hI
  have e2 : FamilyOne.cT5 h B C r * (h ^ 4 * (w4 : ℚ) + h ^ 2 * (w2 : ℚ) + (w0 : ℚ)) =
      h ^ 4 * (h - 1) * (h - 4) / 12 := by
    rw [hw4, hw2, hw0]
    linear_combination hII
  have key : (h ^ 4 * (w4 : ℚ) + h ^ 2 * (w2 : ℚ) + (w0 : ℚ)) * (4 * h - 1) =
      h * (h - 4) * (h ^ 4 + h ^ 2 * (w3 : ℚ) + (w1 : ℚ)) := by
    apply mul_left_cancel₀ hc5
    linear_combination (4 * h - 1) * e2 - h * (h - 4) * e1
  have key7 : ((h : ℚ_[7]) ^ 4 * (w4 : ℚ_[7]) + (h : ℚ_[7]) ^ 2 * (w2 : ℚ_[7]) +
      (w0 : ℚ_[7])) * (4 * (h : ℚ_[7]) - 1) =
      (h : ℚ_[7]) * ((h : ℚ_[7]) - 4) *
        ((h : ℚ_[7]) ^ 4 + (h : ℚ_[7]) ^ 2 * (w3 : ℚ_[7]) + (w1 : ℚ_[7])) := by
    exact_mod_cast key
  have hH1 : 1 < ‖(h : ℚ_[7])‖ := one_lt_norm_of_dvd_den hh7
  have hH0 : 0 < ‖(h : ℚ_[7])‖ := by linarith
  have nw : ∀ w : ℤ, ‖(w : ℚ_[7])‖ ≤ 1 := fun w => Padic.norm_int_le_one w
  have n4 : ‖(4 : ℚ_[7])‖ ≤ 1 := by simpa using nw 4
  have hH2 : 1 ≤ ‖(h : ℚ_[7])‖ ^ 2 := one_le_pow₀ hH1.le
  have hH4 : 1 ≤ ‖(h : ℚ_[7])‖ ^ 4 := one_le_pow₀ hH1.le
  have hH24 : ‖(h : ℚ_[7])‖ ^ 2 < ‖(h : ℚ_[7])‖ ^ 4 := pow_lt_pow_right₀ hH1 (by norm_num)
  -- the right side
  have nX1a : ‖(h : ℚ_[7]) ^ 2 * (w3 : ℚ_[7]) + (w1 : ℚ_[7])‖ ≤ ‖(h : ℚ_[7])‖ ^ 2 := by
    refine nadd_le ?_ ((nw w1).trans hH2)
    rw [norm_mul, norm_pow]
    calc ‖(h : ℚ_[7])‖ ^ 2 * ‖(w3 : ℚ_[7])‖ ≤ ‖(h : ℚ_[7])‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (nw w3) (by positivity)
      _ = ‖(h : ℚ_[7])‖ ^ 2 := mul_one _
  have hlt1 : ‖(h : ℚ_[7]) ^ 2 * (w3 : ℚ_[7]) + (w1 : ℚ_[7])‖ < ‖(h : ℚ_[7]) ^ 4‖ := by
    rw [norm_pow]
    exact lt_of_le_of_lt nX1a hH24
  have nX1 : ‖(h : ℚ_[7]) ^ 4 + (h : ℚ_[7]) ^ 2 * (w3 : ℚ_[7]) + (w1 : ℚ_[7])‖ =
      ‖(h : ℚ_[7])‖ ^ 4 := by
    rw [add_assoc, nadd_eq_left hlt1, norm_pow]
  have hlt2 : ‖-(4 : ℚ_[7])‖ < ‖(h : ℚ_[7])‖ := by
    rw [norm_neg]
    exact lt_of_le_of_lt n4 hH1
  have nh4 : ‖(h : ℚ_[7]) - 4‖ = ‖(h : ℚ_[7])‖ := by
    rw [sub_eq_add_neg, nadd_eq_left hlt2]
  have nR : ‖(h : ℚ_[7]) * ((h : ℚ_[7]) - 4) *
      ((h : ℚ_[7]) ^ 4 + (h : ℚ_[7]) ^ 2 * (w3 : ℚ_[7]) + (w1 : ℚ_[7]))‖ =
      ‖(h : ℚ_[7])‖ * ‖(h : ℚ_[7])‖ * ‖(h : ℚ_[7])‖ ^ 4 := by
    rw [norm_mul, norm_mul, nh4, nX1]
  -- the left side
  have nX2 : ‖(h : ℚ_[7]) ^ 4 * (w4 : ℚ_[7]) + (h : ℚ_[7]) ^ 2 * (w2 : ℚ_[7]) +
      (w0 : ℚ_[7])‖ ≤ ‖(h : ℚ_[7])‖ ^ 4 := by
    refine nadd_le (nadd_le ?_ ?_) ((nw w0).trans hH4)
    · rw [norm_mul, norm_pow]
      calc ‖(h : ℚ_[7])‖ ^ 4 * ‖(w4 : ℚ_[7])‖ ≤ ‖(h : ℚ_[7])‖ ^ 4 * 1 :=
            mul_le_mul_of_nonneg_left (nw w4) (by positivity)
        _ = ‖(h : ℚ_[7])‖ ^ 4 := mul_one _
    · rw [norm_mul, norm_pow]
      calc ‖(h : ℚ_[7])‖ ^ 2 * ‖(w2 : ℚ_[7])‖ ≤ ‖(h : ℚ_[7])‖ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (nw w2) (by positivity)
        _ = ‖(h : ℚ_[7])‖ ^ 2 := mul_one _
        _ ≤ ‖(h : ℚ_[7])‖ ^ 4 := hH24.le
  have n4h : ‖4 * (h : ℚ_[7]) - 1‖ ≤ ‖(h : ℚ_[7])‖ := by
    rw [sub_eq_add_neg]
    refine nadd_le ?_ ?_
    · rw [norm_mul]
      calc ‖(4 : ℚ_[7])‖ * ‖(h : ℚ_[7])‖ ≤ 1 * ‖(h : ℚ_[7])‖ :=
            mul_le_mul_of_nonneg_right n4 hH0.le
        _ = ‖(h : ℚ_[7])‖ := one_mul _
    · rw [norm_neg, norm_one]
      exact hH1.le
  have nL : ‖((h : ℚ_[7]) ^ 4 * (w4 : ℚ_[7]) + (h : ℚ_[7]) ^ 2 * (w2 : ℚ_[7]) +
      (w0 : ℚ_[7])) * (4 * (h : ℚ_[7]) - 1)‖ ≤ ‖(h : ℚ_[7])‖ ^ 4 * ‖(h : ℚ_[7])‖ := by
    rw [norm_mul]
    exact mul_le_mul nX2 n4h (norm_nonneg _) (by positivity)
  rw [key7, nR] at nL
  have hpos : 0 < ‖(h : ℚ_[7])‖ ^ 4 * ‖(h : ℚ_[7])‖ := by positivity
  have h6 : ‖(h : ℚ_[7])‖ ^ 4 * ‖(h : ℚ_[7])‖ * ‖(h : ℚ_[7])‖ ≤
      ‖(h : ℚ_[7])‖ ^ 4 * ‖(h : ℚ_[7])‖ * 1 := by
    calc ‖(h : ℚ_[7])‖ ^ 4 * ‖(h : ℚ_[7])‖ * ‖(h : ℚ_[7])‖ =
          ‖(h : ℚ_[7])‖ * ‖(h : ℚ_[7])‖ * ‖(h : ℚ_[7])‖ ^ 4 := by ring
      _ ≤ ‖(h : ℚ_[7])‖ ^ 4 * ‖(h : ℚ_[7])‖ := nL
      _ = ‖(h : ℚ_[7])‖ ^ 4 * ‖(h : ℚ_[7])‖ * 1 := by ring
  have h7 := le_of_mul_le_mul_left h6 hpos
  linarith

/-- **Integral chart, the eleven classes.** -/
theorem caseZero (D : Quint h B C r Xv k M) (h7 : ¬ 7 ∣ h.den) (hB7 : ¬ 7 ∣ B.den)
    (hC7 : ¬ 7 ∣ C.den) (hcls : (red h, red B, red C) ∈ famTExc) : False := by
  obtain ⟨hm5, -, -, hW⟩ := D.facts
  obtain ⟨hX, hX1, hf⟩ := D.mod7
  have hdeg := D.natDegree_mod7 hm5
  let hS : S7 := ⟨h, mem_S7_of_den h7⟩
  let BS : S7 := ⟨B, mem_S7_of_den hB7⟩
  let CS : S7 := ⟨C, mem_S7_of_den hC7⟩
  have rh : res7 hS = red h := res7_mk h _ h7
  have rB : res7 BS = red B := res7_mk B _ hB7
  have rC : res7 CS = red C := res7_mk C _ hC7
  -- `a_i - H_i` is `7`-integral
  have hai : ∀ i ≤ 5, ‖((((minpoly ℤ Xv).coeff i : ℚ) - Hf h i : ℚ) : ℚ_[7])‖ ≤ 1 := by
    intro i hi
    have e : S7.subtype ((((minpoly ℤ Xv).coeff i : ℤ) : S7) - Hf hS i) =
        ((minpoly ℤ Xv).coeff i : ℚ) - Hf h i := by
      rw [map_sub, map_intCast, map_Hf _ _ hi] <;> rfl
    rw [← e]
    exact norm_subtype7 _
  by_cases he : ‖((1 - 12 * r : ℚ) : ℚ_[7])‖ < 1
  · -- `W̄ = 0`
    have hz : ∀ i ≤ 5, Wf (red h) (red B) (red C) 1 i = 0 := by
      intro i hi
      have hn : ‖((Wf h B C 1 i : ℚ) : ℚ_[7])‖ < 1 := by
        rw [← hW i hi, Rat.cast_mul, norm_mul]
        calc ‖((1 - 12 * r : ℚ) : ℚ_[7])‖ *
              ‖((((minpoly ℤ Xv).coeff i : ℚ) - Hf h i : ℚ) : ℚ_[7])‖
            ≤ ‖((1 - 12 * r : ℚ) : ℚ_[7])‖ * 1 :=
              mul_le_mul_of_nonneg_left (hai i hi) (norm_nonneg _)
          _ < 1 := by rwa [mul_one]
      have e : S7.subtype (Wf hS BS CS 1 i) = Wf h B C 1 i := by
        rw [map_Wf _ _ _ _ _ hi, map_one] <;> rfl
      have h0 : res7 (Wf hS BS CS 1 i) = 0 := by
        rw [res7_eq_zero_iff]
        rw [show ((Wf hS BS CS 1 i : S7) : ℚ) = Wf h B C 1 i from e]
        exact hn
      rw [map_Wf _ _ _ _ _ hi, map_one, rh, rB, rC] at h0
      exact h0
    have hw := case0_wnz _ hcls
    obtain ⟨i, hi, hne⟩ := List.any_eq_true.mp hw
    have hi5 : i ≤ 5 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
      omega
    exact (of_decide_eq_true hne) (hz i hi5)
  · -- `ψ = 1/(1 - 12 r)` is integral
    push_neg at he
    have hne : (1 - 12 * r : ℚ) ≠ 0 := by
      intro h0
      rw [h0, Rat.cast_zero, norm_zero] at he
      linarith
    have hψ : ‖(((1 - 12 * r)⁻¹ : ℚ) : ℚ_[7])‖ ≤ 1 := by
      rw [Rat.cast_inv, norm_inv]
      exact inv_le_one_of_one_le₀ he
    let ψS : S7 := ⟨(1 - 12 * r)⁻¹, mem_S7.mpr hψ⟩
    have hrel : ∀ n ≤ 5, ((minpoly ℤ Xv).coeff n : ℚ) =
        Hf (hS : ℚ) n + (ψS : ℚ) * Wf (hS : ℚ) (BS : ℚ) (CS : ℚ) ((1 : S7) : ℚ) n := by
      intro n hn
      show ((minpoly ℤ Xv).coeff n : ℚ) = Hf h n + (1 - 12 * r)⁻¹ * Wf h B C ((1 : S7) : ℚ) n
      rw [OneMemClass.coe_one, ← hW n hn, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      ring
    have hμ := mu_eq_quintL hm5 hS BS CS 1 ψS hrel
    rw [rh, rB, rC, map_one] at hμ
    have hQ : ∀ Q ∈ famTPs (red h) (red B) (red C),
        (minpoly ℤ Xv).map (Int.castRingHom (ZMod 7)) ∣ toPoly Q := by
      intro P hP
      simp only [famTPs, List.mem_cons, List.mem_nil_iff, or_false] at hP
      rcases hP with rfl | rfl | rfl
      · exact minpoly_map_dvd Xv D.hint Q2lit (int7_of_int7B Q_int7.1) h B C h7 hB7 hC7
          (D.hQ _ (by simp))
      · exact minpoly_map_dvd Xv D.hint Q3lit (int7_of_int7B Q_int7.2.1) h B C h7 hB7 hC7
          (D.hQ _ (by simp))
      · exact minpoly_map_dvd Xv D.hint Q4lit (int7_of_int7B Q_int7.2.2) h B C h7 hB7 hC7
          (D.hQ _ (by simp))
    exact quint_contra D.hk D.hM (D.hN h7) hμ hdeg hQ hX hX1 hf
      (case0_table _ hcls (res7 ψS))

/-- **Shift pole.** -/
theorem caseI (D : Quint h B C r Xv k M) (h7 : ¬ 7 ∣ h.den) (hBC : 7 ∣ B.den ∨ 7 ∣ C.den) :
    False := by
  obtain ⟨hm5, -, -, hW⟩ := D.facts
  obtain ⟨hX, hX1, hf⟩ := D.mod7
  have hdeg := D.natDegree_mod7 hm5
  have hBC' : ¬ (‖(B : ℚ_[7])‖ ≤ 1 ∧ ‖(C : ℚ_[7])‖ ≤ 1) := fun hc =>
    hBC.elim (not_dvd_den_of_norm hc.1) (not_dvd_den_of_norm hc.2)
  -- the least scale
  have hex : ∃ n : ℕ, ‖(((7 : ℚ) ^ n * B : ℚ) : ℚ_[7])‖ ≤ 1 ∧
      ‖(((7 : ℚ) ^ n * C : ℚ) : ℚ_[7])‖ ≤ 1 := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max ‖(B : ℚ_[7])‖ ‖(C : ℚ_[7])‖)
      (by norm_num : (1 : ℝ) < 7)
    have h7n : ‖(((7 : ℚ) ^ n : ℚ) : ℚ_[7])‖ = ((7 : ℝ) ^ n)⁻¹ := by
      rw [Rat.cast_pow, Rat.cast_ofNat, norm_pow, norm_seven, inv_pow]
    have hpos : (0 : ℝ) < 7 ^ n := by positivity
    refine ⟨n, ?_, ?_⟩
    · rw [Rat.cast_mul, norm_mul, h7n, inv_mul_le_iff₀ hpos, mul_one]
      exact (le_max_left _ _).trans hn.le
    · rw [Rat.cast_mul, norm_mul, h7n, inv_mul_le_iff₀ hpos, mul_one]
      exact (le_max_right _ _).trans hn.le
  classical
  obtain ⟨kk, hkk⟩ : ∃ kk, kk = Nat.find hex := ⟨_, rfl⟩
  have hspec := Nat.find_spec hex
  rw [← hkk] at hspec
  have hk0 : kk ≠ 0 := by
    intro h0
    apply hBC'
    rw [h0] at hspec
    simpa using hspec
  have hk1 : 1 ≤ kk := Nat.one_le_iff_ne_zero.mpr hk0
  have hmin : ¬ (‖(((7 : ℚ) ^ (kk - 1) * B : ℚ) : ℚ_[7])‖ ≤ 1 ∧
      ‖(((7 : ℚ) ^ (kk - 1) * C : ℚ) : ℚ_[7])‖ ≤ 1) :=
    Nat.find_min hex (show kk - 1 < Nat.find hex by omega)
  have hB7 : ¬ 7 ∣ ((7 : ℚ) ^ kk * B).den := not_dvd_den_of_norm hspec.1
  have hC7 : ¬ 7 ∣ ((7 : ℚ) ^ kk * C).den := not_dvd_den_of_norm hspec.2
  -- the residues of the scaled shifts are not both zero
  have hnorm : ∀ q : ℚ, ‖(((7 : ℚ) ^ (kk - 1) * q : ℚ) : ℚ_[7])‖ =
      7 * ‖(((7 : ℚ) ^ kk * q : ℚ) : ℚ_[7])‖ := by
    intro q
    rw [Rat.cast_mul, Rat.cast_mul, norm_mul, norm_mul, Rat.cast_pow, Rat.cast_pow,
      Rat.cast_ofNat, norm_pow, norm_pow, norm_seven]
    have e : (7⁻¹ : ℝ) ^ kk = 7⁻¹ ^ (kk - 1) * 7⁻¹ := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    rw [e]
    ring
  have hbc : red ((7 : ℚ) ^ kk * B) ≠ 0 ∨ red ((7 : ℚ) ^ kk * C) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hmin
    have hsmall : ∀ q : ℚ, ¬ 7 ∣ ((7 : ℚ) ^ kk * q).den → red ((7 : ℚ) ^ kk * q) = 0 →
        ‖(((7 : ℚ) ^ (kk - 1) * q : ℚ) : ℚ_[7])‖ ≤ 1 := by
      intro q hq7 hq0
      rw [hnorm]
      have := norm_le_seventh (norm_lt_of_red hq7 hq0)
      linarith
    exact ⟨hsmall B hB7 hcon.1, hsmall C hC7 hcon.2⟩
  -- the S7 elements
  have hlam7 : ¬ 7 ∣ ((7 : ℚ) ^ kk).den := den_sevenpow kk
  let hS : S7 := ⟨h, mem_S7_of_den h7⟩
  let BS : S7 := ⟨(7 : ℚ) ^ kk * B, mem_S7_of_den hB7⟩
  let CS : S7 := ⟨(7 : ℚ) ^ kk * C, mem_S7_of_den hC7⟩
  let lS : S7 := ⟨(7 : ℚ) ^ kk, mem_S7_of_den hlam7⟩
  have rh : res7 hS = red h := res7_mk h _ h7
  have rB : res7 BS = red ((7 : ℚ) ^ kk * B) := res7_mk _ _ hB7
  have rC : res7 CS = red ((7 : ℚ) ^ kk * C) := res7_mk _ _ hC7
  have rl : res7 lS = 0 := by
    have e : res7 lS = red ((7 : ℚ) ^ kk) := res7_mk _ _ hlam7
    rw [e]
    exact red_eq_zero_of_norm_lt (norm_sevenpow_lt hk1)
  -- the relation scaled by `7^{2k}`
  have hWl : ∀ i ≤ 5, ((1 - 12 * r) * ((7 : ℚ) ^ kk) ^ 2) *
      (((minpoly ℤ Xv).coeff i : ℚ) - Hf h i) =
      Wf h ((7 : ℚ) ^ kk * B) ((7 : ℚ) ^ kk * C) ((7 : ℚ) ^ kk) i := by
    intro i hi
    rw [← Wf_scale h B C ((7 : ℚ) ^ kk) hi, ← hW i hi]
    ring
  -- `ψ` is integral: the coefficient of `X⁴`
  have hW4 : ‖((Wf h ((7 : ℚ) ^ kk * B) ((7 : ℚ) ^ kk * C) ((7 : ℚ) ^ kk) 4 : ℚ) :
      ℚ_[7])‖ = 1 := by
    have e : S7.subtype (Wf hS BS CS lS 4) =
        Wf h ((7 : ℚ) ^ kk * B) ((7 : ℚ) ^ kk * C) ((7 : ℚ) ^ kk) 4 := by
      rw [map_Wf _ _ _ _ _ (i := 4) (by norm_num)] <;> rfl
    have hres : res7 (Wf hS BS CS lS 4) ≠ 0 := by
      rw [map_Wf _ _ _ _ _ (i := 4) (by norm_num), rh, rB, rC, rl]
      exact Wf4_ne _ _ _ hbc
    have := norm_eq_one_of_res7 hres
    rwa [show ((Wf hS BS CS lS 4 : S7) : ℚ) =
      Wf h ((7 : ℚ) ^ kk * B) ((7 : ℚ) ^ kk * C) ((7 : ℚ) ^ kk) 4 from e] at this
  have hint4 : ‖((((minpoly ℤ Xv).coeff 4 : ℚ) - Hf h 4 : ℚ) : ℚ_[7])‖ ≤ 1 := by
    have e : S7.subtype ((((minpoly ℤ Xv).coeff 4 : ℤ) : S7) - Hf hS 4) =
        ((minpoly ℤ Xv).coeff 4 : ℚ) - Hf h 4 := by
      rw [map_sub, map_intCast, map_Hf _ _ (i := 4) (by norm_num)] <;> rfl
    rw [← e]
    exact norm_subtype7 _
  have hDn : 1 ≤ ‖(((1 - 12 * r) * ((7 : ℚ) ^ kk) ^ 2 : ℚ) : ℚ_[7])‖ := by
    have e := congrArg (fun q : ℚ => ‖(q : ℚ_[7])‖) (hWl 4 (by norm_num))
    simp only [Rat.cast_mul, norm_mul] at e
    rw [hW4] at e
    by_contra hlt
    push_neg at hlt
    rw [Rat.cast_mul, norm_mul] at hlt
    have hlt2 : ‖((1 - 12 * r : ℚ) : ℚ_[7])‖ * ‖((((7 : ℚ) ^ kk) ^ 2 : ℚ) : ℚ_[7])‖ *
        ‖((((minpoly ℤ Xv).coeff 4 : ℚ) - Hf h 4 : ℚ) : ℚ_[7])‖ < 1 := by
      calc _ ≤ ‖((1 - 12 * r : ℚ) : ℚ_[7])‖ * ‖((((7 : ℚ) ^ kk) ^ 2 : ℚ) : ℚ_[7])‖ * 1 :=
            mul_le_mul_of_nonneg_left hint4 (by positivity)
        _ < 1 := by rwa [mul_one]
    linarith
  have hDne : ((1 - 12 * r) * ((7 : ℚ) ^ kk) ^ 2 : ℚ) ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, norm_zero] at hDn
    linarith
  have hψ : ‖((((1 - 12 * r) * ((7 : ℚ) ^ kk) ^ 2)⁻¹ : ℚ) : ℚ_[7])‖ ≤ 1 := by
    rw [Rat.cast_inv, norm_inv]
    exact inv_le_one_of_one_le₀ hDn
  let ψS : S7 := ⟨((1 - 12 * r) * ((7 : ℚ) ^ kk) ^ 2)⁻¹, mem_S7.mpr hψ⟩
  have hrel : ∀ n ≤ 5, ((minpoly ℤ Xv).coeff n : ℚ) =
      Hf (hS : ℚ) n + (ψS : ℚ) * Wf (hS : ℚ) (BS : ℚ) (CS : ℚ) (lS : ℚ) n := by
    intro n hn
    show ((minpoly ℤ Xv).coeff n : ℚ) = Hf h n + ((1 - 12 * r) * ((7 : ℚ) ^ kk) ^ 2)⁻¹ *
      Wf h ((7 : ℚ) ^ kk * B) ((7 : ℚ) ^ kk * C) ((7 : ℚ) ^ kk) n
    rw [← hWl n hn, ← mul_assoc, inv_mul_cancel₀ hDne, one_mul]
    ring
  have hμ := mu_eq_quintL hm5 hS BS CS lS ψS hrel
  rw [rh, rB, rC, rl] at hμ
  have hQ : ∀ Q ∈ topsT (red h) (red ((7 : ℚ) ^ kk * B)) (red ((7 : ℚ) ^ kk * C)),
      (minpoly ℤ Xv).map (Int.castRingHom (ZMod 7)) ∣ toPoly Q := by
    intro P hP
    simp only [topsT, List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact top_dvd D.hint Q2lit 3 (int7_of_int7B Q_int7.1) (topdeg_of topdeg_ok.1) h B C kk
        hk1 h7 hB7 hC7 (D.hQ _ (by simp))
    · exact top_dvd D.hint Q3lit 4 (int7_of_int7B Q_int7.2.1) (topdeg_of topdeg_ok.2.1) h B C
        kk hk1 h7 hB7 hC7 (D.hQ _ (by simp))
    · exact top_dvd D.hint Q4lit 5 (int7_of_int7B Q_int7.2.2) (topdeg_of topdeg_ok.2.2) h B C
        kk hk1 h7 hB7 hC7 (D.hQ _ (by simp))
  exact quint_contra D.hk D.hM (D.hN h7) hμ hdeg hQ hX hX1 hf
    (caseI_table (red h) (red ((7 : ℚ) ^ kk * B)) (red ((7 : ℚ) ^ kk * C)) (res7 ψS) hbc)

end Charts

/-! ## The theorem -/

open scoped IntermediateField in
/-- **Family T: `[K : ℚ] ≤ 4`** (row E1a.T, all charts). Matrix `(1, -h; -h, 1)` with
`0 < h < 1`, rational shifts `B, C`, `λ₁ = r` rational, `λ₂ = λ₃ = λ₄ = 0`. -/
theorem famT_finrank_le_four (h B C r : ℚ) (hh0 : 0 < h) (hh1 : h < 1)
    (x y : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hN₁ : 1 - x = x ^ ((1 : ℚ) : ℝ) * y ^ ((-h : ℚ) : ℝ))
    (hN₂ : 1 - y = x ^ ((-h : ℚ) : ℝ) * y ^ ((1 : ℚ) : ℝ))
    (hlam₁ : lamAt 1 (-h) 1 B C x y 1 = r)
    (hlam : ∀ j ∈ ({2, 3, 4} : Finset ℕ), lamAt 1 (-h) 1 B C x y j = 0) :
    FiniteDimensional ℚ (jointField x y) ∧ Module.finrank ℚ (jointField x y) ≤ 4 := by
  have hh2 : h ^ 2 < 1 := by nlinarith
  have h5 := FamilyOne.famT_finrank_le_five h B C r hh2 x y hx hy hN₁ hN₂ hlam₁
  refine ⟨h5.1, ?_⟩
  by_cases hint7 : ¬ 7 ∣ h.den ∧ ¬ 7 ∣ B.den ∧ ¬ 7 ∣ C.den ∧ (red h, red B, red C) ∉ famTExc
  · exact (famT_int_depth0 h B C hh0 hh1 hint7.1 hint7.2.1 hint7.2.2.1 hint7.2.2.2 x y hx hy
      hN₁ hN₂ hlam).2
  by_contra hgt
  push_neg at hgt
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh0
  have hh1R : (h : ℝ) < 1 := by exact_mod_cast hh1
  have hh' : (h : ℝ) ^ 2 < 1 := by nlinarith
  have hxy : x = y := nahm_point_symm (by norm_num) (by push_cast; nlinarith) rfl hx hy hN₁ hN₂
  subst hxy
  obtain ⟨hk, hM, hrel⟩ := famT_rel h hh0 hh1 x hx hN₁
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  set Xv := x / (1 - x) with hXv
  have hXpos : 0 < Xv := div_pos hx.1 hx1
  -- `F_T(X) = 0`
  have hlamR : lam 1 (-(h : ℝ)) 1 B C Xv Xv 1 = r := by simpa [lamAt] using hlam₁
  have hDpos : 0 < (1 + Xv) ^ 2 - (h : ℝ) ^ 2 := by
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 + Xv - h) (by linarith : (0 : ℝ) < 1 + Xv + h)]
  have hPsi : Psi 1 (-(h : ℝ)) 1 B C Xv Xv 1 = (r : ℝ) * ((1 + Xv) ^ 2 - (h : ℝ) ^ 2) ^ 3 := by
    rw [Psi, hlamR, hessDet]
    ring
  have hfirst := FamilyOne.famT_first Xv (h : ℝ) B C r hDpos.ne'
  rw [hPsi, sub_self] at hfirst
  have hFTv : FamilyOne.FT (h : ℝ) B C r Xv = 0 := by
    rcases mul_eq_zero.mp hfirst.symm with h0 | h0
    · linarith
    · exact h0
  have hFT : Polynomial.aeval Xv (FamilyOne.FTpoly h B C r) = 0 := by
    rw [FamilyOne.aeval_FTpoly]
    exact hFTv
  -- `Q₂(X) = Q₃(X) = Q₄(X) = 0`
  have hlamj : ∀ j ∈ ({2, 3, 4} : Finset ℕ), lam 1 (-(h : ℝ)) 1 B C Xv Xv j = 0 := by
    intro j hj
    simpa [lamAt] using hlam j hj
  have hroot : ∀ Q ∈ [Q2lit, Q3lit, Q4lit],
      Polynomial.aeval Xv (spec id (ptT h B C) Q) = 0 := by
    intro Q hQ
    rw [aeval_spec_ptT]
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hQ
    rcases hQ with rfl | rfl | rfl
    · exact famT_Q_root Xv h B C hXpos hhR hDpos.ne' Q2lit (by norm_num) famT_Q_check.1
        (hlamj 2 (by simp))
    · exact famT_Q_root Xv h B C hXpos hhR hDpos.ne' Q3lit (by norm_num) famT_Q_check.2.1
        (hlamj 3 (by simp))
    · exact famT_Q_root Xv h B C hXpos hhR hDpos.ne' Q4lit (by norm_num) famT_Q_check.2.2
        (hlamj 4 (by simp))
  -- the field and its degree
  have hxX : x = Xv / (1 + Xv) := by
    rw [eq_div_iff (show (0 : ℝ) < 1 + Xv by linarith).ne', hXv]
    field_simp
    ring
  have hfield : jointField x x = ℚ⟮Xv⟯ := by
    have hmem : x ∈ ℚ⟮Xv⟯ := by
      rw [hxX]
      exact div_mem (IntermediateField.mem_adjoin_simple_self ℚ Xv)
        (add_mem (one_mem _) (IntermediateField.mem_adjoin_simple_self ℚ Xv))
    refine FamilyOne.jointField_eq_adjoin hmem hmem ?_
    have hxm : x ∈ jointField x x := IntermediateField.subset_adjoin ℚ _ (by simp)
    rw [hXv]
    exact div_mem hxm (sub_mem (one_mem _) hxm)
  have hint := (isIntegral_of_rel Xv _ _ hk hrel).1
  have hdeg : Module.finrank ℚ ℚ⟮Xv⟯ = (minpoly ℤ Xv).natDegree := by
    rw [IntermediateField.adjoin.finrank hint.tower_top,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, (minpoly.monic hint).natDegree_map]
  rw [hfield, hdeg] at hgt
  have D : Quint h B C r Xv (h.den - h.num.toNat) h.num.toNat :=
    ⟨hint, hk, hM, by omega, hrel, hFT, hroot, by omega⟩
  by_cases hh7 : 7 ∣ h.den
  · exact caseII D hh7
  by_cases hBC : 7 ∣ B.den ∨ 7 ∣ C.den
  · exact caseI D hh7 hBC
  push_neg at hBC
  have hcls : (red h, red B, red C) ∈ famTExc := by
    by_contra hc
    exact hint7 ⟨hh7, hBC.1, hBC.2, hc⟩
  exact caseZero D hh7 hBC.1 hBC.2 hcls

end QuintT

end NahmDR
