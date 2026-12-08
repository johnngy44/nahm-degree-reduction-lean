import NahmDR.Ncap

/-!
# The canonical units at the places above seven

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), the proposition
"The canonical units follow from the equations", read at the embeddings `K → ℂ₇`.

Write `h = M/N` and `τ = n/d` with `M, N, d > 0`. The signed canonical equations
`log|1 - x| = log|x| - h log|y|` and `log|1 - y| = -h log|x| + τ log|y|`, multiplied by `2Nd`,
are the identities in `K`

  `(1 - x)^{2N} y^{2M} = x^{2N}`,   `(1 - y)^{2Nd} x^{2Md} = y^{2nN}`.

**Valuations (`norm_rel_of_eqs`).** If `τ ≠ 1` and `τ ≠ h²`, then at every embedding
`‖y‖ = 1`, `‖x‖ ≥ 1` and `‖1 - y‖ᴺ ‖1 - x‖ᴹ = 1`. Since `1 + X = 1/(1 - x)`, the last is
`‖1 - y‖ᴺ = ‖1 + X‖ᴹ`, the relation `v(1 - y) = h v(1 + X)`. The proof is the case analysis of the
paper on `v(x)` (`log_relation`): `v(x) > 0` forces `τ = h²`, and `v(x) = 0 > v(y)` forces
`τ = 1`.

**The sign.** The first identity gives `X^{2N} = y^{2M}`, so `(-X)ᴺ = ± yᴹ` in `K`. At a
nonunit embedding both `(-X)ᴺ` and `yᴹ` are principal units, so the sign is `+`.

**`nonunit_embeddings_le_two'`.** `Ncap.nonunit_embeddings_le_two` with its branch and
valuation hypotheses replaced by the two identities.
-/

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Depth11 NahmDR.Chart1 NahmDR.Ncap

namespace NahmDR.Units7

/-! ## The case analysis on `v(x)` -/

/-- The valuation case analysis, in terms of `A = log‖x‖`, `B = log‖y‖`, `C = log‖1 - x‖`,
`E = log‖1 - y‖`. -/
theorem log_relation {N M d : ℕ} {n : ℤ} (hN : 0 < N) (hM : 0 < M) (hd : 0 < d)
    (hτ1 : n ≠ d) (hτh : n * N ^ 2 ≠ M ^ 2 * d) {A Bl Cl El : ℝ}
    (h1 : (N : ℝ) * Cl + M * Bl = N * A) (h2 : (N : ℝ) * d * El + M * d * A = n * N * Bl)
    (hA : A < 0 → Cl = 0) (hA' : 0 < A → Cl = A) (hA0 : A = 0 → Cl ≤ 0)
    (hB : Bl < 0 → El = 0) (hB' : 0 < Bl → El = Bl) :
    Bl = 0 ∧ (N : ℝ) * El + M * Cl = 0 ∧ 0 ≤ A := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hτ1' : (n : ℝ) ≠ d := by exact_mod_cast hτ1
  have hτh' : (n : ℝ) * N ^ 2 ≠ M ^ 2 * d := by exact_mod_cast hτh
  rcases lt_trichotomy A 0 with hAn | hAz | hAp
  · -- `v(x) > 0` forces `τ = h²`
    exfalso
    have hC := hA hAn
    have hBl : (M : ℝ) * Bl = N * A := by
      rw [hC] at h1
      linarith
    have hBn : Bl < 0 := by
      by_contra hb
      push_neg at hb
      have e1 : (0 : ℝ) ≤ M * Bl := mul_nonneg hM'.le hb
      have e2 : (N : ℝ) * A < 0 := mul_neg_of_pos_of_neg hN' hAn
      linarith
    have hE := hB hBn
    have h2' : (M : ℝ) * d * A = n * N * Bl := by
      rw [hE] at h2
      linarith
    have key : ((M : ℝ) ^ 2 * d - n * N ^ 2) * A = 0 := by
      linear_combination (M : ℝ) * h2' + ((n : ℝ) * N) * hBl
    rcases mul_eq_zero.mp key with h | h
    · exact hτh' (by linarith)
    · linarith
  · -- `v(x) = 0`
    have hC := hA0 hAz
    rw [hAz] at h1 h2
    rcases lt_trichotomy Bl 0 with hBn | hBz | hBp
    · exfalso
      have e1 : (M : ℝ) * Bl < 0 := mul_neg_of_pos_of_neg hM' hBn
      have e2 : (N : ℝ) * Cl ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN'.le hC
      linarith
    · have hCl : Cl = 0 := by
        have e : (N : ℝ) * Cl = 0 := by
          rw [hBz] at h1
          linarith
        rcases mul_eq_zero.mp e with h | h
        · linarith
        · exact h
      have hEl : El = 0 := by
        have e : ((N : ℝ) * d) * El = 0 := by
          rw [hBz] at h2
          linarith
        rcases mul_eq_zero.mp e with h | h
        · have := mul_pos hN' hd'
          linarith
        · exact h
      refine ⟨hBz, ?_, hAz.symm.le⟩
      rw [hEl, hCl]
      ring
    · -- `v(y) < 0` forces `τ = 1`
      exfalso
      have hE := hB' hBp
      rw [hE] at h2
      have key : ((N : ℝ) * Bl) * (d - n) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp key with h | h
      · have := mul_pos hN' hBp
        linarith
      · exact hτ1' (by linarith)
  · -- `v(x) < 0`
    have hC := hA' hAp
    have hBl : Bl = 0 := by
      have e : (M : ℝ) * Bl = 0 := by
        rw [hC] at h1
        linarith
      rcases mul_eq_zero.mp e with h | h
      · linarith
      · exact h
    refine ⟨hBl, ?_, hAp.le⟩
    rw [hBl] at h2
    have e : (d : ℝ) * (N * El + M * Cl) = 0 := by
      rw [hC]
      linear_combination h2
    rcases mul_eq_zero.mp e with h | h
    · linarith
    · exact h

/-! ## Valuations at one embedding -/

theorem norm_one_sub_of_lt {z : C7} (hz : ‖z‖ < 1) : ‖1 - z‖ = 1 := by
  have hne : ‖(1 : C7)‖ ≠ ‖-z‖ := by
    rw [norm_one, norm_neg]
    exact hz.ne'
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one, norm_neg,
    max_eq_left hz.le]

theorem norm_one_sub_of_gt {z : C7} (hz : 1 < ‖z‖) : ‖1 - z‖ = ‖z‖ := by
  have hne : ‖(1 : C7)‖ ≠ ‖-z‖ := by
    rw [norm_one, norm_neg]
    exact hz.ne
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one, norm_neg,
    max_eq_right hz.le]

theorem norm_one_sub_le {z : C7} (hz : ‖z‖ = 1) : ‖1 - z‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (le_of_eq norm_one) (le_of_eq (by rw [norm_neg, hz])))

/-- **The canonical units at one embedding.** -/
theorem norm_rel_of_eqs {N M d : ℕ} {n : ℤ} (hN : 0 < N) (hM : 0 < M) (hd : 0 < d)
    (hτ1 : n ≠ d) (hτh : n * N ^ 2 ≠ M ^ 2 * d) {a b : C7} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1)
    (E1 : (1 - a) ^ (2 * N) * b ^ (2 * M) = a ^ (2 * N))
    (E2 : (1 - b) ^ (2 * N * d) * a ^ (2 * M * d) = b ^ (2 * n * N)) :
    ‖b‖ = 1 ∧ ‖1 - b‖ ^ N * ‖1 - a‖ ^ M = 1 ∧ 1 ≤ ‖a‖ := by
  have pa : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have pb : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have pc : 0 < ‖1 - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha1.symm)
  have pe : 0 < ‖1 - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hb1.symm)
  have h1 : (N : ℝ) * Real.log ‖1 - a‖ + M * Real.log ‖b‖ = N * Real.log ‖a‖ := by
    have e := congrArg (fun t => Real.log ‖t‖) E1
    simp only [norm_mul, norm_pow] at e
    rw [Real.log_mul (pow_pos pc _).ne' (pow_pos pb _).ne', Real.log_pow, Real.log_pow,
      Real.log_pow] at e
    push_cast at e
    linarith
  have h2 : (N : ℝ) * d * Real.log ‖1 - b‖ + M * d * Real.log ‖a‖ = n * N * Real.log ‖b‖ := by
    have e := congrArg (fun t => Real.log ‖t‖) E2
    simp only [norm_mul, norm_pow, norm_zpow] at e
    rw [Real.log_mul (pow_pos pe _).ne' (pow_pos pa _).ne', Real.log_pow, Real.log_pow,
      Real.log_zpow] at e
    push_cast at e
    linarith
  have hA : Real.log ‖a‖ < 0 → Real.log ‖1 - a‖ = 0 := fun h => by
    rw [norm_one_sub_of_lt ((Real.log_neg_iff pa).mp h), Real.log_one]
  have hA' : 0 < Real.log ‖a‖ → Real.log ‖1 - a‖ = Real.log ‖a‖ := fun h => by
    rw [norm_one_sub_of_gt ((Real.log_pos_iff pa.le).mp h)]
  have hA0 : Real.log ‖a‖ = 0 → Real.log ‖1 - a‖ ≤ 0 := fun h =>
    Real.log_nonpos pc.le (norm_one_sub_le (Real.eq_one_of_pos_of_log_eq_zero pa h))
  have hB : Real.log ‖b‖ < 0 → Real.log ‖1 - b‖ = 0 := fun h => by
    rw [norm_one_sub_of_lt ((Real.log_neg_iff pb).mp h), Real.log_one]
  have hB' : 0 < Real.log ‖b‖ → Real.log ‖1 - b‖ = Real.log ‖b‖ := fun h => by
    rw [norm_one_sub_of_gt ((Real.log_pos_iff pb.le).mp h)]
  obtain ⟨hBl, hsum, hA0'⟩ := log_relation hN hM hd hτ1 hτh h1 h2 hA hA' hA0 hB hB'
  refine ⟨Real.eq_one_of_pos_of_log_eq_zero pb hBl, ?_, (Real.log_nonneg_iff pa).mp hA0'⟩
  apply Real.eq_one_of_pos_of_log_eq_zero (mul_pos (pow_pos pe _) (pow_pos pc _))
  rw [Real.log_mul (pow_pos pe _).ne' (pow_pos pc _).ne', Real.log_pow, Real.log_pow]
  linarith

/-! ## The relation and the sign in `K` -/

variable {K : Type*} [Field K] [CharZero K]

/-- **The valuation relation at every embedding**, from the signed equations. -/
theorem rel_of_eqs {N M d : ℕ} {n : ℤ} (hN0 : 0 < N) (hMpos : 0 < M) (hd : 0 < d)
    (hτ1 : n ≠ d) (hτh : n * N ^ 2 ≠ M ^ 2 * d) {x y X : K} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (σ : K →ₐ[ℚ] PadicAlgCl 7) : ‖1 - emb σ y‖ ^ N = ‖1 + emb σ X‖ ^ M := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hXx : X * (1 - x) = x := by
    rw [hX]
    exact div_mul_cancel₀ x h1x
  have h1X1 : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have E1σ : (1 - emb σ x) ^ (2 * N) * emb σ y ^ (2 * M) = emb σ x ^ (2 * N) := by
    have e := congrArg (emb σ) E1
    simpa only [map_mul, map_pow, map_sub, map_one] using e
  have E2σ : (1 - emb σ y) ^ (2 * N * d) * emb σ x ^ (2 * M * d) =
      emb σ y ^ (2 * n * N) := by
    have e := congrArg (emb σ) E2
    simpa only [map_mul, map_pow, map_sub, map_one, map_zpow₀] using e
  obtain ⟨-, hr, -⟩ := norm_rel_of_eqs hN0 hMpos hd hτ1 hτh
    ((map_ne_zero (emb σ)).mpr hx0) ((map_ne_zero (emb σ)).mpr hy0)
    (fun h1 => hx1 ((emb σ).injective (by rw [h1, map_one])))
    (fun h1 => hy1 ((emb σ).injective (by rw [h1, map_one]))) E1σ E2σ
  have htc : ‖1 + emb σ X‖ * ‖1 - emb σ x‖ = 1 := by
    rw [← norm_mul]
    have e := congrArg (emb σ) h1X1
    simp only [map_mul, map_add, map_sub, map_one] at e
    rw [e, norm_one]
  calc ‖1 - emb σ y‖ ^ N = ‖1 - emb σ y‖ ^ N * (‖1 + emb σ X‖ * ‖1 - emb σ x‖) ^ M := by
        rw [htc, one_pow, mul_one]
    _ = (‖1 - emb σ y‖ ^ N * ‖1 - emb σ x‖ ^ M) * ‖1 + emb σ X‖ ^ M := by ring
    _ = ‖1 + emb σ X‖ ^ M := by rw [hr, one_mul]

/-- **The sign.** If one embedding is nonunit, then `(-X)ᴺ = yᴹ` in `K`. -/
theorem branch_of_eqs {N M : ℕ} (hMpos : 0 < M) {x y X : K} (hx1 : x ≠ 1)
    (hX : X = x / (1 - x)) (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (σ0 : K →ₐ[ℚ] PadicAlgCl 7) (hσ0 : ‖1 + emb σ0 X‖ < 1)
    (hrel0 : ‖1 - emb σ0 y‖ ^ N = ‖1 + emb σ0 X‖ ^ M) : (-X) ^ N = y ^ M := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hXx : X * (1 - x) = x := by
    rw [hX]
    exact div_mul_cancel₀ x h1x
  have hXy : X ^ (2 * N) = y ^ (2 * M) := by
    have e : (1 - x) ^ (2 * N) * y ^ (2 * M) = (1 - x) ^ (2 * N) * X ^ (2 * N) := by
      calc (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N) := E1
        _ = (X * (1 - x)) ^ (2 * N) := by rw [hXx]
        _ = (1 - x) ^ (2 * N) * X ^ (2 * N) := by rw [mul_pow, mul_comm (X ^ (2 * N))]
    exact (mul_left_cancel₀ (pow_ne_zero _ h1x) e).symm
  have hsq : ((-X) ^ N) ^ 2 = (y ^ M) ^ 2 := by
    calc ((-X) ^ N) ^ 2 = (X ^ 2) ^ N := (pow_right_comm (-X) N 2).trans (by rw [neg_sq])
      _ = X ^ (2 * N) := (pow_mul X 2 N).symm
      _ = y ^ (2 * M) := hXy
      _ = (y ^ M) ^ 2 := by rw [← pow_mul, mul_comm M 2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h' | h'
  · exact h'
  · exfalso
    have hyl : ‖emb σ0 y - 1‖ < 1 := by
      rw [norm_sub_rev]
      by_contra hge
      push_neg at hge
      have e1 : 1 ≤ ‖1 - emb σ0 y‖ ^ N := one_le_pow₀ hge
      have e2 : ‖1 + emb σ0 X‖ ^ M < 1 := pow_lt_one₀ (norm_nonneg _) hσ0 hMpos.ne'
      linarith
    have hxl : ‖-emb σ0 X - 1‖ < 1 := by
      rw [show -emb σ0 X - 1 = -(1 + emb σ0 X) by ring, norm_neg]
      exact hσ0
    have hp1 : ‖(-emb σ0 X) ^ N - 1‖ < 1 := (norm_pow_sub_one_le hxl N).trans_lt hxl
    have hp2 : ‖emb σ0 y ^ M - 1‖ < 1 := (norm_pow_sub_one_le hyl M).trans_lt hyl
    have e := congrArg (emb σ0) h'
    rw [map_pow (emb σ0), map_neg (emb σ0), map_neg (emb σ0), map_pow (emb σ0)] at e
    rw [e] at hp1
    have h2lt : ‖emb σ0 y ^ M - 1‖ < ‖(2 : C7)‖ := by
      rw [C7.norm_two]
      exact hp2
    have h2 : ‖-emb σ0 y ^ M - 1‖ = 1 := by
      rw [show -emb σ0 y ^ M - 1 = -(2 + (emb σ0 y ^ M - 1)) by ring, norm_neg,
        ultra_norm_add_of_lt h2lt, C7.norm_two]
    linarith

/-! ## The total nonunit contribution from the signed equations -/

variable [FiniteDimensional ℚ K]

/-- **`n_N ≤ 2` from the signed equations.** Here `τ = n/d`, and the identities `E1`, `E2` are
the signed canonical equations multiplied by `2Nd`. -/
theorem nonunit_embeddings_le_two' {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s)
    (hM0 : Nat.Coprime 7 M0) (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hd : 0 < d)
    (hτ1 : n ≠ d) (hτh : n * N ^ 2 ≠ M ^ 2 * d) (hq τq Bq Cq rq : ℚ) (_hτq : τq = n / d)
    (h τ : ℤ_[7]) (hh : (h : ℚ_[7]) = (hq : ℚ_[7])) (hτ : (τ : ℚ_[7]) = (τq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * h = M) {x y X : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K)) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1).card ≤ 2 := by
  classical
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hN (by decide))
  have hM0' : 0 < M0 := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hM0 (by decide))
  have hMpos : 0 < M := by
    rw [hM]
    exact mul_pos (pow_pos (by norm_num) s) hM0'
  have hrel := rel_of_eqs hN0 hMpos hd hτ1 hτh hx0 hy0 hx1 hy1 hX E1 E2
  -- with no nonunit embedding there is nothing to count
  by_cases hex : ∃ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖1 + ιA (σ X)‖ < 1
  swap
  · push_neg at hex
    have e : (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun σ _ => not_lt.mpr (hex σ)
    rw [e, Finset.card_empty]
    norm_num
  obtain ⟨σ0, hσ0⟩ := hex
  have hbr := branch_of_eqs hMpos hx1 hX E1 σ0 hσ0 (hrel σ0)
  exact nonunit_embeddings_le_two hs hM0 hN hM hq τq Bq Cq rq h τ hh hτ hNM hgen hx1 hX hy1 hbr
    hdet hlam (fun σ _ => hrel σ)

end NahmDR.Units7
