import NahmDR.Int24Rank

/-!
# The deep rows with local units (rows `R3`)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 11.30–11.37
and 24.6. The rows `R3` reflect to the zero-cubic chart of Section 24 but have only two global
units. The proofs of Section 24 use the four global units only for the local units
`‖σ X‖ = ‖σ (1 + X)‖ = ‖σ Y‖ = ‖σ (1 + Y)‖ = 1` at every embedding `σ` into `ℚ̄₇` and for the
integrality of `x` (the period of its residue). This file restates the deep-row theorems with
these local hypotheses; the proofs are those of the originals:

* `deep_row_embL` (`Ent24Deep.deep_row_emb`, shift poles);
* `deep_row_emb_intL` (`Int24Deep.deep_row_emb_int`, integral shifts);
* `deep_card_le_three_intL` (`Int24Rank.deep_card_le_three_int`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.Lemma223 NahmDR.BP

namespace NahmDR.Ent24

section Field

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 2000000 in
/-- Local-unit version of `deep_row_emb` (`Ent24Deep.lean`): the four global units are replaced by
`‖σ X‖ = ‖σ (1 + X)‖ = ‖σ Y‖ = ‖σ (1 + Y)‖ = 1` at every embedding `σ` into `ℚ̄₇`, and
the integrality of `x`. The proof is that of the original. -/
theorem deep_row_embL {α β γ : ℕ} (hd : (α, β, γ) ∈ dirs57)
    (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m)
    (tq pq qq gq Bq Cq : ℚ) {k : ℕ} (hea : tq * pq * m = ea) (heb : (1 + tq * qq) * m = eb)
    (hed : tq * gq * m = ed) (hC0 : Cq ≠ 0) {x y : K} (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (x / (1 - x))‖ = 1) (gX1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + x / (1 - x))‖ = 1)
    (gY : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (y / (1 - y))‖ = 1) (gY1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + y / (1 - y))‖ = 1) (hxi : IsIntegral ℤ x)
    (hl : ∀ j ∈ [2, 3, 4],
      lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K) (Cq : K)
        (x / (1 - x)) (y / (1 - y)) j = 0)
    (ht : ‖(tq : C7)‖ = (7⁻¹ : ℝ) ^ (k + 1)) (hα : ‖(pq : C7) - (α : C7)‖ < 1)
    (hβ : ‖(qq : C7) - (β : C7)‖ < 1) (hγ : ‖(gq : C7) - (γ : C7)‖ < 1)
    (hτ : ‖(Cq : C7)⁻¹‖ < 1) (iB : ‖(Cq : C7)⁻¹ * (Bq : C7)‖ ≤ 1)
    (σ : K →ₐ[ℚ] PadicAlgCl 7)
    (hD0 : hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
      (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hdeep : ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K))
      ((tq : K) * (gq : K)) (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖) :
    (α, β, γ) ∈ rk5 ∧ ‖(gq : C7) * emb σ (x / (1 - x)) - (qq : C7)‖ < 1 ∧
      ‖emb σ x + emb σ y - 1‖ < ‖(tq : C7)‖ := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  -- units at the embedding
  have aX : ‖emb σ (x / (1 - x))‖ = 1 := gX σ
  have aX1 : ‖emb σ (1 + x / (1 - x))‖ = 1 := gX1 σ
  have aY : ‖emb σ (y / (1 - y))‖ = 1 := gY σ
  have aY1 : ‖emb σ (1 + y / (1 - y))‖ = 1 := gY1 σ
  have s1 : ∀ z : K, emb σ (1 + z) = 1 + emb σ z :=
    fun z => by rw [map_add (emb σ), map_one (emb σ)]
  have bX1 : ‖1 + emb σ (x / (1 - x))‖ = 1 := by
    rw [← s1]
    exact aX1
  have bY1 : ‖1 + emb σ (y / (1 - y))‖ = 1 := by
    rw [← s1]
    exact aY1
  have eXx : emb σ (x / (1 - x)) * (1 - emb σ x) = emb σ x := by
    have e := congrArg (emb σ) hXx
    rw [map_mul (emb σ), map_sub (emb σ), map_one (emb σ)] at e
    exact e
  have eYy : emb σ (y / (1 - y)) * (1 - emb σ y) = emb σ y := by
    have e := congrArg (emb σ) hYy
    rw [map_mul (emb σ), map_sub (emb σ), map_one (emb σ)] at e
    exact e
  -- the equations at the embedding
  have hD : emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y))) =
      hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7))
        (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) := by
    rw [map_hessDet (emb σ)]
    simp only [map_mul, map_add, map_one, map_ratCast]
  have hPsi : ∀ j ∈ [2, 3, 4],
      Psi ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7)) (Bq : C7)
        (Cq : C7) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) j = 0 := by
    intro j hj
    have h := congrArg (emb σ) (hl j hj)
    rw [map_lam (emb σ), map_zero (emb σ)] at h
    simp only [map_mul, map_add, map_one, map_ratCast] at h
    unfold Psi
    rw [h, mul_zero]
  -- the rational data
  have hCC : (Cq : C7) ≠ 0 := Rat.cast_ne_zero.mpr hC0
  have hC : (Cq : C7)⁻¹ * (Cq : C7) = 1 := inv_mul_cancel₀ hCC
  have hpos : (0 : ℝ) < (7⁻¹ : ℝ) ^ (k + 1) := by positivity
  have ht0 : (tq : C7) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at ht
    exact absurd ht hpos.ne
  have heaC : (tq : C7) * (pq : C7) * (m : C7) = (ea : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) hea
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hebC : (1 + (tq : C7) * (qq : C7)) * (m : C7) = (eb : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) heb
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_natCast,
      Rat.cast_intCast] at h
    exact h
  have hedC : (tq : C7) * (gq : C7) * (m : C7) = (ed : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) hed
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hD0' : hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7))
      ((tq : C7) * (gq : C7)) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) ≠ 0 := by
    rw [← hD]
    exact (map_ne_zero (emb σ)).mpr hD0
  have hdeep' : ‖hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7))
      ((tq : C7) * (gq : C7)) (emb σ (x / (1 - x))) (emb σ (y / (1 - y)))‖ < ‖(tq : C7)‖ := by
    rw [← hD]
    exact hdeep
  have E1c : (1 - emb σ x) ^ m = emb σ x ^ ea * emb σ y ^ eb := by
    have e := congrArg (emb σ) E1
    simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
  have E2c : (1 - emb σ y) ^ m = emb σ x ^ eb * emb σ y ^ ed := by
    have e := congrArg (emb σ) E2
    simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
  -- denominators of valuations
  have hden : ∀ N1 N2 : ℤ, emb σ x ^ N1 * emb σ y ^ N2 - 1 ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 41 ∧ ∃ N : ℤ,
        (n : ℝ) * Val7.val (emb σ x ^ N1 * emb σ y ^ N2 - 1) = (N : ℝ) := by
    intro N1 N2 h0
    have e : emb σ (x ^ N1 * y ^ N2 - 1) = emb σ x ^ N1 * emb σ y ^ N2 - 1 := by
      simp only [map_sub, map_mul, map_one, map_zpow₀]
    have hw : x ^ N1 * y ^ N2 - 1 ≠ 0 := by
      intro h
      rw [h, map_zero (emb σ)] at e
      exact h0 e.symm
    obtain ⟨n, hn1, hn, N, hN⟩ := Ram24.val_denom_emb σ hw
    rw [e] at hN
    exact ⟨n, hn1, hn.trans hdeg, N, hN⟩
  -- the period of the residue of `x`
  obtain ⟨f, hper⟩ := Per24.period_emb σ hxi
  exact deep_row hd ht0 ht hα hβ hγ hC hτ iB aX bX1 aY bY1 hPsi hD0' hdeep' eXx eYy hm heaC
    hebC hedC E1c E2c hden hper

set_option maxHeartbeats 2000000 in
/-- Local-unit version of `deep_row_emb_int` (`Int24Deep.lean`): the four global units are replaced by
`‖σ X‖ = ‖σ (1 + X)‖ = ‖σ Y‖ = ‖σ (1 + Y)‖ = 1` at every embedding `σ` into `ℚ̄₇`, and
the integrality of `x`. The proof is that of the original. -/
theorem deep_row_emb_intL {α β γ : ℕ} (hd : (α, β, γ) ∈ dirs57)
    (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m)
    (tq pq qq gq Bq Cq : ℚ) {k : ℕ} (hea : tq * pq * m = ea) (heb : (1 + tq * qq) * m = eb)
    (hed : tq * gq * m = ed) {x y : K} (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (x / (1 - x))‖ = 1) (gX1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + x / (1 - x))‖ = 1)
    (gY : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (y / (1 - y))‖ = 1) (gY1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + y / (1 - y))‖ = 1) (hxi : IsIntegral ℤ x)
    (hl : ∀ j ∈ [2, 3, 4],
      lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K) (Cq : K)
        (x / (1 - x)) (y / (1 - y)) j = 0)
    (ht : ‖(tq : C7)‖ = (7⁻¹ : ℝ) ^ (k + 1)) (hα : ‖(pq : C7) - (α : C7)‖ < 1)
    (hβ : ‖(qq : C7) - (β : C7)‖ < 1) (hγ : ‖(gq : C7) - (γ : C7)‖ < 1)
    (iB : ‖(Bq : C7)‖ ≤ 1) (iC : ‖(Cq : C7)‖ ≤ 1)
    (σ : K →ₐ[ℚ] PadicAlgCl 7)
    (hD0 : hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
      (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hdeep : ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K))
      ((tq : K) * (gq : K)) (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖) :
    (α, β, γ) ∈ rk5 ∧ ‖(gq : C7) * emb σ (x / (1 - x)) - (qq : C7)‖ < 1 ∧
      ‖emb σ x + emb σ y - 1‖ < ‖(tq : C7)‖ := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  -- units at the embedding
  have aX : ‖emb σ (x / (1 - x))‖ = 1 := gX σ
  have aX1 : ‖emb σ (1 + x / (1 - x))‖ = 1 := gX1 σ
  have aY : ‖emb σ (y / (1 - y))‖ = 1 := gY σ
  have aY1 : ‖emb σ (1 + y / (1 - y))‖ = 1 := gY1 σ
  have s1 : ∀ z : K, emb σ (1 + z) = 1 + emb σ z :=
    fun z => by rw [map_add (emb σ), map_one (emb σ)]
  have bX1 : ‖1 + emb σ (x / (1 - x))‖ = 1 := by
    rw [← s1]
    exact aX1
  have bY1 : ‖1 + emb σ (y / (1 - y))‖ = 1 := by
    rw [← s1]
    exact aY1
  have eXx : emb σ (x / (1 - x)) * (1 - emb σ x) = emb σ x := by
    have e := congrArg (emb σ) hXx
    rw [map_mul (emb σ), map_sub (emb σ), map_one (emb σ)] at e
    exact e
  have eYy : emb σ (y / (1 - y)) * (1 - emb σ y) = emb σ y := by
    have e := congrArg (emb σ) hYy
    rw [map_mul (emb σ), map_sub (emb σ), map_one (emb σ)] at e
    exact e
  -- the equations at the embedding
  have hD : emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y))) =
      hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7))
        (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) := by
    rw [map_hessDet (emb σ)]
    simp only [map_mul, map_add, map_one, map_ratCast]
  have hPsi : ∀ j ∈ [2, 3, 4],
      Psi ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7)) (Bq : C7)
        (Cq : C7) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) j = 0 := by
    intro j hj
    have h := congrArg (emb σ) (hl j hj)
    rw [map_lam (emb σ), map_zero (emb σ)] at h
    simp only [map_mul, map_add, map_one, map_ratCast] at h
    unfold Psi
    rw [h, mul_zero]
  -- the rational data
  have hpos : (0 : ℝ) < (7⁻¹ : ℝ) ^ (k + 1) := by positivity
  have ht0 : (tq : C7) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at ht
    exact absurd ht hpos.ne
  have heaC : (tq : C7) * (pq : C7) * (m : C7) = (ea : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) hea
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hebC : (1 + (tq : C7) * (qq : C7)) * (m : C7) = (eb : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) heb
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_natCast,
      Rat.cast_intCast] at h
    exact h
  have hedC : (tq : C7) * (gq : C7) * (m : C7) = (ed : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) hed
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hD0' : hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7))
      ((tq : C7) * (gq : C7)) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) ≠ 0 := by
    rw [← hD]
    exact (map_ne_zero (emb σ)).mpr hD0
  have hdeep' : ‖hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7))
      ((tq : C7) * (gq : C7)) (emb σ (x / (1 - x))) (emb σ (y / (1 - y)))‖ < ‖(tq : C7)‖ := by
    rw [← hD]
    exact hdeep
  have E1c : (1 - emb σ x) ^ m = emb σ x ^ ea * emb σ y ^ eb := by
    have e := congrArg (emb σ) E1
    simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
  have E2c : (1 - emb σ y) ^ m = emb σ x ^ eb * emb σ y ^ ed := by
    have e := congrArg (emb σ) E2
    simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
  -- denominators of valuations
  have hden : ∀ N1 N2 : ℤ, emb σ x ^ N1 * emb σ y ^ N2 - 1 ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 41 ∧ ∃ N : ℤ,
        (n : ℝ) * Val7.val (emb σ x ^ N1 * emb σ y ^ N2 - 1) = (N : ℝ) := by
    intro N1 N2 h0
    have e : emb σ (x ^ N1 * y ^ N2 - 1) = emb σ x ^ N1 * emb σ y ^ N2 - 1 := by
      simp only [map_sub, map_mul, map_one, map_zpow₀]
    have hw : x ^ N1 * y ^ N2 - 1 ≠ 0 := by
      intro h
      rw [h, map_zero (emb σ)] at e
      exact h0 e.symm
    obtain ⟨n, hn1, hn, N, hN⟩ := Ram24.val_denom_emb σ hw
    rw [e] at hN
    exact ⟨n, hn1, hn.trans hdeg, N, hN⟩
  -- the period of the residue of `x`
  obtain ⟨f, hper⟩ := Per24.period_emb σ hxi
  exact deep_row_int hd ht0 ht hα hβ hγ iB iC aX bX1 aY bY1 hPsi hD0' hdeep' eXx eYy hm heaC
    hebC hedC E1c E2c hden hper

set_option maxHeartbeats 2000000 in
/-- Local-unit version of `deep_card_le_three_int` (`Int24Rank.lean`): the four global units are replaced by
`‖σ X‖ = ‖σ (1 + X)‖ = ‖σ Y‖ = ‖σ (1 + Y)‖ = 1` at every embedding `σ` into `ℚ̄₇`, and
the integrality of `x`. The proof is that of the original. -/
theorem deep_card_le_three_intL {α β γ : ℕ} (hd : (α, β, γ) ∈ dirs57)
    (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m)
    (tq pq qq gq Bq Cq rq : ℚ) {k : ℕ} (hea : tq * pq * m = ea) (heb : (1 + tq * qq) * m = eb)
    (hed : tq * gq * m = ed) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : x + y - 1 ≠ 0)
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (x / (1 - x))‖ = 1) (gX1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + x / (1 - x))‖ = 1)
    (gY : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (y / (1 - y))‖ = 1) (gY1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + y / (1 - y))‖ = 1) (hxi : IsIntegral ℤ x)
    (hl1 : lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K)
      (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 = (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K) (Cq : K)
        (x / (1 - x)) (y / (1 - y)) j = 0)
    (ht : ‖(tq : C7)‖ = (7⁻¹ : ℝ) ^ (k + 1)) (hα : ‖(pq : C7) - (α : C7)‖ < 1)
    (hβ : ‖(qq : C7) - (β : C7)‖ < 1) (hγ : ‖(gq : C7) - (γ : C7)‖ < 1)
    (iB : ‖(Bq : C7)‖ ≤ 1) (iC : ‖(Cq : C7)‖ ≤ 1)
    (hD0 : hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
      (x / (1 - x)) (y / (1 - y)) ≠ 0) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 =>
      ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖).card ≤ 3 ∧
      (‖(tq : C7) * (rq : C7)‖ ≤ 1 → ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
        ¬ ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
          (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖) := by
  -- the conclusion of the deep row at each deep embedding
  have key : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖ →
      (α, β, γ) ∈ rk5 ∧ ‖(gq : C7) * emb σ (x / (1 - x)) - (qq : C7)‖ < 1 ∧
        ‖emb σ x + emb σ y - 1‖ < ‖(tq : C7)‖ :=
    fun σ h => deep_row_emb_intL hd hdeg hm tq pq qq gq Bq Cq hea heb hed hx1 hy1 E1 E2 gX gX1 gY
      gY1 hxi hl ht hα hβ hγ iB iC σ hD0 h
  -- an embedding is determined by the images of `x` and `y`
  have hinj : ∀ σ τ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖ →
      ‖emb τ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖ →
      (emb σ x, emb σ y) = (emb τ x, emb τ y) → σ = τ := by
    intro σ τ _ _ hst
    have hx : emb σ x = emb τ x := congrArg Prod.fst hst
    have hy : emb σ y = emb τ y := congrArg Prod.snd hst
    exact embedding_ext hgen hx hy
  by_cases hne : ∃ σ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖
  swap
  · -- no deep embedding
    refine ⟨?_, fun _ σ hP => hne ⟨σ, hP⟩⟩
    refine le_trans (card_filter_le (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => (emb σ x, emb σ y)) hinj ∅
      ?_) ?_
    · intro σ hP
      exact absurd ⟨σ, hP⟩ hne
    · rw [Finset.card_empty]
      exact Nat.zero_le 3
  obtain ⟨σ0, h0⟩ := hne
  -- the direction has rank one
  have hr : (α, β, γ) ∈ rk5 := (key σ0 h0).1
  obtain ⟨ug, uq, us, nε⟩ := rank_norms hr hα hβ hγ
  -- the rational data
  have hpos : (0 : ℝ) < (7⁻¹ : ℝ) ^ (k + 1) := by positivity
  have hlt1 : (7⁻¹ : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have htq0 : tq ≠ 0 := by
    intro h
    rw [h, Rat.cast_zero, norm_zero] at ht
    exact absurd ht hpos.ne
  have hg0 : gq ≠ 0 := by
    intro h
    rw [h, Rat.cast_zero, norm_zero] at ug
    exact zero_ne_one ug
  have heaC : (tq : C7) * (pq : C7) * (m : C7) = (ea : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) hea
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hebC : (1 + (tq : C7) * (qq : C7)) * (m : C7) = (eb : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) heb
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_natCast,
      Rat.cast_intCast] at h
    exact h
  have hedC : (tq : C7) * (gq : C7) * (m : C7) = (ed : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) hed
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  -- `t′ = tg`, `z = q/g`, `ε = p/g − z²`
  obtain ⟨zq, hz⟩ : ∃ zq : ℚ, zq = qq / gq := ⟨_, rfl⟩
  obtain ⟨εq, hεd⟩ : ∃ εq : ℚ, εq = pq / gq - zq ^ 2 := ⟨_, rfl⟩
  obtain ⟨sq, hs⟩ : ∃ sq : ℚ, sq = tq * gq := ⟨_, rfl⟩
  have hpg : pq / gq * gq = pq := div_mul_cancel₀ pq hg0
  have hqg : zq * gq = qq := by
    rw [hz]
    exact div_mul_cancel₀ qq hg0
  have q1 : sq * (zq ^ 2 + εq) = tq * pq := by
    rw [hs, hεd]
    linear_combination tq * hpg
  have q2 : sq * zq = tq * qq := by
    rw [hs]
    linear_combination tq * hqg
  have q3 : εq * gq ^ 2 = pq * gq - qq ^ 2 := by
    rw [hεd, ← hqg]
    linear_combination gq * hpg
  have c1 : (sq : C7) * ((zq : C7) ^ 2 + (εq : C7)) = (tq : C7) * (pq : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) q1
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_pow] at h
    exact h
  have c2 : (sq : C7) * (zq : C7) = (tq : C7) * (qq : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) q2
    simp only [Rat.cast_mul] at h
    exact h
  have c3 : (sq : C7) = (tq : C7) * (gq : C7) := by
    rw [hs, Rat.cast_mul]
  have c4 : (zq : C7) * (gq : C7) = (qq : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) hqg
    simp only [Rat.cast_mul] at h
    exact h
  have c5 : (εq : C7) * (gq : C7) ^ 2 = (pq : C7) * (gq : C7) - (qq : C7) ^ 2 := by
    have h := congrArg (fun r : ℚ => (r : C7)) q3
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_sub] at h
    exact h
  -- the norms
  have nt : ‖(sq : C7)‖ = ‖(tq : C7)‖ := by rw [c3, norm_mul, ug, mul_one]
  have uz : ‖(zq : C7)‖ = 1 := by
    have h := congrArg norm c4
    rw [norm_mul, ug, mul_one, uq] at h
    exact h
  have uz1 : ‖1 + (zq : C7)‖ = 1 := by
    have e : (1 + (zq : C7)) * (gq : C7) = (gq : C7) + (qq : C7) := by linear_combination c4
    have h := congrArg norm e
    rw [norm_mul, ug, mul_one, us] at h
    exact h
  have hε : ‖(εq : C7)‖ < 1 := by
    have h := congrArg norm c5
    rw [norm_mul, norm_pow, ug, one_pow, mul_one] at h
    rw [h]
    exact nε
  have hs0 : sq ≠ 0 := by
    rw [hs]
    exact mul_ne_zero htq0 hg0
  have hsC0 : (sq : C7) ≠ 0 := Rat.cast_ne_zero.mpr hs0
  have hslt : ‖(sq : C7)‖ < 1 := by
    rw [nt, ht]
    exact hlt1
  have dα : (sq : C7) * ((zq : C7) ^ 2 + (εq : C7)) * (m : C7) = (ea : C7) := by
    rw [c1]
    exact heaC
  have dβ : (1 + (sq : C7) * (zq : C7)) * (m : C7) = (eb : C7) := by
    rw [c2]
    exact hebC
  have dδ : (sq : C7) * (m : C7) = (ed : C7) := by
    rw [c3]
    exact hedC
  -- the scalar at the chart `t′ = tg`
  have hsr : ‖(tq : C7) * (rq : C7)‖ ≤ 1 → ‖(sq : C7) * (rq : C7)‖ ≤ 1 := by
    intro hr
    have e : (sq : C7) * (rq : C7) = (gq : C7) * ((tq : C7) * (rq : C7)) := by
      rw [c3]
      ring
    rw [e, norm_mul, ug, one_mul]
    exact hr
  -- the facts at a deep embedding
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  have fact : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖ →
      ‖emb σ x‖ = 1 ∧ ‖1 - emb σ x‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖1 - emb σ y‖ = 1 ∧
        (1 - emb σ x) ^ m = emb σ x ^ ea * emb σ y ^ eb ∧
        (1 - emb σ y) ^ m = emb σ x ^ eb * emb σ y ^ ed ∧
        ‖emb σ x + emb σ y - 1‖ < ‖(sq : C7)‖ ∧
        ‖emb σ x / (1 - emb σ x) - (zq : C7)‖ ^ 2 ≤ 7⁻¹ ∧
        (‖(tq : C7) * (rq : C7)‖ ≤ 1 → False) := by
    intro σ hP
    obtain ⟨-, hgX, hσlt⟩ := key σ hP
    -- units at the embedding
    have aX : ‖emb σ (x / (1 - x))‖ = 1 := gX σ
    have aX1 : ‖emb σ (1 + x / (1 - x))‖ = 1 := gX1 σ
    have aY : ‖emb σ (y / (1 - y))‖ = 1 := gY σ
    have aY1 : ‖emb σ (1 + y / (1 - y))‖ = 1 := gY1 σ
    have n1x : ‖emb σ (1 - x)‖ = 1 := by
      have e : emb σ (1 + x / (1 - x)) * emb σ (1 - x) = 1 := by
        rw [← RingHom.map_mul (emb σ), h1X1, RingHom.map_one (emb σ)]
      have e2 := congrArg norm e
      rw [norm_mul, aX1, one_mul, norm_one] at e2
      exact e2
    have nx : ‖emb σ x‖ = 1 := by
      have e : emb σ (x / (1 - x)) * emb σ (1 - x) = emb σ x := by
        rw [← RingHom.map_mul (emb σ), hXx]
      have e2 := congrArg norm e
      rw [norm_mul, aX, n1x, mul_one] at e2
      exact e2.symm
    have n1y : ‖emb σ (1 - y)‖ = 1 := by
      have e : emb σ (1 + y / (1 - y)) * emb σ (1 - y) = 1 := by
        rw [← RingHom.map_mul (emb σ), h1Y1, RingHom.map_one (emb σ)]
      have e2 := congrArg norm e
      rw [norm_mul, aY1, one_mul, norm_one] at e2
      exact e2
    have ny : ‖emb σ y‖ = 1 := by
      have e : emb σ (y / (1 - y)) * emb σ (1 - y) = emb σ y := by
        rw [← RingHom.map_mul (emb σ), hYy]
      have e2 := congrArg norm e
      rw [norm_mul, aY, n1y, mul_one] at e2
      exact e2.symm
    have s1x : emb σ (1 - x) = 1 - emb σ x := by rw [map_sub (emb σ), map_one (emb σ)]
    have s1y : emb σ (1 - y) = 1 - emb σ y := by rw [map_sub (emb σ), map_one (emb σ)]
    rw [s1x] at n1x
    rw [s1y] at n1y
    have sX : emb σ (x / (1 - x)) = emb σ x / (1 - emb σ x) := by
      rw [map_div₀ (emb σ), s1x]
    have sY : emb σ (y / (1 - y)) = emb σ y / (1 - emb σ y) := by
      rw [map_div₀ (emb σ), s1y]
    have E1c : (1 - emb σ x) ^ m = emb σ x ^ ea * emb σ y ^ eb := by
      have e := congrArg (emb σ) E1
      simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
    have E2c : (1 - emb σ y) ^ m = emb σ x ^ eb * emb σ y ^ ed := by
      have e := congrArg (emb σ) E2
      simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
    -- `σ ≠ 0` and `‖σ‖ < ‖t′‖`
    have hσ0 : emb σ x + emb σ y - 1 ≠ 0 := by
      have e : emb σ (x + y - 1) = emb σ x + emb σ y - 1 := by
        rw [map_sub (emb σ), map_add (emb σ), map_one (emb σ)]
      rw [← e]
      exact (map_ne_zero (emb σ)).mpr hxy
    have hσ' : ‖emb σ x + emb σ y - 1‖ < ‖(sq : C7)‖ := by
      rw [nt]
      exact hσlt
    have DD : End24.Deep sq zq εq m ea eb ed (emb σ x) (emb σ y) :=
      ⟨hm, dα, dβ, dδ, hslt, hs0, uz, uz1, nx, n1x, ny, n1y, E1c, E2c, hσ0, hσ'⟩
    -- the determinant and the first coefficient
    have hDc : hessDet ((sq : C7) * ((zq : C7) ^ 2 + (εq : C7))) (1 + (sq : C7) * (zq : C7))
        (sq : C7) (emb σ x / (1 - emb σ x)) (emb σ y / (1 - emb σ y)) ≠ 0 := by
      have e : emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K))
          ((tq : K) * (gq : K)) (x / (1 - x)) (y / (1 - y))) =
          hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7))
            (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) := by
        rw [map_hessDet (emb σ)]
        simp only [map_mul, map_add, map_one, map_ratCast]
      rw [c1, c2, c3, ← sX, ← sY, ← e]
      exact (map_ne_zero (emb σ)).mpr hD0
    have hlc : lam ((sq : C7) * ((zq : C7) ^ 2 + (εq : C7))) (1 + (sq : C7) * (zq : C7))
        (sq : C7) (Bq : C7) (Cq : C7) (emb σ x / (1 - emb σ x)) (emb σ y / (1 - emb σ y)) 1 =
        (rq : C7) := by
      have h := congrArg (emb σ) hl1
      rw [map_lam (emb σ)] at h
      simp only [map_mul, map_add, map_one, map_ratCast] at h
      rw [c1, c2, c3, ← sX, ← sY]
      exact h
    -- `X ≡ z`
    have hw : ‖emb σ x / (1 - emb σ x) - (zq : C7)‖ < 1 := by
      have e : (emb σ (x / (1 - x)) - (zq : C7)) * (gq : C7) =
          (gq : C7) * emb σ (x / (1 - x)) - (qq : C7) := by
        linear_combination (-1 : C7) * c4
      have h := congrArg norm e
      rw [norm_mul, ug, mul_one] at h
      rw [← sX, h]
      exact hgX
    have hl3c : lam ((sq : C7) * ((zq : C7) ^ 2 + (εq : C7))) (1 + (sq : C7) * (zq : C7))
        (sq : C7) (Bq : C7) (Cq : C7) (emb σ x / (1 - emb σ x)) (emb σ y / (1 - emb σ y)) 3 =
        0 := by
      have h := congrArg (emb σ) (hl 3 (by simp))
      rw [map_lam (emb σ), map_zero (emb σ)] at h
      simp only [map_mul, map_add, map_one, map_ratCast] at h
      rw [c1, c2, c3, ← sX, ← sY]
      exact h
    exact ⟨nx, n1x, ny, n1y, E1c, E2c, hσ',
      End24.endpoint_gap_int DD hε Bq Cq rq iB iC hDc hlc hw,
      fun hr => Cusp24.deep_int_excl DD hε Bq Cq rq iB iC (hsr hr) hDc hlc hl3c hw⟩
  refine ⟨?_, fun hr σ hP => (fact σ hP).2.2.2.2.2.2.2.2 hr⟩
  -- the count
  haveI : DecidableEq (C7 × C7) := Classical.decEq _
  refine le_trans (card_filter_le (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => (emb σ x, emb σ y)) hinj
    ((Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 =>
      ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖).image
      fun σ : K →ₐ[ℚ] PadicAlgCl 7 => (emb σ x, emb σ y)) ?_) ?_
  · intro σ hP
    exact Finset.mem_image.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hP⟩, rfl⟩
  · refine Deep24.deep_count hm dα dβ dδ hsC0 hslt uz uz1 hε _ ?_
    intro pt hpt
    obtain ⟨σ, hσmem, rfl⟩ := Finset.mem_image.mp hpt
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, -⟩ := fact σ (Finset.mem_filter.mp hσmem).2
    exact ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩

end Field

end NahmDR.Ent24
