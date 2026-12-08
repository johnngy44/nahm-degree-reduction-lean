import NahmDR.Asm23b
import NahmDR.Asm23c
import NahmDR.Lemma238
import NahmDR.Thm221

/-!
# Theorem 23.1: the R2 rows with a shift pole

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23:
Lemma 23.9, Section 23.6 and Theorem 23.4 prove Theorem 23.1. For a residue row of `M23`
(`Cen23.inM`), rational shifts `B, C` with a pole at `7`, `λ₁ = r ∈ ℚ` and
`λ₂ = λ₃ = λ₄ = λ₅ = 0`, the degree of `K = ℚ(x, y)` is at most four.

* `core23`: Lemma 23.9, `Asm23.core_bunit` (`b ≢ 0`) or `Asm23.core_bzero` (`b ≡ 0`).
* `embeddings_core23`: the theorem from the statements about embeddings; Lemma 23.8
  (`Lemma238.det_unit_embeddings_le_one23`) bounds the places with a unit determinant, and
  `x² - x + 1 ≠ 0` (the field is real) excludes the cyclotomic points.
* `finrank_le_four23`: **Theorem 23.1**, from global units `X, 1 + X, Y, 1 + Y`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap NahmDR.Chart1 NahmDR.Cen22 NahmDR.FlatExtra
  NahmDR.Lemma223 NahmDR.Asm22 NahmDR.Thm221

namespace NahmDR.Thm231

/-- **Lemma 23.9.** -/
theorem core23 {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {α β δ : ℤ}
    (hm : Nat.Coprime 7 m) {a b d B C r θ : C7} {βr : ℝ}
    (qB : IsRat B) (qC : IsRat C) (qr : IsRat r) (qa : IsRat a) (qb : IsRat b) (qd : IsRat d)
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    {a0 b0 d0 u0 v0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖a - (a0 : C7)‖ < 1) (cb : ‖b - (b0 : C7)‖ < 1) (cd : ‖d - (d0 : C7)‖ < 1)
    (cu : ‖θ * B - (u0 : C7)‖ < 1) (cv : ‖θ * C - (v0 : C7)‖ < 1)
    (hM : Cen23.inM a0 b0 d0 = true) (hβ : 7 ≤ βr) (hθ : ‖θ‖ * βr = 1)
    (hB : ‖B‖ ≤ βr) (hC : ‖C‖ ≤ βr) (hprim : ‖θ * B‖ = 1 ∨ ‖θ * C‖ = 1)
    (xc yc Xc Yc : ι → C7)
    (hpt : ∀ i, PtFacts a b d B C r m α β δ (xc i) (yc i) (Xc i) (Yc i))
    (hinj : ∀ i j, xc i = xc j → yc i = yc j → i = j)
    (hunit : ∀ i j, ‖hessDet a b d (Xc i) (Yc i)‖ = 1 → ‖hessDet a b d (Xc j) (Yc j)‖ = 1 →
      i = j)
    (nX : ∏ i, Xc i = 1 ∨ ∏ i, Xc i = -1)
    (nX1 : ∏ i, (1 + Xc i) = 1 ∨ ∏ i, (1 + Xc i) = -1)
    (nY : ∏ i, Yc i = 1 ∨ ∏ i, Yc i = -1)
    (nY1 : ∏ i, (1 + Yc i) = 1 ∨ ∏ i, (1 + Yc i) = -1)
    (hcx : ∀ i, xc i ^ 2 - xc i + 1 ≠ 0) (hcy : ∀ i, yc i ^ 2 - yc i + 1 ≠ 0) :
    Fintype.card ι ≤ 4 := by
  by_cases hbz : b0 = 0
  · exact Asm23.core_bzero hm qB qC qr qa qb qd ha hb hd ha0 hb0 hd0 ca cb cd cu cv hM hbz hβ hθ
      hB hC hprim xc yc Xc Yc hpt hinj hunit nX nX1 nY nY1 hcx hcy
  · exact Asm23.core_bunit hm qB qC qr qa qb qd ha hb hd ha0 hb0 hd0 ca cb cd cu cv hM hbz hβ hθ
      hB hC hprim xc yc Xc Yc hpt hinj hunit nX nX1 nY nY1 hcx hcy

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 1000000 in
/-- **Theorem 23.1 from the statements about embeddings.** `x, 1 - x, y, 1 - y` are units at
every embedding into `ℚ̄₇`, the products of the conjugates of `X, 1 + X, Y, 1 + Y` are `±1`, and
`x² - x + 1`, `y² - y + 1` are nonzero. -/
theorem embeddings_core23 {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1) (hM : Cen23.inM a0 b0 d0 = true)
    (hpole : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hDK : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (hΔ : aq * dq - bq ^ 2 ≠ -1) (hxy : x * y ≠ 1) (hdual : (1 - x) * (1 - y) ≠ 1)
    (hhalf : x + y = 1 → bq = 1 - aq → dq = aq → x = 1 / 2 ∧ y = 1 / 2)
    (hcxK : x ^ 2 - x + 1 ≠ 0) (hcyK : y ^ 2 - y + 1 ≠ 0)
    (hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧
      ‖emb σ (1 - y)‖ = 1)
    (nX : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (x / (1 - x)) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (x / (1 - x)) = -1)
    (nX1 : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (1 + x / (1 - x)) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (1 + x / (1 - x)) = -1)
    (nY : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (y / (1 - y)) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (y / (1 - y)) = -1)
    (nY1 : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (1 + y / (1 - y)) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (1 + y / (1 - y)) = -1) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  have haC : (aq : C7) * m = α := by
    have h := congrArg (fun q : ℚ => (q : C7)) haq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hbC : (bq : C7) * m = β := by
    have h := congrArg (fun q : ℚ => (q : C7)) hbq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hdC : (dq : C7) * m = δ := by
    have h := congrArg (fun q : ℚ => (q : C7)) hdq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  -- the scale of the shift
  obtain ⟨θ, βr, u0, v0, hβ, hθ, hB, hC, cu, cv, hprim⟩ :=
    Thm221.shift_scale (isRat_rat Bq) (isRat_rat Cq) hpole
  -- the places
  have hpt : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m α β δ (emb σ x)
        (emb σ y) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) :=
    fun σ => Thm221.pt_of aq bq dq Bq Cq rq hx1 hy1 E1 E2 hDK hl1 hl σ (hU σ)
  have sD : ∀ ρ : K →ₐ[ℚ] PadicAlgCl 7,
      emb ρ (hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y))) =
        hessDet (aq : C7) (bq : C7) (dq : C7) (emb ρ (x / (1 - x))) (emb ρ (y / (1 - y))) := by
    intro ρ
    rw [map_hessDet (emb ρ), map_ratCast (emb ρ), map_ratCast (emb ρ), map_ratCast (emb ρ)]
  -- Lemma 23.8: at most one place with a unit determinant
  have hle := Lemma238.det_unit_embeddings_le_one23 hm aq bq dq Bq Cq rq haq hbq hdq ha0 hb0
    hd0 ca cb cd hM hpole hgen hx1 hy1 E1 E2 hl1 hl hΔ hxy hdual hhalf
  rw [Finset.card_le_one] at hle
  have hunit : ∀ σ τ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖hessDet (aq : C7) (bq : C7) (dq : C7) (emb σ (x / (1 - x)))
        (emb σ (y / (1 - y)))‖ = 1 →
      ‖hessDet (aq : C7) (bq : C7) (dq : C7) (emb τ (x / (1 - x)))
        (emb τ (y / (1 - y)))‖ = 1 → σ = τ := by
    intro σ τ hσ hτ
    obtain ⟨a1, a2, a3, a4⟩ := hU σ
    obtain ⟨b1, b2, b3, b4⟩ := hU τ
    have dσ : ‖emb σ (hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ = 1 := by
      rw [sD σ]
      exact hσ
    have dτ : ‖emb τ (hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ = 1 := by
      rw [sD τ]
      exact hτ
    exact hle σ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, a1, a2, a3, a4, dσ⟩) τ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, b1, b2, b3, b4, dτ⟩)
  -- the norms
  have nX1' : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ (x / (1 - x))) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ (x / (1 - x))) = -1 := by
    have ec : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (1 + x / (1 - x)) =
        ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ (x / (1 - x))) :=
      Finset.prod_congr rfl fun σ _ => by rw [map_add (emb σ), map_one (emb σ)]
    rw [ec] at nX1
    exact nX1
  have nY1' : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ (y / (1 - y))) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ (y / (1 - y))) = -1 := by
    have ec : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (1 + y / (1 - y)) =
        ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ (y / (1 - y))) :=
      Finset.prod_congr rfl fun σ _ => by rw [map_add (emb σ), map_one (emb σ)]
    rw [ec] at nY1
    exact nY1
  -- the field is real: no cyclotomic points
  have hcx : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ x ^ 2 - emb σ x + 1 ≠ 0 := by
    intro σ
    have h := (map_ne_zero (emb σ)).mpr hcxK
    rwa [map_add (emb σ), map_sub (emb σ), map_pow (emb σ), map_one (emb σ)] at h
  have hcy : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ y ^ 2 - emb σ y + 1 ≠ 0 := by
    intro σ
    have h := (map_ne_zero (emb σ)).mpr hcyK
    rwa [map_add (emb σ), map_sub (emb σ), map_pow (emb σ), map_one (emb σ)] at h
  have hc := card_embeddings (K := K)
  rw [← hc]
  exact core23 hm (isRat_rat Bq) (isRat_rat Cq) (isRat_rat rq) (isRat_rat aq) (isRat_rat bq)
    (isRat_rat dq) haC hbC hdC ha0 hb0 hd0 ca cb cd cu cv hM hβ hθ hB hC hprim
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ x) (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ y)
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ (x / (1 - x)))
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ (y / (1 - y))) hpt
    (fun σ τ hx hy => embedding_ext hgen hx hy) hunit nX nX1' nY nY1' hcx hcy

set_option maxHeartbeats 1000000 in
/-- **Theorem 23.1.** Let `K = ℚ(x, y)`, where `(x, y)` satisfies the Nahm equations
`(1 - x)^m = x^α y^β`, `(1 - y)^m = x^β y^δ` of the matrix `(α/m, β/m; β/m, δ/m)`, with `m`
prime to `7`. Assume that the residue row `(a₀, b₀, d₀)` is in `M23`, that the rational shifts
`B, C` have a pole at `7`, that `X = x/(1 - x)`, `1 + X`, `Y = y/(1 - y)`, `1 + Y` are global
units, that `D ≠ 0`, that `λ₁ = r ∈ ℚ`, `λ₂ = λ₃ = λ₄ = λ₅ = 0`, and the facts of the real point
(`ad - b² ≠ -1`, `xy ≠ 1`, `(1 - x)(1 - y) ≠ 1`, the exact product family, `x² - x + 1 ≠ 0`,
`y² - y + 1 ≠ 0`). Then `[K : ℚ] ≤ 4`. -/
theorem finrank_le_four23 {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1) (hM : Cen23.inM a0 b0 d0 = true)
    (hpole : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hDK : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (hΔ : aq * dq - bq ^ 2 ≠ -1) (hxy : x * y ≠ 1) (hdual : (1 - x) * (1 - y) ≠ 1)
    (hhalf : x + y = 1 → bq = 1 - aq → dq = aq → x = 1 / 2 ∧ y = 1 / 2)
    (hcxK : x ^ 2 - x + 1 ≠ 0) (hcyK : y ^ 2 - y + 1 ≠ 0)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y))) :
    Module.finrank ℚ K ≤ 4 := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  have hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧
      ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 := by
    intro σ
    have aX : ‖emb σ (x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX σ
    have aX1 : ‖emb σ (1 + x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX1 σ
    have aY : ‖emb σ (y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY σ
    have aY1 : ‖emb σ (1 + y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY1 σ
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
    exact ⟨nx, n1x, ny, n1y⟩
  exact embeddings_core23 hm aq bq dq Bq Cq rq haq hbq hdq ha0 hb0 hd0 ca cb cd hM hpole hgen
    hx1 hy1 E1 E2 hDK hl1 hl hΔ hxy hdual hhalf hcxK hcyK hU (Thm221.unit_prod_emb gX)
    (Thm221.unit_prod_emb gX1) (Thm221.unit_prod_emb gY) (Thm221.unit_prod_emb gY1)

end NahmDR.Thm231
