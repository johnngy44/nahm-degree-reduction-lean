import NahmDR.Pos24C
import NahmDR.Int24Thm

/-!
# Integral shifts: the row `R1.int`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 17 and
Theorem 15.12. Let `K = ℚ(x, y)` be a number field of degree at most `41`, where `(x, y)` is a
solution of the Nahm equations of the matrix `(tp, 1 + tq; 1 + tq, tg)` with `X, 1 + X, Y, 1 + Y`
global units, `D ≠ 0`, `λ₁ = r ∈ ℚ`, `λ₂ = λ₃ = λ₄ = 0` and a real embedding; `t, p, q, g, B, C`
are rational with `‖t‖ = 7^{-(k+1)}`, `(p, q, g) ≡ (α, β, γ)` one of the `57` directions and
`7`-integral shifts. If `‖tr‖ ≤ 1` then `[K : ℚ] ≤ 4` (`pos_finrank`): on the exact conic
`x + y = 1` this is `conic_closed`; otherwise no embedding is deep (Theorem 15.10) and the
images `(σx, σy)` of the embeddings are at most four points (`Con24.pos_card`). With
`neg_finrank` (`‖tr‖ > 1`) this gives the row: `[K : ℚ] ≤ 4` (`int_finrank`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.BP NahmDR.Lemma223

namespace NahmDR.Asm24

section Field

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 2000000 in
/-- **The data of an embedding** (the hypotheses of `Con24.pos_card` at `σ`). -/
theorem npt_emb {α β γ : ℕ} (hd : (α, β, γ) ∈ Ent24.dirs57)
    (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m)
    (tq pq qq gq Bq Cq rq : ℚ) {k : ℕ} (hea : tq * pq * m = ea) (heb : (1 + tq * qq) * m = eb)
    (hed : tq * gq * m = ed) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : x + y - 1 ≠ 0)
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y)))
    (hl1 : lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K)
      (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 = (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K) (Cq : K)
        (x / (1 - x)) (y / (1 - y)) j = 0)
    (ht : ‖(tq : C7)‖ = (7⁻¹ : ℝ) ^ (k + 1)) (hα : ‖(pq : C7) - (α : C7)‖ < 1)
    (hβ : ‖(qq : C7) - (β : C7)‖ < 1) (hγ : ‖(gq : C7) - (γ : C7)‖ < 1)
    (iB : ‖(Bq : C7)‖ ≤ 1) (iC : ‖(Cq : C7)‖ ≤ 1)
    (hD0 : hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
      (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hpos : ‖(tq : C7) * (rq : C7)‖ ≤ 1) (σ : K →ₐ[ℚ] PadicAlgCl 7) :
    Con24.NPt m ea eb ed (tq : C7) (pq : C7) (qq : C7) (gq : C7) (Bq : C7) (Cq : C7) (rq : C7)
      (emb σ x) (emb σ y) := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  -- units at the embedding
  have aX : ‖emb σ (x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX σ
  have aX1 : ‖emb σ (1 + x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX1 σ
  have aY : ‖emb σ (y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY σ
  have aY1 : ‖emb σ (1 + y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY1 σ
  have n1x : ‖1 - emb σ x‖ = 1 := by
    have e := congrArg (fun z => ‖emb σ z‖) h1X1
    simp only [map_mul, map_sub, map_one, norm_mul, norm_one] at e
    rw [aX1, one_mul] at e
    exact e
  have n1y : ‖1 - emb σ y‖ = 1 := by
    have e := congrArg (fun z => ‖emb σ z‖) h1Y1
    simp only [map_mul, map_sub, map_one, norm_mul, norm_one] at e
    rw [aY1, one_mul] at e
    exact e
  have nx : ‖emb σ x‖ = 1 := by
    have e := congrArg (fun z => ‖emb σ z‖) hXx
    simp only [map_mul, map_sub, map_one, norm_mul] at e
    rw [aX, n1x, one_mul] at e
    exact e.symm
  have ny : ‖emb σ y‖ = 1 := by
    have e := congrArg (fun z => ‖emb σ z‖) hYy
    simp only [map_mul, map_sub, map_one, norm_mul] at e
    rw [aY, n1y, one_mul] at e
    exact e.symm
  have mx : emb σ (x / (1 - x)) = emb σ x / (1 - emb σ x) := by
    rw [map_div₀, map_sub, map_one]
  have my : emb σ (y / (1 - y)) = emb σ y / (1 - emb σ y) := by
    rw [map_div₀, map_sub, map_one]
  -- the equations at the embedding
  have hD : emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y))) =
      hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7))
        (emb σ x / (1 - emb σ x)) (emb σ y / (1 - emb σ y)) := by
    rw [map_hessDet (emb σ), mx, my]
    simp only [map_mul, map_add, map_one, map_ratCast]
  have hlam : ∀ j : ℕ, emb σ (lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K))
        ((tq : K) * (gq : K)) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j) =
      lam ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7)) (Bq : C7)
        (Cq : C7) (emb σ x / (1 - emb σ x)) (emb σ y / (1 - emb σ y)) j := by
    intro j
    rw [map_lam (emb σ), mx, my]
    simp only [map_mul, map_add, map_one, map_ratCast]
  -- the period of the residue of `x`
  have uX1 : 1 + x / (1 - x) ≠ 0 ∧ IsIntegral ℤ (1 + x / (1 - x)) ∧
      IsIntegral ℤ (1 + x / (1 - x))⁻¹ := gX1
  have hinv : (1 + x / (1 - x))⁻¹ = 1 - x :=
    mul_left_cancel₀ uX1.1 ((mul_inv_cancel₀ uX1.1).trans h1X1.symm)
  have hi1 : IsIntegral ℤ (1 - x) := by
    rw [← hinv]
    exact uX1.2.2
  have hxi : IsIntegral ℤ x := by
    have e : x = 1 - (1 - x) := by ring
    rw [e]
    exact IsIntegral.sub isIntegral_one hi1
  -- not deep
  have hnd := (Ent24.deep_card_le_three_int hd hdeg hm tq pq qq gq Bq Cq rq hea heb hed hgen hx1
    hy1 hxy E1 E2 gX gX1 gY gY1 hl1 hl ht hα hβ hγ iB iC hD0).2 hpos σ
  refine {
    hx := nx
    h1x := n1x
    hy := ny
    h1y := n1y
    hxy := ?_
    E1 := ?_
    E2 := ?_
    hden := ?_
    hper := Per24.period_emb σ hxi
    hD0 := ?_
    hnd := ?_
    hl1 := ?_
    hl := ?_ }
  · have e : emb σ (x + y - 1) = emb σ x + emb σ y - 1 := by
      rw [map_sub, map_add, map_one]
    rw [← e]
    exact (map_ne_zero (emb σ)).mpr hxy
  · have e := congrArg (emb σ) E1
    simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
  · have e := congrArg (emb σ) E2
    simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
  · intro N1 N2 h0
    have e : emb σ (x ^ N1 * y ^ N2 - 1) = emb σ x ^ N1 * emb σ y ^ N2 - 1 := by
      simp only [map_sub, map_mul, map_one, map_zpow₀]
    have hw : x ^ N1 * y ^ N2 - 1 ≠ 0 := by
      intro h
      rw [h, map_zero (emb σ)] at e
      exact h0 e.symm
    obtain ⟨n, hn1, hn, N, hN⟩ := Ram24.val_denom_emb σ hw
    rw [e] at hN
    exact ⟨n, hn1, hn.trans hdeg, N, hN⟩
  · rw [← hD]
    exact (map_ne_zero (emb σ)).mpr hD0
  · rw [← hD]
    exact not_lt.mp hnd
  · rw [← hlam 1, hl1, map_ratCast]
  · intro j hj
    rw [← hlam j, hl j hj, map_zero]

set_option maxHeartbeats 2000000 in
/-- **Section 17 (`‖tr‖ ≤ 1`).** Integral shifts and `v(r) ≥ -v(t)`: `[K : ℚ] ≤ 4`. -/
theorem pos_finrank {α β γ : ℕ} (hd : (α, β, γ) ∈ Ent24.dirs57)
    (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m)
    (tq pq qq gq Bq Cq rq : ℚ) {k : ℕ} (hea : tq * pq * m = ea) (heb : (1 + tq * qq) * m = eb)
    (hed : tq * gq * m = ed) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y)))
    (hl1 : lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K)
      (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 = (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K) (Cq : K)
        (x / (1 - x)) (y / (1 - y)) j = 0)
    (ρ : K →+* ℝ)
    (ht : ‖(tq : C7)‖ = (7⁻¹ : ℝ) ^ (k + 1)) (hα : ‖(pq : C7) - (α : C7)‖ < 1)
    (hβ : ‖(qq : C7) - (β : C7)‖ < 1) (hγ : ‖(gq : C7) - (γ : C7)‖ < 1)
    (iB : ‖(Bq : C7)‖ ≤ 1) (iC : ‖(Cq : C7)‖ ≤ 1)
    (hD0 : hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
      (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hpos : ‖(tq : C7) * (rq : C7)‖ ≤ 1) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    exact absurd hm (by decide)
  have hpos7 : (0 : ℝ) < (7⁻¹ : ℝ) ^ (k + 1) := by positivity
  have hlt1 : (7⁻¹ : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have htq0 : tq ≠ 0 := by
    intro h
    rw [h, Rat.cast_zero, norm_zero] at ht
    exact absurd ht hpos7.ne
  have htq1 : ‖(tq : C7)‖ < 1 := by
    rw [ht]
    exact hlt1
  have iq : ‖(qq : C7)‖ ≤ 1 := Cen22.int_of_cong hβ
  -- the exact conic
  by_cases hxy : x + y - 1 = 0
  · have hne : ¬ (pq = 0 ∧ qq = 0 ∧ gq = 0) := by
      rintro ⟨hp, hq, hg⟩
      rw [hp, Rat.cast_zero, zero_sub, norm_neg] at hα
      rw [hq, Rat.cast_zero, zero_sub, norm_neg] at hβ
      rw [hg, Rat.cast_zero, zero_sub, norm_neg] at hγ
      rcases dir_ne_zero (α, β, γ) hd with h | h | h
      · have h' : ‖(α : C7)‖ = 1 := Ent24.unit_nat h
        rw [h'] at hα
        exact lt_irrefl 1 hα
      · have h' : ‖(β : C7)‖ = 1 := Ent24.unit_nat h
        rw [h'] at hβ
        exact lt_irrefl 1 hβ
      · have h' : ‖(γ : C7)‖ = 1 := Ent24.unit_nat h
        rw [h'] at hγ
        exact lt_irrefl 1 hγ
    have hb : 1 + tq * qq ≠ 0 := by
      intro h
      have h' : (tq : C7) * (qq : C7) = -1 := by
        have h2 := congrArg (fun r : ℚ => (r : C7)) h
        simp only [Rat.cast_add, Rat.cast_one, Rat.cast_mul, Rat.cast_zero] at h2
        linear_combination h2
      have h3 : ‖(tq : C7) * (qq : C7)‖ < 1 := slt_mul_right htq1 iq
      rw [h', norm_neg, norm_one] at h3
      exact lt_irrefl 1 h3
    have hxy1 : x + y = 1 := by linear_combination hxy
    exact conic_closed hm0 tq pq qq gq Bq Cq rq hea heb hed htq0 hne hb hgen hx1 hy1 hxy1 E1 E2
      gX1 gY1 ρ hD0 hl1
  -- the residues of the rational data
  obtain ⟨B0, hB0, cB⟩ := res_rat (isRat_rat Bq) iB
  obtain ⟨C0, hC0, cC⟩ := res_rat (isRat_rat Cq) iC
  obtain ⟨r, hr, cρ⟩ := res_rat ((isRat_rat tq).mul (isRat_rat rq)) hpos
  have sm : ∀ (q : ℚ) (n : ℕ), ‖(q : C7) - (n : C7)‖ < 1 → ‖(q : C7) - (n : C7)‖ ≤ 7⁻¹ := by
    intro q n h
    have e : (q : C7) - (n : C7) = ((q - n : ℚ) : C7) := by
      rw [Rat.cast_sub, Rat.cast_natCast]
    rw [e] at h ⊢
    exact Val7.rat_small h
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
  -- the images of the embeddings
  refine le_trans (finrank_le_card (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => (emb σ x, emb σ y)) ?_
    (Finset.univ.image fun σ : K →ₐ[ℚ] PadicAlgCl 7 => (emb σ x, emb σ y)) ?_) ?_
  · intro σ τ hst
    have hx : emb σ x = emb τ x := congrArg Prod.fst hst
    have hy : emb σ y = emb τ y := congrArg Prod.snd hst
    exact embedding_ext hgen hx hy
  · intro σ
    exact Finset.mem_image_of_mem _ (Finset.mem_univ σ)
  · refine Con24.pos_card hd hB0 hC0 hr (isRat_rat tq) (isRat_rat pq) (isRat_rat qq)
      (isRat_rat gq) (isRat_rat Bq) (isRat_rat Cq) ht (sm pq α hα) (sm qq β hβ) (sm gq γ hγ)
      (sm Bq B0 cB) (sm Cq C0 cC) cρ hm heaC hebC hedC _ ?_
    intro p hp
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hp
    exact npt_emb hd hdeg hm tq pq qq gq Bq Cq rq hea heb hed hgen hx1 hy1 hxy E1 E2 gX gX1 gY
      gY1 hl1 hl ht hα hβ hγ iB iC hD0 hpos σ

/-- **The row `R1.int`.** Integral shifts: `[K : ℚ] ≤ 4` (Theorem 15.12 for `v(r) < −v(t)`,
Section 17 otherwise). -/
theorem int_finrank {α β γ : ℕ} (hd : (α, β, γ) ∈ Ent24.dirs57)
    (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m)
    (tq pq qq gq Bq Cq rq : ℚ) {k : ℕ} (hea : tq * pq * m = ea) (heb : (1 + tq * qq) * m = eb)
    (hed : tq * gq * m = ed) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y)))
    (hl1 : lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K)
      (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 = (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K) (Cq : K)
        (x / (1 - x)) (y / (1 - y)) j = 0)
    (ρ : K →+* ℝ)
    (ht : ‖(tq : C7)‖ = (7⁻¹ : ℝ) ^ (k + 1)) (hα : ‖(pq : C7) - (α : C7)‖ < 1)
    (hβ : ‖(qq : C7) - (β : C7)‖ < 1) (hγ : ‖(gq : C7) - (γ : C7)‖ < 1)
    (iB : ‖(Bq : C7)‖ ≤ 1) (iC : ‖(Cq : C7)‖ ≤ 1)
    (hD0 : hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
      (x / (1 - x)) (y / (1 - y)) ≠ 0) :
    Module.finrank ℚ K ≤ 4 := by
  by_cases h : 1 < ‖(tq : C7) * (rq : C7)‖
  · exact neg_finrank hd hdeg hm tq pq qq gq Bq Cq rq hea heb hed hgen hx1 hy1 E1 E2 gX gX1 gY
      gY1 hl1 hl ρ ht hα hβ hγ iB iC hD0 h
  · exact pos_finrank hd hdeg hm tq pq qq gq Bq Cq rq hea heb hed hgen hx1 hy1 E1 E2 gX gX1 gY
      gY1 hl1 hl ρ ht hα hβ hγ iB iC hD0 (not_lt.mp h)

end Field

end NahmDR.Asm24
