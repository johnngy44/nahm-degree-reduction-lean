import NahmDR.Asm24
import NahmDR.Int24Rank
import NahmDR.Int24Neg

/-!
# Integral shifts: the negative scalar branch

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Theorem 15.12. Let
`K = ℚ(x, y)` be a number field of degree at most `41`, where `(x, y)` is a solution of the Nahm
equations of the matrix `(tp, 1 + tq; 1 + tq, tg)` with `X, 1 + X, Y, 1 + Y` global units,
`D ≠ 0`, `λ₁ = r ∈ ℚ`, `λ₂ = λ₃ = λ₄ = 0` and a real embedding; `t, p, q, g, B, C` are rational
with `‖t‖ = 7^{-(k+1)}`, `(p, q, g) ≡ (α, β, γ)` one of the `57` directions and `7`-integral
shifts. If `v(r) < -v(t)`, then `[K : ℚ] ≤ 4` (`neg_finrank`): on the exact conic `x + y = 1`
this is `conic_closed`; otherwise every embedding into `ℚ̄₇` is deep (`Cusp24.nondeep_r`,
Lemma 15.7) and there are at most three deep embeddings (`Ent24.deep_card_le_three_int`,
Theorem 15.10).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.BP

namespace NahmDR.Asm24

section Field

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 2000000 in
/-- **Theorem 15.12 (negative scalar branch).** Integral shifts and `v(r) < -v(t)`: `[K : ℚ] ≤ 4`. -/
theorem neg_finrank {α β γ : ℕ} (hd : (α, β, γ) ∈ Ent24.dirs57)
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
    (hneg : 1 < ‖(tq : C7) * (rq : C7)‖) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    exact absurd hm (by decide)
  have hpos : (0 : ℝ) < (7⁻¹ : ℝ) ^ (k + 1) := by positivity
  have hlt1 : (7⁻¹ : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have htq0 : tq ≠ 0 := by
    intro h
    rw [h, Rat.cast_zero, norm_zero] at ht
    exact absurd ht hpos.ne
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
  -- off the conic: every embedding is deep
  have hc := card_embeddings (K := K)
  have ip : ‖(pq : C7)‖ ≤ 1 := Cen22.int_of_cong hα
  have ig : ‖(gq : C7)‖ ≤ 1 := Cen22.int_of_cong hγ
  have ht0C : (tq : C7) ≠ 0 := Rat.cast_ne_zero.mpr htq0
  have hdeep : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖ := by
    intro σ
    by_contra hnd
    have hnd' := not_lt.mp hnd
    have aX : ‖emb σ (x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX σ
    have aY : ‖emb σ (y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY σ
    have hD : emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K))
          ((tq : K) * (gq : K)) (x / (1 - x)) (y / (1 - y))) =
        hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7))
          (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) := by
      rw [map_hessDet (emb σ)]
      simp only [map_mul, map_add, map_one, map_ratCast]
    have hD0' : hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7))
        ((tq : C7) * (gq : C7)) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) ≠ 0 := by
      rw [← hD]
      exact (map_ne_zero (emb σ)).mpr hD0
    rw [hD] at hnd'
    have hlc : lam ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7))
        (Bq : C7) (Cq : C7) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) 1 = (rq : C7) := by
      have h := congrArg (emb σ) hl1
      rw [map_lam (emb σ)] at h
      simp only [map_mul, map_add, map_one, map_ratCast] at h
      exact h
    have h1c : Psi ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7))
        (Bq : C7) (Cq : C7) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) 1 =
        (rq : C7) * hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7))
          ((tq : C7) * (gq : C7)) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) ^ 3 := by
      unfold Psi
      rw [hlc]
      ring
    have hle := Cusp24.nondeep_r ht0C htq1 ip iq ig iB iC aX aY.le hD0' hnd' h1c
    exact absurd hle (not_le.mpr hneg)
  have h3 := (Ent24.deep_card_le_three_int hd hdeg hm tq pq qq gq Bq Cq rq hea heb hed hgen hx1
    hy1 hxy E1 E2 gX gX1 gY gY1 hl1 hl ht hα hβ hγ iB iC hD0).1
  refine le_trans ?_ (le_trans h3 (by norm_num))
  rw [← hc, ← Finset.card_univ]
  exact Finset.card_le_card fun σ _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hdeep σ⟩

end Field

end NahmDR.Asm24
