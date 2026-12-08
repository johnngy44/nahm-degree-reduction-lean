import NahmDR.TPoleVal
import NahmDR.TPoleBal0

/-!
# The nonunit places of the τ-pole chart: the count over the number field (Section 11.24, (N))

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 11.24 and
11.28. The canonical matrix is `(1, -h; -h, τ)` with `v₇(h) = s > 0` and `v₇(τ) = -T < 0`; the
inverse shifts `J, K` and the inverse scalar `R` are rational.

* `Datum`: the standing hypotheses of the row (the data of `Units7.nonunit_embeddings_le_two'`
  with `B = J - h K`, `C = -h J + τ K`, `r = Rscalar h τ J K R`, and `[K : ℚ] ≤ 24`).
* `Datum.nonunit_le_three`, `…_four`, `…_three_int`, `…_four_balR`, `…_four_bal0`: the counts of
  `TPoleCount`, `TPoleBalR`, `TPoleBal0` for the nonunit embeddings, through
  `TPoleVal.nonunit_embeddings_le_of_count` (the degree entry and Lemma 11.18).
* `Datum.nonunit_summary`: for all rational `J, K, R` one of three cases holds.
  1. At most three nonunit embeddings.
  2. At most four, and the scalar dominates: `‖R‖ > 1, ‖J‖², ‖K‖²`.
  3. At most four, and `K` dominates: `‖K‖ > 1, ‖J‖` (the balanced case with cancellation).

  With `a = max(1, ‖J‖²) = ‖12J² - 1‖` and `e = ‖h K²‖`: if `a ≠ e`, or `a = e` without
  cancellation, the constant of the braces has norm `g = max(a, e)`, and the linear term
  decides between the bounds three and four (`nc_case`); in the second case
  `‖R‖ > 7ˢ g`. If `a = e` and `‖12J² - 1 - 12hK²‖ < a`, then `s` is even (the norms of
  rational numbers are integral powers of `7`), so `s ≥ 2`, and Proposition 11.20 applies.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Depth11 NahmDR.Chart1 NahmDR.Ncap
  NahmDR.Val7 NahmDR.Shift11 NahmDR.TPoleVal

namespace NahmDR.TPoleEmb

/-! ## Two real lemmas -/

/-- `x² ≤ 7^{-t}` gives `x ≤ 7^{-t/2}`. -/
theorem le_rpow_half {x t : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ (7 : ℝ) ^ (-t)) :
    x ≤ (7 : ℝ) ^ (-(t / 2)) := by
  have e : ((7 : ℝ) ^ (-(t / 2))) ^ 2 = (7 : ℝ) ^ (-t) := by
    rw [rpow7_npow]
    congr 1
    push_cast
    ring
  refine (pow_le_pow_iff_left₀ hx (rpow7_pos _).le (by norm_num : (2 : ℕ) ≠ 0)).mp ?_
  rw [e]
  exact h

/-- If `P g < ρ` with `P ≥ 1`, `g ≥ 1, j², k²/P`, then `ρ > 1, j², k²`. -/
theorem dominant_of {P Pi g j2 k2 ρ : ℝ} (hP : 1 ≤ P) (hPi : P * Pi = 1) (hg1 : 1 ≤ g)
    (hJg : j2 ≤ g) (hKg : Pi * k2 ≤ g) (h : P * g < ρ) : 1 < ρ ∧ j2 < ρ ∧ k2 < ρ := by
  have hg0 : 0 ≤ g := le_trans zero_le_one hg1
  have h1 : g ≤ P * g := le_mul_of_one_le_left hg0 hP
  have hk : P * (Pi * k2) = k2 := by rw [← mul_assoc, hPi, one_mul]
  have h2 : P * (Pi * k2) ≤ P * g := mul_le_mul_of_nonneg_left hKg (le_trans zero_le_one hP)
  rw [hk] at h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ## The standing hypotheses -/

/-- **The data of the τ-pole rows.** `h = M/N`, `M = 7ˢ M₀`, `τ = n/d`; the signed Nahm equations
multiplied by `2Nd`; the first coefficient equation in the inverse variables `J, K, R`; and
`[K : ℚ] ≤ 24`. -/
structure Datum (K : Type*) [Field K] [CharZero K] [FiniteDimensional ℚ K] (s M0 N M d : ℕ)
    (n : ℤ) (hq τq Bq Cq rq Jq Kq Rq : ℚ) (hp : ℤ_[7]) (x y X : K) : Prop where
  hs : 1 ≤ s
  hM0 : Nat.Coprime 7 M0
  hN : Nat.Coprime 7 N
  hM : M = 7 ^ s * M0
  hd : 0 < d
  hτ1 : n ≠ d
  hτh : n * N ^ 2 ≠ M ^ 2 * d
  hB : Bq = Jq - hq * Kq
  hC : Cq = -(hq * Jq) + τq * Kq
  hr : rq = Rscalar hq τq Jq Kq Rq
  hh : (hp : ℚ_[7]) = (hq : ℚ_[7])
  hNM : (N : ℤ_[7]) * hp = M
  hdeg : Module.finrank ℚ K ≤ 24
  hgen : Algebra.adjoin ℚ {x, y} = ⊤
  hx0 : x ≠ 0
  hy0 : y ≠ 0
  hx1 : x ≠ 1
  hy1 : y ≠ 1
  hX : X = x / (1 - x)
  E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N)
  E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N)
  hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0
  hlam : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K)

namespace Datum

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K] {s M0 N M d : ℕ} {n : ℤ}
  {hq τq Bq Cq rq Jq Kq Rq : ℚ} {hp : ℤ_[7]} {x y X : K}

theorem norm_hp (D : Datum K s M0 N M d n hq τq Bq Cq rq Jq Kq Rq hp x y X) :
    ‖hp‖ = (7 : ℝ) ^ (-(s : ℝ)) := by
  rw [← norm_ιC]
  exact Thm1114.norm_h_eq D.hM0 D.hN D.hM D.hNM

theorem hp_ne (D : Datum K s M0 N M d n hq τq Bq Cq rq Jq Kq Rq hp x y X) : hp ≠ 0 := by
  intro h0
  have h := D.norm_hp
  rw [h0, norm_zero] at h
  linarith [rpow7_pos (-(s : ℝ))]

theorem one_le_s (D : Datum K s M0 N M d n hq τq Bq Cq rq Jq Kq Rq hp x y X) : (1 : ℝ) ≤ s := by
  exact_mod_cast D.hs

/-- **From a count of values to the nonunit embeddings** (`TPoleVal`). -/
theorem le_of_count (D : Datum K s M0 N M d n hq τq Bq Cq rq Jq Kq Rq hp x y X) {n0 : ℕ}
    (hcount : ∀ (S : Finset C7) (r : ℝ), (∀ v ∈ S, ‖v‖ = r) →
      (∀ v ∈ S, v ≠ 0 ∧ ‖v‖ ≤ (7 : ℝ) ^ (-(7 / 24 : ℝ)) ∧
        ∃ Xv : C7, ‖1 + Xv‖ < 1 ∧ (-Xv) ^ N = (1 - v) ^ M ∧
        hessDet 1 (-ιC hp) (τq : C7) Xv ((1 - v) / v) ≠ 0 ∧
        lam 1 (-ιC hp) (τq : C7) ((Jq : C7) - ιC hp * (Kq : C7))
          (-(ιC hp * (Jq : C7)) + (τq : C7) * (Kq : C7)) Xv ((1 - v) / v) 1 =
          Rscalar (ιC hp) (τq : C7) (Jq : C7) (Kq : C7) (Rq : C7)) → S.card ≤ n0) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1).card ≤ n0 :=
  nonunit_embeddings_le_of_count D.hs D.hM0 D.hN D.hM D.hd D.hτ1 D.hτh hq τq Bq Cq rq Jq Kq Rq
    D.hB D.hC D.hr hp D.hh D.hNM D.hdeg D.hgen D.hx0 D.hy0 D.hx1 D.hy1 D.hX D.E1 D.E2 D.hdet
    D.hlam hcount

/-! ## The five counts -/

/-- **Regime 3**: a constant of the braces dominates. -/
theorem nonunit_le_three (D : Datum K s M0 N M d n hq τq Bq Cq rq Jq Kq Rq hp x y X)
    {T eJ eK eR μ : ℝ} (hT : 1 ≤ T) (hτ : ‖(τq : C7)‖ = (7 : ℝ) ^ (-(-T)))
    (hJ : ‖(Jq : C7)‖ ≤ (7 : ℝ) ^ (-eJ)) (hK : ‖(Kq : C7)‖ ≤ (7 : ℝ) ^ (-eK))
    (hR : ‖(Rq : C7)‖ ≤ (7 : ℝ) ^ (-eR)) (hμ0 : μ ≤ 0) (hμJ : μ ≤ 2 * eJ)
    (hμK : μ ≤ s + 2 * eK) (hlin : μ < eR + s + 7 / 24)
    (hprin : ‖12 * (Jq : C7) ^ 2 - 1 - 12 * ιC hp * (Kq : C7) ^ 2‖ = (7 : ℝ) ^ (-μ)) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1).card ≤ 3 :=
  D.le_of_count fun S r _ hS =>
    tpole_card_le_three hp D.hp_ne (τq : C7) (Jq : C7) (Kq : C7) (Rq : C7) D.one_le_s hT
      D.norm_hp hτ hJ hK hR hμ0 hμJ hμK hlin hprin D.hN D.hNM S hS

/-- **Regime 4**: the linear term of the braces dominates or ties. -/
theorem nonunit_le_four (D : Datum K s M0 N M d n hq τq Bq Cq rq Jq Kq Rq hp x y X)
    {T eJ eK eR : ℝ} (hT : 1 ≤ T) (hτ : ‖(τq : C7)‖ = (7 : ℝ) ^ (-(-T)))
    (hJ : ‖(Jq : C7)‖ ≤ (7 : ℝ) ^ (-eJ)) (hK : ‖(Kq : C7)‖ ≤ (7 : ℝ) ^ (-eK))
    (hR : ‖(Rq : C7)‖ = (7 : ℝ) ^ (-eR)) (h0 : eR + s + 7 / 24 ≤ 0)
    (hJ' : eR + s + 7 / 24 ≤ 2 * eJ) (hK' : eR + s + 7 / 24 ≤ s + 2 * eK) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1).card ≤ 4 :=
  D.le_of_count fun S r _ hS =>
    tpole_card_le_four hp D.hp_ne (τq : C7) (Jq : C7) (Kq : C7) (Rq : C7) D.one_le_s hT
      D.norm_hp hτ hJ hK hR h0 hJ' hK' D.hN D.hNM S hS

/-- **Integral `J, K, R`**: at most three nonunit embeddings. -/
theorem nonunit_le_three_int (D : Datum K s M0 N M d n hq τq Bq Cq rq Jq Kq Rq hp x y X)
    {T : ℝ} (hT : 1 ≤ T) (hτ : ‖(τq : C7)‖ = (7 : ℝ) ^ (-(-T))) (hJ : ‖(Jq : C7)‖ ≤ 1)
    (hK : ‖(Kq : C7)‖ ≤ 1) (hR : ‖(Rq : C7)‖ ≤ 1) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1).card ≤ 3 := by
  have hunit : ‖12 * (Jq : C7) ^ 2 - 1‖ = 1 := by
    have h := norm_twelve_sq_sub_one (Jq : ℚ_[7])
    rw [map_ratCast] at h
    rw [h]
    exact max_eq_left (pow_le_one₀ (norm_nonneg _) hJ)
  exact D.le_of_count fun S r _ hS =>
    tpole_card_le_three_int hp D.hp_ne (τq : C7) (Jq : C7) (Kq : C7) (Rq : C7) D.one_le_s hT
      D.norm_hp hτ hJ hK hR hunit D.hN D.hNM S hS

/-- **The balanced case, scalar dominant**. -/
theorem nonunit_le_four_balR (D : Datum K s M0 N M d n hq τq Bq Cq rq Jq Kq Rq hp x y X)
    {T eJ eK eR A : ℝ} (hs2 : (2 : ℝ) ≤ s) (hT : 1 ≤ T)
    (hτ : ‖(τq : C7)‖ = (7 : ℝ) ^ (-(-T))) (hJ : ‖(Jq : C7)‖ ≤ (7 : ℝ) ^ (-eJ))
    (hK : ‖(Kq : C7)‖ ≤ (7 : ℝ) ^ (-eK)) (hR : ‖(Rq : C7)‖ = (7 : ℝ) ^ (-eR)) (hA0 : A ≤ 0)
    (hAJ : A ≤ 2 * eJ) (hE : s + 2 * eK = A) (hRA : eR + s < A) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1).card ≤ 4 :=
  D.le_of_count fun S r _ hS =>
    tpole_card_le_four_balR hp D.hp_ne (τq : C7) (Jq : C7) (Kq : C7) (Rq : C7) hs2 hT D.norm_hp
      hτ hJ hK hR hA0 hAJ hE hRA D.hN D.hNM S hS

/-- **The balanced case with cancellation** (Proposition 11.20). -/
theorem nonunit_le_four_bal0 (D : Datum K s M0 N M d n hq τq Bq Cq rq Jq Kq Rq hp x y X)
    {T eJ eK eR A : ℝ} (hs2 : (2 : ℝ) ≤ s) (hT : 1 ≤ T)
    (hτ : ‖(τq : C7)‖ = (7 : ℝ) ^ (-(-T))) (hJ : ‖(Jq : C7)‖ ≤ (7 : ℝ) ^ (-eJ))
    (hK : ‖(Kq : C7)‖ ≤ (7 : ℝ) ^ (-eK)) (hR : ‖(Rq : C7)‖ ≤ (7 : ℝ) ^ (-eR)) (hA0 : A ≤ 0)
    (hAJ : A ≤ 2 * eJ) (hE : s + 2 * eK = A) (hRA : A ≤ eR + s)
    (hG : ‖12 * (Jq : C7) ^ 2 - 1 - 12 * ιC hp * (Kq : C7) ^ 2‖ < (7 : ℝ) ^ (-A))
    (hHK : ‖ιC hp * (Kq : C7) ^ 2‖ = (7 : ℝ) ^ (-A)) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1).card ≤ 4 :=
  D.le_of_count fun S r hr hS =>
    tpole_card_le_four_bal0 hp D.hp_ne (τq : C7) (Jq : C7) (Kq : C7) (Rq : C7) hs2 hT D.norm_hp
      hτ hJ hK hR hA0 hAJ hE hRA hG hHK D.hN D.hNM S hr hS

/-! ## The case without cancellation -/

/-- **No cancellation.** If the constant of the braces has norm `g ≥ 1, ‖J‖², ‖h K²‖`, there are
at most three nonunit embeddings, or at most four and `‖R‖ > 7ˢ g`. -/
theorem nc_case (D : Datum K s M0 N M d n hq τq Bq Cq rq Jq Kq Rq hp x y X) {T g : ℝ}
    (hT : 1 ≤ T) (hτ : ‖(τq : C7)‖ = (7 : ℝ) ^ (-(-T))) (hg1 : 1 ≤ g)
    (hJg : ‖(Jq : C7)‖ ^ 2 ≤ g) (hKg : (7 : ℝ) ^ (-(s : ℝ)) * ‖(Kq : C7)‖ ^ 2 ≤ g)
    (hG : ‖12 * (Jq : C7) ^ 2 - 1 - 12 * ιC hp * (Kq : C7) ^ 2‖ = g) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1).card ≤ 3 ∨
      ((Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1).card ≤ 4 ∧
        (7 : ℝ) ^ (s : ℝ) * g < ‖(Rq : C7)‖) := by
  obtain ⟨μ, hμ⟩ := exists_rpow7 (lt_of_lt_of_le one_pos hg1)
  have h7 : (0 : ℝ) < 7 := by norm_num
  have hμ0 : μ ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    have h1 := rpow7_lt_one hpos
    rw [← hμ] at h1
    linarith
  have hJ2 : ‖(Jq : C7)‖ ^ 2 ≤ (7 : ℝ) ^ (-μ) := by
    rw [← hμ]
    exact hJg
  have hJ : ‖(Jq : C7)‖ ≤ (7 : ℝ) ^ (-(μ / 2)) := le_rpow_half (norm_nonneg _) hJ2
  have hPP : (7 : ℝ) ^ (s : ℝ) * (7 : ℝ) ^ (-(s : ℝ)) = 1 := by
    rw [← Real.rpow_add h7]
    simp
  have hK2 : ‖(Kq : C7)‖ ^ 2 ≤ (7 : ℝ) ^ (-(μ - s)) := by
    calc ‖(Kq : C7)‖ ^ 2
        = (7 : ℝ) ^ (s : ℝ) * ((7 : ℝ) ^ (-(s : ℝ)) * ‖(Kq : C7)‖ ^ 2) := by
          rw [← mul_assoc, hPP, one_mul]
      _ ≤ (7 : ℝ) ^ (s : ℝ) * g := mul_le_mul_of_nonneg_left hKg (rpow7_pos _).le
      _ = (7 : ℝ) ^ (-(μ - s)) := by
          rw [hμ, ← Real.rpow_add h7]
          congr 1
          ring
  have hK : ‖(Kq : C7)‖ ≤ (7 : ℝ) ^ (-((μ - s) / 2)) := le_rpow_half (norm_nonneg _) hK2
  have hprin : ‖12 * (Jq : C7) ^ 2 - 1 - 12 * ιC hp * (Kq : C7) ^ 2‖ = (7 : ℝ) ^ (-μ) := by
    rw [← hμ]
    exact hG
  by_cases hR0 : (Rq : C7) = 0
  · left
    have hR : ‖(Rq : C7)‖ ≤ (7 : ℝ) ^ (-(μ - s)) := by
      rw [hR0, norm_zero]
      exact (rpow7_pos _).le
    exact D.nonunit_le_three hT hτ hJ hK hR hμ0 (by linarith) (by linarith) (by linarith) hprin
  · have hR : ‖(Rq : C7)‖ = (7 : ℝ) ^ (-val (Rq : C7)) := norm_eq_rpow_val hR0
    rcases lt_or_ge μ (val (Rq : C7) + s + 7 / 24) with hlt | hge
    · left
      exact D.nonunit_le_three hT hτ hJ hK hR.le hμ0 (by linarith) (by linarith) hlt hprin
    · right
      refine ⟨D.nonunit_le_four hT hτ hJ hK hR (by linarith) (by linarith) (by linarith), ?_⟩
      rw [hR, hμ, ← Real.rpow_add h7]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

/-! ## All rational `J, K, R` -/

set_option maxHeartbeats 1000000 in
/-- **The nonunit count for all rational `J, K, R`** (Section 11.24 (N), Proposition 11.20):
at most three nonunit embeddings; or at most four with `‖R‖ > 1, ‖J‖², ‖K‖²`; or at most four
with `‖K‖ > 1, ‖J‖`. -/
theorem nonunit_summary (D : Datum K s M0 N M d n hq τq Bq Cq rq Jq Kq Rq hp x y X) {T : ℝ}
    (hT : 1 ≤ T) (hτ : ‖(τq : C7)‖ = (7 : ℝ) ^ (-(-T))) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1).card ≤ 3 ∨
      ((Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1).card ≤ 4 ∧
        1 < ‖(Rq : C7)‖ ∧ ‖(Jq : C7)‖ ^ 2 < ‖(Rq : C7)‖ ∧ ‖(Kq : C7)‖ ^ 2 < ‖(Rq : C7)‖) ∨
      ((Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1).card ≤ 4 ∧
        1 < ‖(Kq : C7)‖ ∧ ‖(Jq : C7)‖ < ‖(Kq : C7)‖) := by
  have h7 : (0 : ℝ) < 7 := by norm_num
  have nh : ‖ιC hp‖ = (7 : ℝ) ^ (-(s : ℝ)) := Thm1114.norm_h_eq D.hM0 D.hN D.hM D.hNM
  have hs1 : (1 : ℝ) ≤ s := D.one_le_s
  have hP1 : (1 : ℝ) ≤ (7 : ℝ) ^ (s : ℝ) := Real.one_le_rpow (by norm_num) (by linarith)
  have hPP : (7 : ℝ) ^ (s : ℝ) * (7 : ℝ) ^ (-(s : ℝ)) = 1 := by
    rw [← Real.rpow_add h7]
    simp
  -- the two constants of the braces
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = max 1 (‖(Jq : C7)‖ ^ 2) := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by
    rw [ha]
    exact le_max_left _ _
  have haJ : ‖(Jq : C7)‖ ^ 2 ≤ a := by
    rw [ha]
    exact le_max_right _ _
  have F1 : ‖12 * (Jq : C7) ^ 2 - 1‖ = a := by
    have h := norm_twelve_sq_sub_one (Jq : ℚ_[7])
    rw [map_ratCast] at h
    rw [ha]
    exact h
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (7 : ℝ) ^ (-(s : ℝ)) * ‖(Kq : C7)‖ ^ 2 := ⟨_, rfl⟩
  have F2 : ‖ιC hp * (Kq : C7) ^ 2‖ = e := by rw [he, norm_mul, nh, norm_pow]
  have F3 : ‖-(12 * ιC hp * (Kq : C7) ^ 2)‖ = e := by
    rw [norm_neg, mul_assoc, norm_mul, C7.norm_twelve, one_mul]
    exact F2
  have eG : 12 * (Jq : C7) ^ 2 - 1 - 12 * ιC hp * (Kq : C7) ^ 2 =
      (12 * (Jq : C7) ^ 2 - 1) + -(12 * ιC hp * (Kq : C7) ^ 2) := by ring
  have dom : ∀ g : ℝ, 1 ≤ g → ‖(Jq : C7)‖ ^ 2 ≤ g → e ≤ g →
      (7 : ℝ) ^ (s : ℝ) * g < ‖(Rq : C7)‖ →
      1 < ‖(Rq : C7)‖ ∧ ‖(Jq : C7)‖ ^ 2 < ‖(Rq : C7)‖ ∧ ‖(Kq : C7)‖ ^ 2 < ‖(Rq : C7)‖ := by
    intro g hg1 hJg hKg h
    have hKg' : (7 : ℝ) ^ (-(s : ℝ)) * ‖(Kq : C7)‖ ^ 2 ≤ g := by
      rw [← he]
      exact hKg
    exact dominant_of hP1 hPP hg1 hJg hKg' h
  -- without cancellation
  have nc : ∀ g : ℝ, 1 ≤ g → ‖(Jq : C7)‖ ^ 2 ≤ g → e ≤ g →
      ‖12 * (Jq : C7) ^ 2 - 1 - 12 * ιC hp * (Kq : C7) ^ 2‖ = g →
      ((Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1).card ≤ 3 ∨
        ((Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1).card ≤ 4 ∧
          1 < ‖(Rq : C7)‖ ∧ ‖(Jq : C7)‖ ^ 2 < ‖(Rq : C7)‖ ∧
          ‖(Kq : C7)‖ ^ 2 < ‖(Rq : C7)‖) ∨
        ((Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1).card ≤ 4 ∧
          1 < ‖(Kq : C7)‖ ∧ ‖(Jq : C7)‖ < ‖(Kq : C7)‖)) := by
    intro g hg1 hJg hKg hG
    have hKg' : (7 : ℝ) ^ (-(s : ℝ)) * ‖(Kq : C7)‖ ^ 2 ≤ g := by
      rw [← he]
      exact hKg
    rcases D.nc_case hT hτ hg1 hJg hKg' hG with h3 | ⟨h4, hR⟩
    · exact Or.inl h3
    · exact Or.inr (Or.inl ⟨h4, dom g hg1 hJg hKg hR⟩)
  rcases lt_trichotomy e a with hlt | heq | hgt
  · -- the constant `12J² - 1` dominates
    have hy : ‖-(12 * ιC hp * (Kq : C7) ^ 2)‖ < a := by
      rw [F3]
      exact hlt
    have hG : ‖12 * (Jq : C7) ^ 2 - 1 - 12 * ιC hp * (Kq : C7) ^ 2‖ = a := by
      rw [eG]
      exact tp_eq_add F1 hy
    exact nc a ha1 haJ hlt.le hG
  · -- the balanced case `a = e`
    have hy : ‖-(12 * ιC hp * (Kq : C7) ^ 2)‖ ≤ a := by
      rw [F3]
      exact heq.le
    have hGle : ‖12 * (Jq : C7) ^ 2 - 1 - 12 * ιC hp * (Kq : C7) ^ 2‖ ≤ a := by
      rw [eG]
      exact tp_add_le F1.le hy
    rcases eq_or_lt_of_le hGle with hGe | hGl
    · exact nc a ha1 haJ heq.le hGe
    -- cancellation
    obtain ⟨A, hA⟩ := exists_rpow7 (lt_of_lt_of_le one_pos ha1)
    have hA0 : A ≤ 0 := by
      by_contra hpos
      push_neg at hpos
      have h1 := rpow7_lt_one hpos
      rw [← hA] at h1
      linarith
    have hK0 : Kq ≠ 0 := by
      intro h0
      have he0 := he
      rw [h0, Rat.cast_zero, norm_zero] at he0
      have hz : e = 0 := by
        rw [he0]
        ring
      linarith
    obtain ⟨kK, hkK⟩ := val_rat hK0
    have nK : ‖(Kq : C7)‖ = (7 : ℝ) ^ (-(kK : ℝ)) := by
      rw [norm_eq_rpow_val (rat_ne_zero hK0), hkK]
    have he' : e = (7 : ℝ) ^ (-((s : ℝ) + 2 * (kK : ℝ))) := by
      rw [he, nK, rpow7_npow, ← Real.rpow_add h7]
      congr 1
      push_cast
      ring
    -- `s` is even
    have hint : ∃ z : ℤ, (s : ℝ) + 2 * (kK : ℝ) = 2 * (z : ℝ) := by
      rcases le_total (‖(Jq : C7)‖ ^ 2) 1 with hJ1 | hJ1
      · refine ⟨0, ?_⟩
        have e1 : a = 1 := by
          rw [ha]
          exact max_eq_left hJ1
        have e2 : (7 : ℝ) ^ (-((s : ℝ) + 2 * (kK : ℝ))) = (7 : ℝ) ^ (0 : ℝ) := by
          rw [← he', heq, e1, Real.rpow_zero]
        have e3 := rpow7_inj e2
        rw [Int.cast_zero]
        linarith
      · have e1 : a = ‖(Jq : C7)‖ ^ 2 := by
          rw [ha]
          exact max_eq_right hJ1
        have hJ0 : Jq ≠ 0 := by
          intro h0
          rw [h0, Rat.cast_zero, norm_zero] at hJ1
          norm_num at hJ1
        obtain ⟨kJ, hkJ⟩ := val_rat hJ0
        have nJ : ‖(Jq : C7)‖ = (7 : ℝ) ^ (-(kJ : ℝ)) := by
          rw [norm_eq_rpow_val (rat_ne_zero hJ0), hkJ]
        refine ⟨kJ, ?_⟩
        have e2 : (7 : ℝ) ^ (-((s : ℝ) + 2 * (kK : ℝ))) =
            (7 : ℝ) ^ (-(((2 : ℕ) : ℝ) * (kJ : ℝ))) := by
          rw [← he', heq, e1, nJ, rpow7_npow]
        have e3 := rpow7_inj e2
        rw [Nat.cast_ofNat] at e3
        linarith
    have hs2 : (2 : ℝ) ≤ s := by
      obtain ⟨z, hz⟩ := hint
      have hzi : (s : ℤ) + 2 * kK = 2 * z := by exact_mod_cast hz
      have h1 := D.hs
      have h2 : 2 ≤ s := by omega
      exact_mod_cast h2
    -- the exponents of the balanced case
    have hJ2 : ‖(Jq : C7)‖ ^ 2 ≤ (7 : ℝ) ^ (-A) := by
      rw [← hA]
      exact haJ
    have hJ : ‖(Jq : C7)‖ ≤ (7 : ℝ) ^ (-(A / 2)) := le_rpow_half (norm_nonneg _) hJ2
    have hKa : ‖(Kq : C7)‖ ^ 2 = (7 : ℝ) ^ (s : ℝ) * a := by
      rw [← heq, he, ← mul_assoc, hPP, one_mul]
    have hKe : ‖(Kq : C7)‖ ^ 2 = (7 : ℝ) ^ (-(A - s)) := by
      rw [hKa, hA, ← Real.rpow_add h7]
      congr 1
      ring
    have hK : ‖(Kq : C7)‖ ≤ (7 : ℝ) ^ (-((A - s) / 2)) := le_rpow_half (norm_nonneg _) hKe.le
    have hHK : ‖ιC hp * (Kq : C7) ^ 2‖ = (7 : ℝ) ^ (-A) := by rw [F2, heq, hA]
    have hG' : ‖12 * (Jq : C7) ^ 2 - 1 - 12 * ιC hp * (Kq : C7) ^ 2‖ < (7 : ℝ) ^ (-A) := by
      rw [← hA]
      exact hGl
    -- `K` dominates `1` and `J`
    have hK1 : 1 < ‖(Kq : C7)‖ ∧ ‖(Jq : C7)‖ < ‖(Kq : C7)‖ := by
      have h7s : (1 : ℝ) < (7 : ℝ) ^ (s : ℝ) := Real.one_lt_rpow (by norm_num) (by linarith)
      have ha0 : 0 < a := lt_of_lt_of_le one_pos ha1
      have hlt : a < ‖(Kq : C7)‖ ^ 2 := by
        rw [hKa]
        calc a = 1 * a := (one_mul a).symm
          _ < (7 : ℝ) ^ (s : ℝ) * a := mul_lt_mul_of_pos_right h7s ha0
      refine ⟨?_, ?_⟩
      · by_contra hle
        push_neg at hle
        have h2 : ‖(Kq : C7)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hle
        linarith
      · exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _)
          (by norm_num : (2 : ℕ) ≠ 0)).mp (lt_of_le_of_lt haJ hlt)
    by_cases hR0 : (Rq : C7) = 0
    · have hR : ‖(Rq : C7)‖ ≤ (7 : ℝ) ^ (-(A - s)) := by
        rw [hR0, norm_zero]
        exact (rpow7_pos _).le
      exact Or.inr (Or.inr ⟨D.nonunit_le_four_bal0 hs2 hT hτ hJ hK hR hA0 (by linarith)
        (by linarith) (by linarith) hG' hHK, hK1⟩)
    · have hR : ‖(Rq : C7)‖ = (7 : ℝ) ^ (-val (Rq : C7)) := norm_eq_rpow_val hR0
      rcases lt_or_ge (val (Rq : C7) + s) A with hlt | hge
      · -- the scalar dominates
        have hdomR : (7 : ℝ) ^ (s : ℝ) * a < ‖(Rq : C7)‖ := by
          rw [hR, hA, ← Real.rpow_add h7]
          exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        exact Or.inr (Or.inl ⟨D.nonunit_le_four_balR hs2 hT hτ hJ hK hR hA0 (by linarith)
          (by linarith) hlt, dom a ha1 haJ heq.le hdomR⟩)
      · exact Or.inr (Or.inr ⟨D.nonunit_le_four_bal0 hs2 hT hτ hJ hK hR.le hA0 (by linarith)
          (by linarith) hge hG' hHK, hK1⟩)
  · -- the constant `12 h K²` dominates
    have hx : ‖12 * (Jq : C7) ^ 2 - 1‖ < e := by
      rw [F1]
      exact hgt
    have hG : ‖12 * (Jq : C7) ^ 2 - 1 - 12 * ιC hp * (Kq : C7) ^ 2‖ = e := by
      rw [eG]
      exact tp_add_eq hx F3
    exact nc e (ha1.trans hgt.le) (haJ.trans hgt.le) le_rfl hG

end Datum

end NahmDR.TPoleEmb
