import NahmDR.LUAsm
import NahmDR.Thm248

/-!
# Rows `R3.int` and `R3.pole`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 11.29–11.47
and 21: the canonical matrix `(1 −h; −h τ)` with `h ≡ τ ≡ 1` at `7`, `h ≠ 1`, `τ ≠ 1`, with only
the two global units `X`, `y`; Table 6 gives the caps two.

The paper treats these rows by a separate analysis (shallow exclusion, deep entry through a
ramified logarithm layer, the five centres, the flat families). Here they are reduced to the
zero-cubic chart of Section 24: the reflection `J` takes the matrix to `(0 h; h 1 − τ)`, with
residue `A₀ = (0 1; 1 0)` and `a = 0` exactly. The proofs of Section 24 (shift poles) and of
row `R1.int` (integral shifts) use the four global units only through the local units at every
embedding and the integrality of `x`, except for the norm step of Section 24.19 at the boundary
pairs; with `a = 0` the only boundary pair left is `((0 : 0 : 1), 0)`, where the supports have
degree at most two (`BP.bp_count`), as in Section 11.39 of the paper. The local-unit copies are
in `LUBP.lean`, `LUEnt.lean`, `LUAsm.lean`.

* `zero_cubic_le0L`, `zero_cubic_pole0L`: Theorem 24.8 with local units, `a = 0` or `d = 0`,
  `b ≠ 1`;
* `zero_cubic_int0L`: row `R1.int` with local units and `b ≠ 1`;
* **`r3_finrank`**: `[K : ℚ] ≤ 4` for the rows `R3.int` and `R3.pole` (every rational shift and
  scalar).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.BP

namespace NahmDR.Asm24

section R3

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 1000000 in
/-- **Theorem 24.8 for `A ≡ A₀` with local units, `a = 0` or `d = 0`, `b ≠ 1`, when
`‖B‖ ≤ ‖C‖`** (rows `R3`): `pair_finrank0L` in the chart of `normalize`. -/
theorem zero_cubic_le0L (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ}
    (hm : Nat.Coprime 7 m) (aq bq dq Bq Cq rq : ℚ) (hea : aq * m = ea) (heb : bq * m = eb)
    (hed : dq * m = ed) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (x / (1 - x))‖ = 1) (gX1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + x / (1 - x))‖ = 1)
    (gY : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (y / (1 - y))‖ = 1) (gY1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + y / (1 - y))‖ = 1) (hxi : IsIntegral ℤ x)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (ρ : K →+* ℝ) (na : ‖(aq : C7)‖ < 1) (nb : ‖(bq : C7) - 1‖ < 1) (nd : ‖(dq : C7)‖ < 1)
    (hpole : 7 ≤ ‖(Cq : C7)‖) (hBC : ‖(Bq : C7)‖ ≤ ‖(Cq : C7)‖)
    (hD0 : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (had : aq = 0 ∨ dq = 0) (hb1 : bq ≠ 1) :
    Module.finrank ℚ K ≤ 4 := by
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    exact absurd hm (by decide)
  have hcen : ¬ (aq = 0 ∧ bq = 1 ∧ dq = 0) := fun h => hb1 h.2.1
  -- the chart of the matrix
  obtain ⟨tq, pq, qq, gq, k, α, β, γ, ha, hb, hd', hdm, ht, hα, hβ, hγ⟩ :=
    normalize na nb nd hcen
  -- the shift
  have hCpos : (0 : ℝ) < ‖(Cq : C7)‖ := lt_of_lt_of_le (by norm_num) hpole
  have hCC : (Cq : C7) ≠ 0 := norm_pos_iff.mp hCpos
  have hC0 : Cq ≠ 0 := by
    intro h
    rw [h, Rat.cast_zero] at hCC
    exact hCC rfl
  have hθ : ‖(Cq : C7)⁻¹‖ * ‖(Cq : C7)‖ = 1 := by
    rw [← norm_mul, inv_mul_cancel₀ hCC, norm_one]
  have h7 : ‖(Cq : C7)⁻¹‖ * 7 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hpole (norm_nonneg _)).trans hθ.le
  have hτ : ‖(Cq : C7)⁻¹‖ < 1 := by linarith
  have iB : ‖(Cq : C7)⁻¹ * (Bq : C7)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hBC (norm_nonneg _)).trans hθ.le
  obtain ⟨u, hu, hB⟩ :=
    Lemma223.res_rat ((Lemma223.isRat_rat Cq).inv.mul (Lemma223.isRat_rat Bq)) iB
  -- the data in the chart
  have hea' : tq * pq * m = ea := by
    rw [← ha]
    exact hea
  have heb' : (1 + tq * qq) * m = eb := by
    rw [← hb]
    exact heb
  have hed' : tq * gq * m = ed := by
    rw [← hd']
    exact hed
  have ca : (aq : K) = (tq : K) * (pq : K) := by rw [ha, Rat.cast_mul]
  have cb : (bq : K) = 1 + (tq : K) * (qq : K) := by
    rw [hb, Rat.cast_add, Rat.cast_one, Rat.cast_mul]
  have cd : (dq : K) = (tq : K) * (gq : K) := by rw [hd', Rat.cast_mul]
  rw [ca, cb, cd] at hl1 hD0
  have hl' : ∀ j ∈ [2, 3, 4], lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K))
      ((tq : K) * (gq : K)) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0 := by
    intro j hj
    have h := hl j hj
    rw [ca, cb, cd] at h
    exact h
  have htq0 : tq ≠ 0 := by
    intro h
    have hpos : (0 : ℝ) < (7⁻¹ : ℝ) ^ (k + 1) := by positivity
    rw [h, Rat.cast_zero, norm_zero] at ht
    exact absurd ht hpos.ne
  have hpg : pq = 0 ∨ gq = 0 := by
    rcases had with h | h
    · left
      rw [ha] at h
      exact (mul_eq_zero.mp h).resolve_left htq0
    · right
      rw [hd'] at h
      exact (mul_eq_zero.mp h).resolve_left htq0
  have hqne : tq * qq ≠ 0 := fun h => hb1 (by rw [hb, h, add_zero])
  exact pair_finrank0L hdm hu hdeg hm tq pq qq gq Bq Cq rq hea' heb' hed' hC0 hgen hx1 hy1 E1 E2
    gX gX1 gY gY1 hxi hl1 hl' ρ ht hα hβ hγ hτ hB hD0 hpg hqne


set_option maxHeartbeats 1000000 in
/-- **Row `R1.int` for the residue `A₀` with local units and `b ≠ 1`** (rows `R3.int`):
`int_finrankL` in the chart of `normalize`. -/
theorem zero_cubic_int0L (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ}
    (hm : Nat.Coprime 7 m) (aq bq dq Bq Cq rq : ℚ) (hea : aq * m = ea) (heb : bq * m = eb)
    (hed : dq * m = ed) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (x / (1 - x))‖ = 1) (gX1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + x / (1 - x))‖ = 1)
    (gY : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (y / (1 - y))‖ = 1) (gY1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + y / (1 - y))‖ = 1) (hxi : IsIntegral ℤ x)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (ρ : K →+* ℝ) (na : ‖(aq : C7)‖ < 1) (nb : ‖(bq : C7) - 1‖ < 1) (nd : ‖(dq : C7)‖ < 1)
    (iB : ‖(Bq : C7)‖ ≤ 1) (iC : ‖(Cq : C7)‖ ≤ 1)
    (hD0 : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hb1 : bq ≠ 1) :
    Module.finrank ℚ K ≤ 4 := by
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    exact absurd hm (by decide)
  have hcen : ¬ (aq = 0 ∧ bq = 1 ∧ dq = 0) := fun h => hb1 h.2.1
  -- the chart of the matrix
  obtain ⟨tq, pq, qq, gq, k, α, β, γ, ha, hb, hd', hdm, ht, hα, hβ, hγ⟩ :=
    normalize na nb nd hcen
  have hea' : tq * pq * m = ea := by
    rw [← ha]
    exact hea
  have heb' : (1 + tq * qq) * m = eb := by
    rw [← hb]
    exact heb
  have hed' : tq * gq * m = ed := by
    rw [← hd']
    exact hed
  have ca : (aq : K) = (tq : K) * (pq : K) := by rw [ha, Rat.cast_mul]
  have cb : (bq : K) = 1 + (tq : K) * (qq : K) := by
    rw [hb, Rat.cast_add, Rat.cast_one, Rat.cast_mul]
  have cd : (dq : K) = (tq : K) * (gq : K) := by rw [hd', Rat.cast_mul]
  rw [ca, cb, cd] at hl1 hD0
  have hl' : ∀ j ∈ [2, 3, 4], lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K))
      ((tq : K) * (gq : K)) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0 := by
    intro j hj
    have h := hl j hj
    rw [ca, cb, cd] at h
    exact h
  exact int_finrankL hdm hdeg hm tq pq qq gq Bq Cq rq hea' heb' hed' hgen hx1 hy1 E1 E2 gX gX1
    gY gY1 hxi hl1 hl' ρ ht hα hβ hγ iB iC hD0


/-- A rational number is `7`-integral or has a pole at `7`. -/
theorem rat_le_one_or_seven_le (q : ℚ) : ‖(q : C7)‖ ≤ 1 ∨ 7 ≤ ‖(q : C7)‖ := by
  by_cases h : ‖(q : C7)‖ ≤ 1
  · exact Or.inl h
  · right
    have h1 : 1 < ‖(q : C7)‖ := not_le.mp h
    have hq0 : (q : C7) ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hinv : ‖((q⁻¹ : ℚ) : C7)‖ < 1 := by
      rw [Rat.cast_inv, norm_inv]
      exact inv_lt_one_of_one_lt₀ h1
    have h2 := Val7.rat_small hinv
    rw [Rat.cast_inv] at h2
    exact seven_le_of_inv hq0 h2

set_option maxHeartbeats 1000000 in
/-- **Theorem 24.8 for `A ≡ A₀` with local units, `a = 0` or `d = 0` and `b ≠ 1`** (rows
`R3.pole`); for `‖B‖ > ‖C‖` the coordinates are exchanged. -/
theorem zero_cubic_pole0L (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ}
    (hm : Nat.Coprime 7 m) (aq bq dq Bq Cq rq : ℚ) (hea : aq * m = ea) (heb : bq * m = eb)
    (hed : dq * m = ed) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (x / (1 - x))‖ = 1)
    (gX1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + x / (1 - x))‖ = 1)
    (gY : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (y / (1 - y))‖ = 1)
    (gY1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + y / (1 - y))‖ = 1)
    (hxi : IsIntegral ℤ x) (hyi : IsIntegral ℤ y)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (ρ : K →+* ℝ) (na : ‖(aq : C7)‖ < 1) (nb : ‖(bq : C7) - 1‖ < 1) (nd : ‖(dq : C7)‖ < 1)
    (hpole : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖)
    (hD0 : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (had : aq = 0 ∨ dq = 0) (hb1 : bq ≠ 1) :
    Module.finrank ℚ K ≤ 4 := by
  by_cases hBC : ‖(Bq : C7)‖ ≤ ‖(Cq : C7)‖
  · have hC7 : 7 ≤ ‖(Cq : C7)‖ := by
      rw [max_eq_right hBC] at hpole
      exact hpole
    exact zero_cubic_le0L hdeg hm aq bq dq Bq Cq rq hea heb hed hgen hx1 hy1 E1 E2 gX gX1 gY gY1
      hxi hl1 hl ρ na nb nd hC7 hBC hD0 had hb1
  · -- the eighth shift direction: exchange the coordinates
    have hlt : ‖(Cq : C7)‖ < ‖(Bq : C7)‖ := not_le.mp hBC
    have hB7 : 7 ≤ ‖(Bq : C7)‖ := by
      rw [max_eq_left hlt.le] at hpole
      exact hpole
    have hgen' : Algebra.adjoin ℚ {y, x} = ⊤ := by
      rw [Set.pair_comm]
      exact hgen
    have E1' : (1 - y) ^ m = y ^ ed * x ^ eb := by
      rw [mul_comm]
      exact E2
    have E2' : (1 - x) ^ m = y ^ eb * x ^ ea := by
      rw [mul_comm]
      exact E1
    have hl1' : lam (dq : K) (bq : K) (aq : K) (Cq : K) (Bq : K) (y / (1 - y)) (x / (1 - x)) 1 =
        (rq : K) := by
      rw [lam_swap]
      exact hl1
    have hl' : ∀ j ∈ [2, 3, 4], lam (dq : K) (bq : K) (aq : K) (Cq : K) (Bq : K) (y / (1 - y))
        (x / (1 - x)) j = 0 := by
      intro j hj
      rw [lam_swap]
      exact hl j hj
    have hD0' : hessDet (dq : K) (bq : K) (aq : K) (y / (1 - y)) (x / (1 - x)) ≠ 0 := by
      rw [hessDet_swap]
      exact hD0
    exact zero_cubic_le0L hdeg hm dq bq aq Cq Bq rq hed heb hea hgen' hy1 hx1 E1' E2' gY gY1 gX
      gX1 hyi hl1' hl' ρ nd nb na hB7 hlt.le hD0' had.symm hb1

set_option maxHeartbeats 1000000 in
/-- **Rows `R3.int` and `R3.pole`** (Sections 11.29–11.47, through Section 24 and row `R1.int`).
Let `K = ℚ(x, y)` be a number field of degree at most `41` with a real embedding, `(x, y)` a
solution of the Nahm equations of the rational matrix `(1 b; b d)` (`a = 1` exactly, cleared with
`m` prime to `7`), `b ≡ −1`, `d ≡ 1` at `7`, `b ≠ −1`, with `D ≠ 0`, `λ₁ = r ∈ ℚ`,
`λ₂ = λ₃ = λ₄ = 0` and rational shifts. Assume the local units `x, 1 − x, y, 1 − y` at every
embedding into `ℚ̄₇` (in the form `‖σ X‖ = ‖σ (1 + X)‖ = ‖σ Y‖ = ‖σ (1 + Y)‖ = 1`) and that
`1/x`, `1/y` are integral. Then `[K : ℚ] ≤ 4`. The reflection `J` gives the zero-cubic chart
with `a = 0` exactly: for integral shifts `zero_cubic_int0L` (row `R1.int` with local units), for
a shift pole `zero_cubic_pole0L`. In the canonical route `X` and `y` are global units, which
gives the integrality of `1/x = 1 + 1/X` and `1/y`. -/
theorem r3_finrank (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ}
    (hm : Nat.Coprime 7 m) (aq bq dq Bq Cq rq : ℚ) (hea : aq * m = ea) (heb : bq * m = eb)
    (hed : dq * m = ed) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (x / (1 - x))‖ = 1)
    (gX1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + x / (1 - x))‖ = 1)
    (gY : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (y / (1 - y))‖ = 1)
    (gY1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + y / (1 - y))‖ = 1)
    (hxi : IsIntegral ℤ x⁻¹) (hyi : IsIntegral ℤ y⁻¹)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (ρ : K →+* ℝ) (ha1 : aq = 1) (nb : ‖(bq : C7) + 1‖ < 1) (nd : ‖(dq : C7) - 1‖ < 1)
    (hbm1 : bq ≠ -1)
    (hD0 : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0) :
    Module.finrank ℚ K ≤ 4 := by
  have hxi1 : x⁻¹ ≠ 1 := fun h => hx1 (inv_eq_one.mp h)
  have hyi1 : y⁻¹ ≠ 1 := fun h => hy1 (inv_eq_one.mp h)
  -- the reflected point and its local units
  have eX : x⁻¹ / (1 - x⁻¹) = -1 - x / (1 - x) := refl_point hx0 hx1
  have eY : y⁻¹ / (1 - y⁻¹) = -1 - y / (1 - y) := refl_point hy0 hy1
  have gX' : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (x⁻¹ / (1 - x⁻¹))‖ = 1 := by
    intro σ
    have e : -1 - x / (1 - x) = -(1 + x / (1 - x)) := by ring
    rw [eX, e, map_neg, norm_neg]
    exact gX1 σ
  have gX1' : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + x⁻¹ / (1 - x⁻¹))‖ = 1 := by
    intro σ
    have e : 1 + (-1 - x / (1 - x)) = -(x / (1 - x)) := by ring
    rw [eX, e, map_neg, norm_neg]
    exact gX σ
  have gY' : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (y⁻¹ / (1 - y⁻¹))‖ = 1 := by
    intro σ
    have e : -1 - y / (1 - y) = -(1 + y / (1 - y)) := by ring
    rw [eY, e, map_neg, norm_neg]
    exact gY1 σ
  have gY1' : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 + y⁻¹ / (1 - y⁻¹))‖ = 1 := by
    intro σ
    have e : 1 + (-1 - y / (1 - y)) = -(y / (1 - y)) := by ring
    rw [eY, e, map_neg, norm_neg]
    exact gY σ
  -- the reflected matrix and its Nahm equations, with the denominator `2m`
  have hm' : Nat.Coprime 7 (2 * m) := Nat.Coprime.mul_right (by decide) hm
  have hea' : (1 - aq) * ((2 * m : ℕ) : ℚ) = ((2 * ((m : ℤ) - ea) : ℤ) : ℚ) := by
    push_cast
    linear_combination (-2 : ℚ) * hea
  have heb' : (-bq) * ((2 * m : ℕ) : ℚ) = ((-(2 * eb) : ℤ) : ℚ) := by
    push_cast
    linear_combination (-2 : ℚ) * heb
  have hed' : (1 - dq) * ((2 * m : ℕ) : ℚ) = ((2 * ((m : ℤ) - ed) : ℤ) : ℚ) := by
    push_cast
    linear_combination (-2 : ℚ) * hed
  have E1' : (1 - x⁻¹) ^ (2 * m) = x⁻¹ ^ (2 * ((m : ℤ) - ea)) * y⁻¹ ^ (-(2 * eb)) :=
    nahm_reflect hx0 hy0 E1
  have E2' : (1 - y⁻¹) ^ (2 * m) = x⁻¹ ^ (-(2 * eb)) * y⁻¹ ^ (2 * ((m : ℤ) - ed)) := by
    have E2s : (1 - y) ^ m = y ^ ed * x ^ eb := by
      rw [mul_comm]
      exact E2
    exact (nahm_reflect hy0 hx0 E2s).trans (mul_comm _ _)
  -- the casts
  have c1 : ((1 - aq : ℚ) : K) = 1 - (aq : K) := by rw [Rat.cast_sub, Rat.cast_one]
  have c2 : ((-bq : ℚ) : K) = -(bq : K) := Rat.cast_neg bq
  have c3 : ((1 - dq : ℚ) : K) = 1 - (dq : K) := by rw [Rat.cast_sub, Rat.cast_one]
  have c4 : ((1 / 2 - Bq : ℚ) : K) = 1 / 2 - (Bq : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have c5 : ((1 / 2 - Cq : ℚ) : K) = 1 / 2 - (Cq : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have c6 : ((1 / 6 - rq : ℚ) : K) = 1 / 6 - (rq : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  -- the coefficients and the determinant
  have hl1' : lam ((1 - aq : ℚ) : K) ((-bq : ℚ) : K) ((1 - dq : ℚ) : K) ((1 / 2 - Bq : ℚ) : K)
      ((1 / 2 - Cq : ℚ) : K) (x⁻¹ / (1 - x⁻¹)) (y⁻¹ / (1 - y⁻¹)) 1 = ((1 / 6 - rq : ℚ) : K) := by
    rw [eX, eY, c1, c2, c3, c4, c5, c6, lam_reflect_one, hl1]
  have hl' : ∀ j ∈ [2, 3, 4], lam ((1 - aq : ℚ) : K) ((-bq : ℚ) : K) ((1 - dq : ℚ) : K)
      ((1 / 2 - Bq : ℚ) : K) ((1 / 2 - Cq : ℚ) : K) (x⁻¹ / (1 - x⁻¹)) (y⁻¹ / (1 - y⁻¹)) j =
      0 := by
    intro j hj
    have hj1 : j ≠ 1 := by
      intro h
      rw [h] at hj
      exact absurd hj (by decide)
    rw [eX, eY, c1, c2, c3, c4, c5, lam_reflect_ne_one hj1, hl j hj, mul_zero]
  have hD0' : hessDet ((1 - aq : ℚ) : K) ((-bq : ℚ) : K) ((1 - dq : ℚ) : K) (x⁻¹ / (1 - x⁻¹))
      (y⁻¹ / (1 - y⁻¹)) ≠ 0 := by
    rw [eX, eY, c1, c2, c3, hessDet_reflect]
    exact hD0
  -- the residues at `7`
  have na' : ‖((1 - aq : ℚ) : C7)‖ < 1 := by
    rw [ha1, sub_self, Rat.cast_zero, norm_zero]
    norm_num
  have nb' : ‖((-bq : ℚ) : C7) - 1‖ < 1 := by
    have e : ((-bq : ℚ) : C7) - 1 = -((bq : C7) + 1) := by
      rw [Rat.cast_neg]
      ring
    rw [e, norm_neg]
    exact nb
  have nd' : ‖((1 - dq : ℚ) : C7)‖ < 1 := by
    rw [Rat.cast_sub, Rat.cast_one, norm_sub_rev]
    exact nd
  -- the shape of the reflected matrix: `a = 0` exactly and `b ≠ 1`
  have had : 1 - aq = 0 ∨ 1 - dq = 0 := Or.inl (by rw [ha1, sub_self])
  have hb1 : -bq ≠ 1 := fun h => hbm1 (by linear_combination -h)
  -- a shift pole, or integral shifts
  by_cases hpole : 7 ≤ max ‖((1 / 2 - Bq : ℚ) : C7)‖ ‖((1 / 2 - Cq : ℚ) : C7)‖
  · exact zero_cubic_pole0L hdeg hm' (1 - aq) (-bq) (1 - dq) (1 / 2 - Bq) (1 / 2 - Cq)
      (1 / 6 - rq) hea' heb' hed' (adjoin_inv hgen) hxi1 hyi1 E1' E2' gX' gX1' gY' gY1' hxi hyi
      hl1' hl' ρ na' nb' nd' hpole hD0' had hb1
  · have iB : ‖((1 / 2 - Bq : ℚ) : C7)‖ ≤ 1 :=
      (rat_le_one_or_seven_le _).resolve_right fun h => hpole (le_max_of_le_left h)
    have iC : ‖((1 / 2 - Cq : ℚ) : C7)‖ ≤ 1 :=
      (rat_le_one_or_seven_le _).resolve_right fun h => hpole (le_max_of_le_right h)
    exact zero_cubic_int0L hdeg hm' (1 - aq) (-bq) (1 - dq) (1 / 2 - Bq) (1 / 2 - Cq)
      (1 / 6 - rq) hea' heb' hed' (adjoin_inv hgen) hxi1 hyi1 E1' E2' gX' gX1' gY' gY1' hxi hl1'
      hl' ρ na' nb' nd' iB iC hD0' hb1


end R3

end NahmDR.Asm24
