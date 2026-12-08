import NahmDR.Norm24
import NahmDR.ReflectJ

/-!
# Theorem 24.8: the zero-cubic shift-pole bound

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Theorem 24.8, for
the two zero-cubic matrix residues `A₀ = (0 1; 1 0)` and `I − A₀ = (1 −1; −1 1)` modulo `7`.
Let `K = ℚ(x, y)` be a number field of degree at most `41`, where `(x, y)` is a solution of the
Nahm equations `(1 − x)^m = x^α y^β`, `(1 − y)^m = x^β y^δ` of the rational matrix
`(a b; b d) = (α/m, β/m; β/m, δ/m)`, `m` prime to `7`, with `X = x/(1 − x)`, `1 + X`,
`Y = y/(1 − y)`, `1 + Y` global units, `D ≠ 0`, `λ₁ = r ∈ ℚ`, `λ₂ = λ₃ = λ₄ = 0`, rational
shifts with a pole at `7`, and a real embedding.

* `centre_false`: **the centre `A = A₀`** has no such field. At the real embedding
  `((1 − x)/y)^m = 1` and `((1 − y)/x)^m = 1`, so both quotients are `±1`; the signs `(−, +)`
  and `(−, −)` give `x = 1` and `2 = 0`, and `1 − x = y` gives `XY = 1`, `D = XY − 1 = 0`.
* `zero_cubic_le`: `A ≡ A₀` and `‖B‖ ≤ ‖C‖`: the centre, or the chart of `Norm24.normalize`
  with the residue `u` of `B/C`, and `Asm24.pair_finrank`.
* **`zero_cubic_pole`**: `A ≡ A₀`, any shift pole: `[K : ℚ] ≤ 4`. If `‖C‖ < ‖B‖` (the eighth
  shift direction) the two coordinates are exchanged (`lam_swap`).
* `nahm_reflect`, `refl_point`, `adjoin_inv`: the reflection
  `J : (A, B, C; x, y) ↦ (I − A, 1/2 − B, 1/2 − C; 1/x, 1/y)`. The point is
  `X′ = −1 − X`, `1 + X′ = −X`; the Nahm equations of `J` hold with the sign `(−1)^m`, so the
  denominator `2m` is used; `λ₁′ = 1/6 − λ₁`, `λⱼ′ = (−1)ʲ λⱼ` (`lam_reflect`), `D′ = D`.
* **`zero_cubic_pole_J`**: `A ≡ I − A₀`: `[K : ℚ] ≤ 4`.

Only `λ₁, …, λ₄` are used.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.BP

namespace NahmDR.Asm24

section Alg

variable {K : Type*} [Field K] [CharZero K]

theorem hessDet_swap (a b d X Y : K) : hessDet d b a Y X = hessDet a b d X Y := by
  unfold hessDet
  ring

theorem hessDet_reflect (a b d X Y : K) :
    hessDet (1 - a) (-b) (1 - d) (-1 - X) (-1 - Y) = hessDet a b d X Y := by
  unfold hessDet
  ring

/-- The negative of a global unit. -/
theorem unit_neg {z : K} (h : Thm221.IsGlobalUnit z) : Thm221.IsGlobalUnit (-z) := by
  obtain ⟨h0, h1, h2⟩ := h
  show -z ≠ 0 ∧ IsIntegral ℤ (-z) ∧ IsIntegral ℤ (-z)⁻¹
  refine ⟨neg_ne_zero.mpr h0, h1.neg, ?_⟩
  rw [inv_neg]
  exact h2.neg

/-! ## The centre -/

/-- **The centre `A = A₀`.** -/
theorem centre_false {m : ℕ} (hm : m ≠ 0) {x y : K} (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = y ^ m) (E2 : (1 - y) ^ m = x ^ m)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gY : Thm221.IsGlobalUnit (y / (1 - y)))
    (ρ : K →+* ℝ) (hD0 : hessDet (0 : K) 1 0 (x / (1 - x)) (y / (1 - y)) ≠ 0) : False := by
  have hx0 : x ≠ 0 := fun h => gX.1 (by rw [h, zero_div])
  have hy0 : y ≠ 0 := fun h => gY.1 (by rw [h, zero_div])
  have hmZ : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have p1 : ((1 - x) / y) ^ (m : ℤ) = 1 := by
    rw [zpow_natCast, div_pow, E1]
    exact div_self (pow_ne_zero m hy0)
  have p2 : ((1 - y) / x) ^ (m : ℤ) = 1 := by
    rw [zpow_natCast, div_pow, E2]
    exact div_self (pow_ne_zero m hx0)
  rcases pm_one_of_zpow ρ hmZ p1 with h1 | h1
  · -- `x + y = 1`, so `D = XY − 1 = 0`
    have e1x : 1 - x = y := by
      have h := mul_of_div_eq hy0 h1
      rwa [one_mul] at h
    have e1y : 1 - y = x := by linear_combination e1x
    apply hD0
    unfold hessDet
    rw [e1x, e1y, zero_add, zero_add, div_mul_div_comm, mul_comm y x,
      div_self (mul_ne_zero hx0 hy0)]
    norm_num
  · have e1 : 1 - x = -y := by
      have h := mul_of_div_eq hy0 h1
      rwa [neg_one_mul] at h
    rcases pm_one_of_zpow ρ hmZ p2 with h2 | h2
    · have e2 : 1 - y = x := by
        have h := mul_of_div_eq hx0 h2
        rwa [one_mul] at h
      apply hx1
      linear_combination (-(1 : K) / 2) * e1 + (-(1 : K) / 2) * e2
    · have e2 : 1 - y = -x := by
        have h := mul_of_div_eq hx0 h2
        rwa [neg_one_mul] at h
      have h20 : (2 : K) = 0 := by linear_combination e1 + e2
      exact (by norm_num : (2 : K) ≠ 0) h20

/-! ## The reflection `J` at the point -/

/-- `X′ = x′/(1 − x′)` for `x′ = 1/x` is `−1 − X`. -/
theorem refl_point {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    x⁻¹ / (1 - x⁻¹) = -1 - x / (1 - x) := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hxi : (1 : K) - x⁻¹ ≠ 0 := sub_ne_zero.mpr fun h => hx1 (inv_eq_one.mp h.symm)
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
  rw [div_eq_iff hxi]
  linear_combination (-x⁻¹) * hXx + (-(1 + x / (1 - x))) * hinv

/-- **The Nahm equation of the reflected datum**, with the denominator `2m`. -/
theorem nahm_reflect {x y : K} (hx0 : x ≠ 0) (hy0 : y ≠ 0) {m : ℕ} {ea eb : ℤ}
    (E : (1 - x) ^ m = x ^ ea * y ^ eb) :
    (1 - x⁻¹) ^ (2 * m) = x⁻¹ ^ (2 * ((m : ℤ) - ea)) * y⁻¹ ^ (-(2 * eb)) := by
  have h0 : 1 - x⁻¹ = -((1 - x) * x⁻¹) := by
    rw [sub_mul, one_mul, mul_inv_cancel₀ hx0, neg_sub]
  have L : (1 - x⁻¹) ^ (2 * m) = ((1 - x) ^ m) ^ 2 * (x⁻¹ ^ m) ^ 2 := by
    rw [h0, Even.neg_pow (show Even (2 * m) from ⟨m, by ring⟩), mul_pow, mul_comm 2 m, pow_mul,
      pow_mul]
  have ex : -(2 * ((m : ℤ) - ea)) = ea + ea - m - m := by ring
  have ey : -(-(2 * eb)) = eb + eb := by ring
  rw [L, E, inv_zpow', inv_zpow', ex, ey, zpow_sub₀ hx0, zpow_sub₀ hx0, zpow_add₀ hx0,
    zpow_add₀ hy0, zpow_natCast, inv_pow]
  generalize x ^ ea = P
  generalize y ^ eb = Q
  generalize x ^ m = R
  ring

end Alg

section Field

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- **`ℚ(1/x, 1/y) = ℚ(x, y)`.** -/
theorem adjoin_inv {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤) :
    Algebra.adjoin ℚ {x⁻¹, y⁻¹} = ⊤ := by
  obtain ⟨A, hA⟩ : ∃ A : Subalgebra ℚ K, A = Algebra.adjoin ℚ {x⁻¹, y⁻¹} := ⟨_, rfl⟩
  rw [← hA]
  have hxs : x⁻¹ ∈ A := by
    rw [hA]
    exact Algebra.subset_adjoin (Set.mem_insert _ _)
  have hys : y⁻¹ ∈ A := by
    rw [hA]
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have key : ∀ z : K, z⁻¹ ∈ A → z ∈ A := by
    intro z hmem
    have h2 : (z⁻¹)⁻¹ ∈ A :=
      A.inv_mem_of_algebraic (x := ⟨z⁻¹, hmem⟩) (IsAlgebraic.of_finite ℚ _)
    rw [inv_inv] at h2
    exact h2
  rw [eq_top_iff, ← hgen]
  refine Algebra.adjoin_le ?_
  intro z hz
  rcases Set.mem_insert_iff.mp hz with h | h
  · rw [h]
    exact key x hxs
  · rw [Set.mem_singleton_iff.mp h]
    exact key y hys

/-! ## The residue `A₀` -/

set_option maxHeartbeats 1000000 in
/-- **Theorem 24.8 for `A ≡ A₀`, when `‖B‖ ≤ ‖C‖`.** -/
theorem zero_cubic_le (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ}
    (hm : Nat.Coprime 7 m) (aq bq dq Bq Cq rq : ℚ) (hea : aq * m = ea) (heb : bq * m = eb)
    (hed : dq * m = ed) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y)))
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (ρ : K →+* ℝ) (na : ‖(aq : C7)‖ < 1) (nb : ‖(bq : C7) - 1‖ < 1) (nd : ‖(dq : C7)‖ < 1)
    (hpole : 7 ≤ ‖(Cq : C7)‖) (hBC : ‖(Bq : C7)‖ ≤ ‖(Cq : C7)‖)
    (hD0 : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0) :
    Module.finrank ℚ K ≤ 4 := by
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    exact absurd hm (by decide)
  by_cases hcen : aq = 0 ∧ bq = 1 ∧ dq = 0
  · -- the centre
    exfalso
    obtain ⟨ha0, hb1, hd0⟩ := hcen
    have e0 : ea = 0 := by
      have h : (ea : ℚ) = 0 := by rw [← hea, ha0, zero_mul]
      exact_mod_cast h
    have e1 : eb = (m : ℤ) := by
      have h : (eb : ℚ) = (m : ℚ) := by rw [← heb, hb1, one_mul]
      exact_mod_cast h
    have e2 : ed = 0 := by
      have h : (ed : ℚ) = 0 := by rw [← hed, hd0, zero_mul]
      exact_mod_cast h
    rw [e0, e1, zpow_zero, one_mul, zpow_natCast] at E1
    rw [e1, e2, zpow_zero, mul_one, zpow_natCast] at E2
    rw [ha0, hb1, hd0, Rat.cast_zero, Rat.cast_one] at hD0
    exact centre_false hm0 hx1 hy1 E1 E2 gX gY ρ hD0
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
  exact pair_finrank hdm hu hdeg hm tq pq qq gq Bq Cq rq hea' heb' hed' hC0 hgen hx1 hy1 E1 E2
    gX gX1 gY gY1 hl1 hl' ρ ht hα hβ hγ hτ hB hD0

/-- **Theorem 24.8 for the residue `A₀`** (four-unit shift-pole bound): `a ≡ 0`, `b ≡ 1`,
`d ≡ 0` at `7` and the shifts have a pole. Then `[K : ℚ] ≤ 4`. -/
theorem zero_cubic_pole (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ}
    (hm : Nat.Coprime 7 m) (aq bq dq Bq Cq rq : ℚ) (hea : aq * m = ea) (heb : bq * m = eb)
    (hed : dq * m = ed) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y)))
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (ρ : K →+* ℝ) (na : ‖(aq : C7)‖ < 1) (nb : ‖(bq : C7) - 1‖ < 1) (nd : ‖(dq : C7)‖ < 1)
    (hpole : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖)
    (hD0 : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0) :
    Module.finrank ℚ K ≤ 4 := by
  by_cases hBC : ‖(Bq : C7)‖ ≤ ‖(Cq : C7)‖
  · have hC7 : 7 ≤ ‖(Cq : C7)‖ := by
      rw [max_eq_right hBC] at hpole
      exact hpole
    exact zero_cubic_le hdeg hm aq bq dq Bq Cq rq hea heb hed hgen hx1 hy1 E1 E2 gX gX1 gY gY1
      hl1 hl ρ na nb nd hC7 hBC hD0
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
    exact zero_cubic_le hdeg hm dq bq aq Cq Bq rq hed heb hea hgen' hy1 hx1 E1' E2' gY gY1 gX
      gX1 hl1' hl' ρ nd nb na hB7 hlt.le hD0'

/-! ## The residue `I − A₀` -/

/-- A pole of `B` is a pole of `1/2 − B`. -/
theorem pole_half {B : ℚ} (h : 7 ≤ ‖(B : C7)‖) : 7 ≤ ‖((1 / 2 - B : ℚ) : C7)‖ := by
  have nh : ‖((1 / 2 : ℚ) : C7)‖ = 1 := by
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, norm_div, norm_one, Val7.norm_two, div_one]
  have e : ((1 / 2 - B : ℚ) : C7) = -(B : C7) + ((1 / 2 : ℚ) : C7) := by
    rw [Rat.cast_sub]
    ring
  have hlt : ‖((1 / 2 : ℚ) : C7)‖ < ‖-(B : C7)‖ := by
    rw [norm_neg, nh]
    linarith
  rw [e, FlatExtra.nadd_of_lt hlt, norm_neg]
  exact h

set_option maxHeartbeats 1000000 in
/-- **Theorem 24.8 for the residue `I − A₀`**: `a ≡ 1`, `b ≡ −1`, `d ≡ 1` at `7` and the
shifts have a pole. Then `[K : ℚ] ≤ 4`. The reflection `J` takes the datum to one with residue
`A₀` at the point `(1/x, 1/y)` of the same field. -/
theorem zero_cubic_pole_J (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ}
    (hm : Nat.Coprime 7 m) (aq bq dq Bq Cq rq : ℚ) (hea : aq * m = ea) (heb : bq * m = eb)
    (hed : dq * m = ed) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y)))
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (ρ : K →+* ℝ) (na : ‖(aq : C7) - 1‖ < 1) (nb : ‖(bq : C7) + 1‖ < 1)
    (nd : ‖(dq : C7) - 1‖ < 1) (hpole : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖)
    (hD0 : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0) :
    Module.finrank ℚ K ≤ 4 := by
  have hx0 : x ≠ 0 := fun h => gX.1 (by rw [h, zero_div])
  have hy0 : y ≠ 0 := fun h => gY.1 (by rw [h, zero_div])
  have hxi1 : x⁻¹ ≠ 1 := fun h => hx1 (inv_eq_one.mp h)
  have hyi1 : y⁻¹ ≠ 1 := fun h => hy1 (inv_eq_one.mp h)
  -- the reflected point and its units
  have eX : x⁻¹ / (1 - x⁻¹) = -1 - x / (1 - x) := refl_point hx0 hx1
  have eY : y⁻¹ / (1 - y⁻¹) = -1 - y / (1 - y) := refl_point hy0 hy1
  have gX' : Thm221.IsGlobalUnit (x⁻¹ / (1 - x⁻¹)) := by
    have e : -1 - x / (1 - x) = -(1 + x / (1 - x)) := by ring
    rw [eX, e]
    exact unit_neg gX1
  have gX1' : Thm221.IsGlobalUnit (1 + x⁻¹ / (1 - x⁻¹)) := by
    have e : 1 + (-1 - x / (1 - x)) = -(x / (1 - x)) := by ring
    rw [eX, e]
    exact unit_neg gX
  have gY' : Thm221.IsGlobalUnit (y⁻¹ / (1 - y⁻¹)) := by
    have e : -1 - y / (1 - y) = -(1 + y / (1 - y)) := by ring
    rw [eY, e]
    exact unit_neg gY1
  have gY1' : Thm221.IsGlobalUnit (1 + y⁻¹ / (1 - y⁻¹)) := by
    have e : 1 + (-1 - y / (1 - y)) = -(y / (1 - y)) := by ring
    rw [eY, e]
    exact unit_neg gY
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
    rw [Rat.cast_sub, Rat.cast_one, norm_sub_rev]
    exact na
  have nb' : ‖((-bq : ℚ) : C7) - 1‖ < 1 := by
    have e : ((-bq : ℚ) : C7) - 1 = -((bq : C7) + 1) := by
      rw [Rat.cast_neg]
      ring
    rw [e, norm_neg]
    exact nb
  have nd' : ‖((1 - dq : ℚ) : C7)‖ < 1 := by
    rw [Rat.cast_sub, Rat.cast_one, norm_sub_rev]
    exact nd
  have hpole' : 7 ≤ max ‖((1 / 2 - Bq : ℚ) : C7)‖ ‖((1 / 2 - Cq : ℚ) : C7)‖ := by
    rcases le_max_iff.mp hpole with h | h
    · exact le_max_of_le_left (pole_half h)
    · exact le_max_of_le_right (pole_half h)
  exact zero_cubic_pole hdeg hm' (1 - aq) (-bq) (1 - dq) (1 / 2 - Bq) (1 / 2 - Cq) (1 / 6 - rq)
    hea' heb' hed' (adjoin_inv hgen) hxi1 hyi1 E1' E2' gX' gX1' gY' gY1' hl1' hl' ρ na' nb' nd'
    hpole' hD0'

end Field

end NahmDR.Asm24
