import NahmDR.RowNeg
import NahmDR.Recip5
import NahmDR.TPoleRowC
import NahmDR.TPoleRowI

/-!
# Rows `E1b.neg->n.tpole`: `v₇(h) < 0`, after the reciprocity a pole of `τ*`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 19.4 and
Sections 11.24 to 11.28. The canonical datum has `h = M/N` with `7 ∤ M`, `N = 7ˢ N₀`, `s ≥ 1`,
and `τ = n/d`. The reciprocity sends it to

`h* = N/M`, `τ* = (N²d + M²d - nN²)/(M²d)`, `x* = y/(y - 1)`, `y* = x/(x - 1)`,

with `v₇(h*) > 0`. Here `τ*` has a pole: `τ* = n*/d*` with `n* 7ʷ = N²d + M²d - nN²`,
`d* 7ʷ = M²d`, `n*` prime to `7`, and `‖τ*‖ > 1`. The four rows `E1b.n.tpole`
(`TPoleRow.tpole_int_finrank`, `TPoleRow.tpole_pole_core`) apply to the transformed datum:

* the second squared Nahm equation holds after a `7ʷ`-th root (`star_E2_gen`, as
  `RowNeg.star_E2`), since `K` has no `7`-torsion;
* `λ₅* = 0` comes from the reciprocity word (`Recip.lam_recip_zero`);
* the two global units of the transformed point are `X* = -y` and `y* = -X`;
* the real sign alternative is lost, and the pole rows are used in their signed form. Of the
  two exact curves, `(1 - x*)(1 - y*) = 1` is `(1 - x)(1 - y) = 1`, excluded at the real point;
  `x* y* = 1` is `x + y = 1`, and then the real equations give `(N + M)² d = n N²`
  (`real_sum_one`), that is `τ = (1 + h)²` and `τ* = -2/h`, which has no pole.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open NahmDR.Recip NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7

namespace NahmDR.RowNeg

section Units

variable {K : Type*} [Field K]

/-- **The second equation**, after a `7ʷ`-th root, for a transformed denominator `d*` and
numerator `n*` with `d* 7ʷ = M²d`, `n* 7ʷ = N²d + M²d - nN²`. Here `a = x`, `b = 1 - x`,
`c = y`, `e = 1 - y`. -/
theorem star_E2_gen {a b c e : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0)
    (htors : ∀ z : K, z ^ 7 = 1 → z = 1) {N M d ds w : ℕ} {n ns : ℤ}
    (E1 : b ^ (2 * N) * c ^ (2 * M) = a ^ (2 * N))
    (E2 : e ^ (2 * N * d) * a ^ (2 * M * d) = c ^ (2 * n * N))
    (hds : ds * 7 ^ w = M ^ 2 * d)
    (hns : ns * 7 ^ w = (N : ℤ) ^ 2 * d + (M : ℤ) ^ 2 * d - n * (N : ℤ) ^ 2) :
    b⁻¹ ^ (2 * M * ds) * (-(c * e⁻¹)) ^ (2 * N * ds) =
      (-(a * b⁻¹)) ^ (2 * ns * (M : ℤ)) := by
  have hdz : (ds : ℤ) * 7 ^ w = (M : ℤ) ^ 2 * (d : ℤ) := by exact_mod_cast hds
  -- the two equations as monomials
  have m1 : mon4 a b c e (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ) ((2 * M : ℕ) : ℤ) 0 = 1 := by
    unfold mon4
    rw [zpow_zero e, mul_one, zpow_neg a, zpow_natCast a (2 * N), zpow_natCast b (2 * N),
      zpow_natCast c (2 * M), mul_assoc, E1]
    exact inv_mul_cancel₀ (pow_ne_zero _ ha)
  have m2 : mon4 a b c e ((2 * M * d : ℕ) : ℤ) 0 (-(2 * n * (N : ℤ)))
      ((2 * N * d : ℕ) : ℤ) = 1 := by
    unfold mon4
    rw [zpow_zero b, mul_one, zpow_neg c, zpow_natCast a (2 * M * d),
      zpow_natCast e (2 * N * d), ← E2]
    exact aux_cancel (pow_ne_zero _ he) (pow_ne_zero _ ha)
  -- the quotient of the two sides
  obtain ⟨S, hS⟩ : ∃ S : K, S = mon4 a b c e (-(2 * ns * (M : ℤ)))
      (2 * ns * (M : ℤ) - 2 * (M : ℤ) * (ds : ℤ))
      (2 * (N : ℤ) * (ds : ℤ))
      (-(2 * (N : ℤ) * (ds : ℤ))) := ⟨_, rfl⟩
  have key : S ^ ((7 ^ w : ℕ) : ℤ) =
      mon4 a b c e (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ) ((2 * M : ℕ) : ℤ) 0 ^
          ((N : ℤ) * (M : ℤ) * ((d : ℤ) - n)) *
        mon4 a b c e ((2 * M * d : ℕ) : ℤ) 0 (-(2 * n * (N : ℤ))) ((2 * N * d : ℕ) : ℤ) ^
          (-((M : ℤ) ^ 2)) := by
    rw [hS, mon4_zpow, mon4_zpow, mon4_zpow, mon4_mul ha hb hc he]
    refine mon4_congr a b c e ?_ ?_ ?_ ?_
    · push_cast
      linear_combination (-2 * (M : ℤ)) * hns
    · push_cast
      linear_combination (2 * (M : ℤ)) * hns - (2 * (M : ℤ)) * hdz
    · push_cast
      linear_combination (2 * (N : ℤ)) * hdz
    · push_cast
      linear_combination (-2 * (N : ℤ)) * hdz
  rw [m1, m2, one_zpow, one_zpow, mul_one, zpow_natCast] at key
  have hS1 : S = 1 := root_one htors w S key
  -- the three factors as monomials
  have hq : Even (2 * N * ds) := ⟨N * ds, by ring⟩
  have hr : Even (2 * ns * (M : ℤ)) := ⟨ns * (M : ℤ), by ring⟩
  have h1 : mon4 a b c e (2 * ns * (M : ℤ)) (-(2 * ns * (M : ℤ))) 0 0 =
      mon4 a b c e (2 * ns * (M : ℤ)) (-(2 * ns * (M : ℤ))) 0 0 * S := by
    rw [hS1, mul_one]
  rw [mon4_inv_pow a c e b (2 * M * ds), mon4_T2 a b hq, mon4_T3 c e hr,
    mon4_mul ha hb hc he, h1, hS, mon4_mul ha hb hc he]
  refine mon4_congr a b c e ?_ ?_ ?_ ?_
  · push_cast <;> ring
  · push_cast <;> ring
  · push_cast <;> ring
  · push_cast <;> ring

end Units

/-! ## The real point on `x + y = 1` -/

/-- At a real point with `a + b = 1`, `0 < a < 1`, the two squared Nahm equations give
`(N + M)² d = n N²`. -/
theorem real_sum_one {N M d : ℕ} {n : ℤ} {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hab : a + b = 1)
    (E1 : (1 - a) ^ (2 * N) * b ^ (2 * M) = a ^ (2 * N))
    (E2 : (1 - b) ^ (2 * N * d) * a ^ (2 * M * d) = b ^ (2 * n * N)) :
    ((N : ℤ) + M) ^ 2 * d = n * (N : ℤ) ^ 2 := by
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  have e1a : 1 - a = b := by linarith
  have e1b : 1 - b = a := by linarith
  rw [e1a] at E1
  rw [e1b] at E2
  have h1 : ((N : ℝ) + M) * Real.log b = N * Real.log a := by
    have e := congrArg Real.log E1
    rw [Real.log_mul (pow_pos hb0 _).ne' (pow_pos hb0 _).ne', Real.log_pow, Real.log_pow,
      Real.log_pow] at e
    push_cast at e
    linarith
  have h2 : ((N : ℝ) + M) * d * Real.log a = n * N * Real.log b := by
    have e := congrArg Real.log E2
    rw [Real.log_mul (pow_pos ha0 _).ne' (pow_pos ha0 _).ne', Real.log_pow, Real.log_pow,
      Real.log_zpow] at e
    push_cast at e
    linarith
  have hlb : Real.log b < 0 := Real.log_neg hb0 hb1
  have key : (((N : ℝ) + M) ^ 2 * d - n * (N : ℝ) ^ 2) * Real.log b = 0 := by
    linear_combination (((N : ℝ) + M) * d) * h1 + (N : ℝ) * h2
  rcases mul_eq_zero.mp key with h | h
  · have h' : ((N : ℝ) + M) ^ 2 * d = n * (N : ℝ) ^ 2 := by linarith
    exact_mod_cast h'
  · exact absurd h hlb.ne

/-! ## The rows -/

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- **Rows `E1b.neg->n.tpole`: `[K : ℚ] ≤ 4`.** The canonical datum has `h = M/N` with
`v₇(h) < 0`; the transformed `τ* = n*/d*` has a pole, with `n*` prime to `7`; `J*, K*, R*` are
the inverse shifts and the inverse scalar of the transformed datum (any rational numbers);
`X = x/(1 - x)` and `y` are global units, and `0 < x, y < 1` at a real embedding. -/
theorem finrank_le_four_neg_tpole {s w N0 N M d ds : ℕ} {n ns : ℤ} (hs : 1 ≤ s)
    (hN0 : Nat.Coprime 7 N0) (hM7 : Nat.Coprime 7 M) (hN : N = 7 ^ s * N0) (hNpos : 0 < N)
    (hMpos : 0 < M) (hdpos : 0 < d) (hds : ds * 7 ^ w = M ^ 2 * d)
    (hns : ns * 7 ^ w = (N : ℤ) ^ 2 * d + (M : ℤ) ^ 2 * d - n * (N : ℤ) ^ 2)
    (hns7 : Nat.Coprime 7 ns.natAbs)
    (hτ1 : n ≠ d) (hτh : n * N ^ 2 ≠ M ^ 2 * d)
    (hq τq Bq Cq rq Js Ks Rs : ℚ) (hhq : hq = M / N) (hτq : τq = n / d)
    (hsz : ℤ_[7]) (hhs : (hsz : ℚ_[7]) = ((hq⁻¹ : ℚ) : ℚ_[7]))
    (hMN : (M : ℤ_[7]) * hsz = N)
    (hτs : 1 < ‖((tauS hq τq : ℚ) : C7)‖)
    (hBs : BS hq Bq = Js - hq⁻¹ * Ks)
    (hCs : CS hq τq Bq Cq = -(hq⁻¹ * Js) + tauS hq τq * Ks)
    (hrs : kappa hq τq Bq Cq - rq = Shift11.Rscalar hq⁻¹ (tauS hq τq) Js Ks Rs)
    {x y X : K} (htors : ∀ z : K, z ^ 7 = 1 → z = 1)
    (hdeg : Module.finrank ℚ K ≤ 24)
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam1 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hlam3 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 3 = 0)
    (hlam4 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 4 = 0)
    (hlam5 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 5 = 0)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gy : Thm221.IsGlobalUnit y)
    (ρ : K →+* ℝ) (hρx : 0 < ρ x ∧ ρ x < 1) (hρy : 0 < ρ y ∧ ρ y < 1) :
    Module.finrank ℚ K ≤ 4 := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hNz : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hMz : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  -- the rational data
  have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hdq0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
  have hq0 : hq ≠ 0 := by
    rw [hhq]
    exact div_ne_zero hMq hNq
  have e1 : hq * N = M := (eq_div_iff hNq).mp hhq
  have eh : hq⁻¹ * M = N := by
    rw [← e1, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
  have et : τq * d = n := (eq_div_iff hdq0).mp hτq
  have hdsz : (ds : ℤ) * 7 ^ w = (M : ℤ) ^ 2 * (d : ℤ) := by exact_mod_cast hds
  have hnsq : (ns : ℚ) * 7 ^ w = (N : ℚ) ^ 2 * d + (M : ℚ) ^ 2 * d - n * (N : ℚ) ^ 2 := by
    exact_mod_cast hns
  have hdsq : (ds : ℚ) * 7 ^ w = (M : ℚ) ^ 2 * d := by exact_mod_cast hds
  have hP : (7 : ℚ) ^ w ≠ 0 := pow_ne_zero w (by norm_num)
  have hdspos : 0 < ds := by
    rcases Nat.eq_zero_or_pos ds with h0 | h0
    · exfalso
      rw [h0, zero_mul] at hds
      exact (Nat.mul_pos (pow_pos hMpos 2) hdpos).ne' hds.symm
    · exact h0
  -- the data in `K`
  have hhK : (hq : K) ≠ 0 := Rat.cast_ne_zero.mpr hq0
  have hX' : 1 + X = (1 - x)⁻¹ := by
    have hw : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ h1x
    rw [hX, div_eq_mul_inv]
    linear_combination (-1 : K) * hw
  have hY' : 1 + y / (1 - y) = (1 - y)⁻¹ := by
    have hw : (1 - y) * (1 - y)⁻¹ = 1 := mul_inv_cancel₀ h1y
    rw [div_eq_mul_inv]
    linear_combination (-1 : K) * hw
  have hEN : Even (2 * N) := ⟨N, by ring⟩
  have hEM : Even (2 * M) := ⟨M, by ring⟩
  -- the second pivot `τ - h²` of the reciprocity word
  have hδq : τq - hq ^ 2 ≠ 0 := by
    intro h0
    apply hτh
    have h2 : (n : ℚ) * (N : ℚ) ^ 2 = (M : ℚ) ^ 2 * (d : ℚ) := by
      linear_combination (-(N : ℚ) ^ 2) * et + ((d : ℚ) * (N : ℚ) ^ 2) * h0 +
        (((M : ℚ) + hq * N) * d) * e1
    exact_mod_cast h2
  have hδK : (τq : K) - (hq : K) ^ 2 ≠ 0 := by
    intro h0
    apply hδq
    exact_mod_cast h0
  -- `‖h*‖ < 1`
  have hιh : ιC hsz = ((hq⁻¹ : ℚ) : C7) := by
    show ιQ (hsz : ℚ_[7]) = _
    rw [hhs, map_ratCast]
  have hh' : ‖((hq⁻¹ : ℚ) : C7)‖ < 1 := by
    rw [← hιh, Thm1114.norm_h_eq hN0 hM7 hN hMN]
    exact Chart1.rpow7_lt_one (by exact_mod_cast (show 0 < s by omega))
  -- the transformed datum
  have Ds : TPoleEmb.Datum K s N0 M N ds ns (hq⁻¹) (tauS hq τq) (BS hq Bq) (CS hq τq Bq Cq)
      (kappa hq τq Bq Cq - rq) Js Ks Rs hsz (y / (y - 1)) (x / (x - 1)) (-y) := by
    refine ⟨hs, hN0, hM7, hN, hdspos, ?_, ?_, hBs, hCs, hrs, hhs, hMN, hdeg,
      adjoin_star hx1 hy1 hgen, div_ne_zero hy0 (sub_ne_zero.mpr hy1),
      div_ne_zero hx0 (sub_ne_zero.mpr hx1), star_ne_one hy1, star_ne_one hx1,
      (star_X hy1).symm, ?_, ?_, ?_, ?_⟩
    · -- `τ* ≠ 1`
      intro h
      have key : (N : ℤ) ^ 2 * ((d : ℤ) - n) = 0 := by
        linear_combination (7 : ℤ) ^ w * h - hns + hdsz
      rcases mul_eq_zero.mp key with h1 | h1
      · exact pow_ne_zero 2 hNz h1
      · exact hτ1 (sub_eq_zero.mp h1).symm
    · -- `τ* ≠ h*²`
      intro h
      have key : (M : ℤ) ^ 2 * (n * (N : ℤ) ^ 2 - (M : ℤ) ^ 2 * d) = 0 := by
        linear_combination (-(7 : ℤ) ^ w) * h + (M : ℤ) ^ 2 * hns - (N : ℤ) ^ 2 * hdsz
      rcases mul_eq_zero.mp key with h1 | h1
      · exact pow_ne_zero 2 hMz h1
      · exact hτh (sub_eq_zero.mp h1)
    · -- the first equation
      rw [star_one_sub hy1, star_eq x, star_eq y, hEN.neg_pow, hEM.neg_pow]
      exact e1_aux h1x E1
    · -- the second equation
      rw [star_one_sub hx1, star_eq y, star_eq x]
      exact star_E2_gen hx0 h1x hy0 h1y htors E1 E2 hds hns
    · -- `D* ≠ 0`
      rw [Rat.cast_inv, cast_tauS, star_X hx1]
      exact hessDet_recip_ne h1x h1y hhK hX' hY' hdet
    · -- `λ₁* = κ - r`
      rw [Rat.cast_inv, cast_tauS, cast_BS, cast_CS, star_X hx1,
        lam_recip_one h1x h1y hhK hX' hY' hdet, hlam1, Rat.cast_sub, cast_kappa]
  -- `τ* = n*/d*`
  have hτqs : tauS hq τq = ns / ds := by
    refine (eq_div_iff (Nat.cast_ne_zero.mpr hdspos.ne')).mpr ?_
    apply mul_left_cancel₀ hP
    unfold tauS
    linear_combination (1 + (1 - τq) * hq⁻¹ ^ 2) * hdsq - hnsq - (N : ℚ) ^ 2 * et +
      ((d : ℚ) * (1 - τq) * (hq⁻¹ * M + N)) * eh
  -- the transformed coefficient conditions
  have hl2 : lam 1 (-((hq⁻¹ : ℚ) : K)) ((tauS hq τq : ℚ) : K) ((BS hq Bq : ℚ) : K)
      ((CS hq τq Bq Cq : ℚ) : K) (-y) (x / (x - 1) / (1 - x / (x - 1))) 2 = 0 := by
    rw [Rat.cast_inv, cast_tauS, cast_BS, cast_CS, star_X hx1]
    exact lam_recip_zero h1x h1y hx0 hy0 hhK hX' hY' hδK hdet (by norm_num) (by norm_num) hlam2
  have hl3 : lam 1 (-((hq⁻¹ : ℚ) : K)) ((tauS hq τq : ℚ) : K) ((BS hq Bq : ℚ) : K)
      ((CS hq τq Bq Cq : ℚ) : K) (-y) (x / (x - 1) / (1 - x / (x - 1))) 3 = 0 := by
    rw [Rat.cast_inv, cast_tauS, cast_BS, cast_CS, star_X hx1]
    exact lam_recip_zero h1x h1y hx0 hy0 hhK hX' hY' hδK hdet (by norm_num) (by norm_num) hlam3
  have hl4 : lam 1 (-((hq⁻¹ : ℚ) : K)) ((tauS hq τq : ℚ) : K) ((BS hq Bq : ℚ) : K)
      ((CS hq τq Bq Cq : ℚ) : K) (-y) (x / (x - 1) / (1 - x / (x - 1))) 4 = 0 := by
    rw [Rat.cast_inv, cast_tauS, cast_BS, cast_CS, star_X hx1]
    exact lam_recip_zero h1x h1y hx0 hy0 hhK hX' hY' hδK hdet (by norm_num) (by norm_num) hlam4
  have hl5 : lam 1 (-((hq⁻¹ : ℚ) : K)) ((tauS hq τq : ℚ) : K) ((BS hq Bq : ℚ) : K)
      ((CS hq τq Bq Cq : ℚ) : K) (-y) (x / (x - 1) / (1 - x / (x - 1))) 5 = 0 := by
    rw [Rat.cast_inv, cast_tauS, cast_BS, cast_CS, star_X hx1]
    exact lam_recip_zero h1x h1y hx0 hy0 hhK hX' hY' hδK hdet (by norm_num) (by norm_num) hlam5
  by_cases hpole : 1 < ‖(Js : C7)‖ ∨ 1 < ‖(Ks : C7)‖ ∨ 1 < ‖(Rs : C7)‖
  · -- a pole of `J*`, `K*` or `R*`: the signed form of the pole rows
    have hxyI : (1 - y / (y - 1)) * (1 - x / (x - 1)) ≠ 1 := by
      intro h0
      rw [star_one_sub hy1, star_one_sub hx1, ← mul_inv] at h0
      have h1 : (1 - y) * (1 - x) = 1 := inv_eq_one.mp h0
      have hr := congrArg ρ h1
      rw [map_mul, map_sub, map_sub, map_one] at hr
      nlinarith [mul_pos hρx.1 (sub_pos.mpr hρy.2), hρy.1]
    have hdualI : y / (y - 1) * (x / (x - 1)) ≠ 1 := by
      intro h0
      have hy1' : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
      have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hy1' hx1')] at h0
      have hsum : x + y = 1 := by linear_combination h0
      have hsr : ρ x + ρ y = 1 := by
        have h := congrArg ρ hsum
        rw [map_add, map_one] at h
        exact h
      have E1r : (1 - ρ x) ^ (2 * N) * ρ y ^ (2 * M) = ρ x ^ (2 * N) := by
        have e := congrArg ρ E1
        simpa only [map_mul, map_pow, map_sub, map_one] using e
      have E2r : (1 - ρ y) ^ (2 * N * d) * ρ x ^ (2 * M * d) = ρ y ^ (2 * n * N) := by
        have e := congrArg ρ E2
        simpa only [map_mul, map_pow, map_sub, map_one, map_zpow₀] using e
      have hz := real_sum_one hρx.1 hρx.2 hsr E1r E2r
      have hq2 : ((N : ℚ) + M) ^ 2 * d = n * (N : ℚ) ^ 2 := by exact_mod_cast hz
      have hτ2 : τq = (1 + hq) ^ 2 := by
        have hdN : (d : ℚ) * (N : ℚ) ^ 2 ≠ 0 := mul_ne_zero hdq0 (pow_ne_zero 2 hNq)
        apply mul_right_cancel₀ hdN
        linear_combination (N : ℚ) ^ 2 * et - hq2 - ((2 * (N : ℚ) + M + hq * N) * d) * e1
      have hi : hq * hq⁻¹ = 1 := mul_inv_cancel₀ hq0
      have hτS : tauS hq τq = -2 * hq⁻¹ := by
        unfold tauS
        rw [hτ2]
        linear_combination (-(2 * hq⁻¹ + 1 + hq * hq⁻¹)) * hi
      have hnτ : ‖((tauS hq τq : ℚ) : C7)‖ = ‖((hq⁻¹ : ℚ) : C7)‖ := by
        rw [hτS, Rat.cast_mul, norm_mul, Rat.cast_neg, norm_neg, Rat.cast_ofNat, C7.norm_two,
          one_mul]
      have hτs' := hτs
      rw [hnτ] at hτs'
      linarith
    exact TPoleRow.tpole_pole_core Ds hτqs hτs hl2 hl3 hl4 hl5 ρ hxyI hdualI hpole
  · -- integral `J*`, `K*`, `R*`
    have hJi : ‖(Js : C7)‖ ≤ 1 := not_lt.mp fun h => hpole (Or.inl h)
    have hKi : ‖(Ks : C7)‖ ≤ 1 := not_lt.mp fun h => hpole (Or.inr (Or.inl h))
    have hRi : ‖(Rs : C7)‖ ≤ 1 := not_lt.mp fun h => hpole (Or.inr (Or.inr h))
    -- the two global units of the transformed point: `X* = -y`, `y* = -X`
    have gXs : Thm221.IsGlobalUnit (y / (y - 1) / (1 - y / (y - 1))) := by
      rw [star_X hy1]
      refine ⟨neg_ne_zero.mpr gy.1, gy.2.1.neg, ?_⟩
      rw [inv_neg]
      exact gy.2.2.neg
    have gys : Thm221.IsGlobalUnit (x / (x - 1)) := by
      rw [star_eq x, ← div_eq_mul_inv]
      refine ⟨neg_ne_zero.mpr gX.1, gX.2.1.neg, ?_⟩
      rw [inv_neg]
      exact gX.2.2.neg
    exact TPoleRow.tpole_int_finrank Ds hτqs hns7 hτs hl2 hl3 hl4 hl5 gXs gys ρ hJi hKi hRi

end NahmDR.RowNeg
