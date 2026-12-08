import NahmDR.RowNeg
import NahmDR.Recip5
import NahmDR.NInt

/-!
# Row `E1b.neg->n.int`: `v₇(h) < 0`, after the reciprocity integral `τ*` and integral shifts

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 19.4 and
Theorem 11.3 (ii). The canonical datum has `h = M/N` with `7 ∤ M`, `N = 7ˢ N₀`, `s ≥ 1`, and
`τ = n/d`, `d = 7ᵗ d₀`. The reciprocity (`Recip.lean`, `RowNeg.lean`) sends it to

`h* = N/M`, `τ* = (N²d + M²d - nN²)/(M²d)`, `x* = y/(y - 1)`, `y* = x/(x - 1)`,

with `v₇(h*) > 0`. The row assumes that `τ*` is `7`-integral, `τ* = n*/(M²d₀)` (`hns`), and that
the transformed shifts `B*, C*` are `7`-integral. Then the row `E1b.n.int`
(`NInt.n_int_finrank`) applies to the transformed datum:

* the squared Nahm equations, the generators, `D* ≠ 0`, `λ₁* ∈ ℚ` and `λ₂* = λ₃* = λ₄* = 0` are
  those of `RowNeg.finrank_le_two_neg_pole`;
* `λ₅* = 0` comes from the reciprocity word `T₁, T₂, I, S` (`Recip.lam_recip_zero`), whose
  second pivot `τ - h²` is not zero (`hτh`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Recip

namespace NahmDR.RowNeg

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- **Row `E1b.neg->n.int`: `[K : ℚ] ≤ 4`.** The canonical datum has `h = M/N` with
`v₇(h) < 0`; the transformed `τ* = n*/(M²d₀)` is `7`-integral and the transformed shifts
`B*, C*` are `7`-integral. -/
theorem finrank_le_four_neg_int {s t N0 N M d0 d : ℕ} {n ns : ℤ} (hs : 1 ≤ s)
    (hN0 : Nat.Coprime 7 N0) (hM7 : Nat.Coprime 7 M) (hN : N = 7 ^ s * N0) (hNpos : 0 < N)
    (hMpos : 0 < M) (hd0 : 0 < d0) (hd07 : Nat.Coprime 7 d0) (hd : d = 7 ^ t * d0)
    (hns : ns * 7 ^ t = (N : ℤ) ^ 2 * d + (M : ℤ) ^ 2 * d - n * (N : ℤ) ^ 2)
    (hτ1 : n ≠ d) (hτh : n * N ^ 2 ≠ M ^ 2 * d)
    (hq τq Bq Cq rq : ℚ) (hhq : hq = M / N) (hτq : τq = n / d)
    (hsz τsz : ℤ_[7]) (hhs : (hsz : ℚ_[7]) = ((hq⁻¹ : ℚ) : ℚ_[7]))
    (hτs : (τsz : ℚ_[7]) = ((tauS hq τq : ℚ) : ℚ_[7]))
    (hMN : (M : ℤ_[7]) * hsz = N)
    {x y X : K} (htors : ∀ z : K, z ^ 7 = 1 → z = 1)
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
    (hBs : ‖((BS hq Bq : ℚ) : ℚ_[7])‖ ≤ 1) (hCs : ‖((CS hq τq Bq Cq : ℚ) : ℚ_[7])‖ ≤ 1)
    (ρ : K →+* ℝ) :
    Module.finrank ℚ K ≤ 4 := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  -- the transformed denominator `M² d₀`
  have hds : 0 < M ^ 2 * d0 := Nat.mul_pos (pow_pos hMpos 2) hd0
  have hds7 : Nat.Coprime 7 (M ^ 2 * d0) := by
    rw [pow_two]
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right hM7 hM7) hd07
  have hdz : (d : ℤ) = 7 ^ t * (d0 : ℤ) := by exact_mod_cast hd
  have hNz : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hMz : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  -- the rational data
  have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hdpos : 0 < d := by
    rw [hd]
    exact Nat.mul_pos (pow_pos (by norm_num) t) hd0
  have hdq0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
  have hq0 : hq ≠ 0 := by
    rw [hhq]
    exact div_ne_zero hMq hNq
  have e1 : hq * N = M := (eq_div_iff hNq).mp hhq
  have eh : hq⁻¹ * M = N := by
    rw [← e1, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
  have et : τq * d = n := (eq_div_iff hdq0).mp hτq
  have hnsq : (ns : ℚ) * 7 ^ t = (N : ℚ) ^ 2 * d + (M : ℚ) ^ 2 * d - n * (N : ℚ) ^ 2 := by
    exact_mod_cast hns
  have hdq : (d : ℚ) = 7 ^ t * (d0 : ℚ) := by exact_mod_cast hd
  have hP : (7 : ℚ) ^ t ≠ 0 := pow_ne_zero t (by norm_num)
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
  refine NInt.n_int_finrank (s := s) (M0 := N0) (N := M) (M := N)
    (d := M ^ 2 * d0) (n := ns) (x := y / (y - 1)) (y := x / (x - 1)) (X := -y) hs hN0 hM7 hN
    hds hds7 ?_ ?_ (hq⁻¹) (tauS hq τq) (BS hq Bq) (CS hq τq Bq Cq) (kappa hq τq Bq Cq - rq) ?_
    hsz τsz hhs hτs hMN ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hBs hCs ρ
  · -- `τ* ≠ 1`
    intro h
    push_cast at h
    have key : (N : ℤ) ^ 2 * ((d : ℤ) - n) = 0 := by
      linear_combination (-1 : ℤ) * hns + (7 : ℤ) ^ t * h - (M : ℤ) ^ 2 * hdz
    rcases mul_eq_zero.mp key with h1 | h1
    · exact pow_ne_zero 2 hNz h1
    · exact hτ1 (sub_eq_zero.mp h1).symm
  · -- `τ* ≠ h*²`
    intro h
    push_cast at h
    have h1 : ns = (N : ℤ) ^ 2 * (d0 : ℤ) := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hMz)
      linear_combination h
    apply hτh
    linear_combination hns - (7 : ℤ) ^ t * h1 + (N : ℤ) ^ 2 * hdz
  · -- `τ* = n*/(M² d₀)`
    refine (eq_div_iff ?_).mpr ?_
    · exact Nat.cast_ne_zero.mpr hds.ne'
    · push_cast
      apply mul_left_cancel₀ hP
      unfold tauS
      linear_combination (-1 : ℚ) * hnsq + (-(M : ℚ) ^ 2 - (hq⁻¹ * M) ^ 2 * (1 - τq)) * hdq +
        (((d : ℚ) - n) * (hq⁻¹ * M + N)) * eh - (hq⁻¹ * M) ^ 2 * et
  · exact adjoin_star hx1 hy1 hgen
  · exact div_ne_zero hy0 (sub_ne_zero.mpr hy1)
  · exact div_ne_zero hx0 (sub_ne_zero.mpr hx1)
  · exact star_ne_one hy1
  · exact star_ne_one hx1
  · exact (star_X hy1).symm
  · -- the first equation
    rw [star_one_sub hy1, star_eq x, star_eq y, hEN.neg_pow, hEM.neg_pow]
    exact e1_aux h1x E1
  · -- the second equation
    rw [star_one_sub hx1, star_eq y, star_eq x]
    exact star_E2 hx0 h1x hy0 h1y htors E1 E2 hd hns
  · -- `D* ≠ 0`
    rw [Rat.cast_inv, cast_tauS, star_X hx1]
    exact hessDet_recip_ne h1x h1y hhK hX' hY' hdet
  · -- `λ₁* = κ - r`
    rw [Rat.cast_inv, cast_tauS, cast_BS, cast_CS, star_X hx1,
      lam_recip_one h1x h1y hhK hX' hY' hdet, hlam1, Rat.cast_sub, cast_kappa]
  · rw [Rat.cast_inv, cast_tauS, cast_BS, cast_CS, star_X hx1]
    exact lam_recip h1x h1y hhK hX' hY' hdet (Or.inl rfl) hlam2
  · rw [Rat.cast_inv, cast_tauS, cast_BS, cast_CS, star_X hx1]
    exact lam_recip h1x h1y hhK hX' hY' hdet (Or.inr (Or.inl rfl)) hlam3
  · rw [Rat.cast_inv, cast_tauS, cast_BS, cast_CS, star_X hx1]
    exact lam_recip h1x h1y hhK hX' hY' hdet (Or.inr (Or.inr rfl)) hlam4
  · rw [Rat.cast_inv, cast_tauS, cast_BS, cast_CS, star_X hx1]
    exact lam_recip_zero h1x h1y hx0 hy0 hhK hX' hY' hδK hdet (by norm_num) (by norm_num) hlam5

end NahmDR.RowNeg
