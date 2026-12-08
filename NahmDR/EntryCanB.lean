import NahmDR.EntryCanA
import NahmDR.TPoleDefs

/-!
# Entry (Section 19.2): arithmetic of a canonical datum

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 19.2. The
canonical matrix is `(1, -h; -h, τ)` with `h = M/N > 0` and `τ = n/d`. This file collects the
elementary facts used to place a canonical datum in a row of Table 6.

* `tors_of_real`: a field with a real embedding has no seventh root of unity other than `1`.
* `rat_pos_data`, `rat_data`: numerator and denominator of `h` and `τ`.
* `can_facts`: `h ≠ 1`, `τ ≠ 1`, `τ ≠ h²` in terms of `M, N, n, d`.
* `can_lam`: `D ≠ 0` and the coefficient equations in the form `λ_j(1, -h, τ; B, C)`.
* `norm_int_unit`, `unit_of_mul_nat`, `le_of_mul_nat`, `le_of_mul_int`, `pole_of_mul_int`: the
  norm in `ℂ₇` of a rational number given as a quotient.
* `exists_zint`, `zmul_nat`: the element of `ℤ₇` defined by a `7`-integral rational number.
* `one_lt_max`, `seven_le_max`, `one_lt_maxQ`: a pole of one of the two shifts.
* `four_of_U`: the four letters `X, 1 + X, Y, 1 + Y` are units when `x, 1 - x, y, 1 - y` are.
* `inv_shift`: the inverse shift variables `J, K, R` of the `τ`-pole rows; `tauS_ne`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NahmDR.Entry

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap

/-! ## Real embeddings -/

/-- A field with a real embedding has no nontrivial seventh root of unity. -/
theorem tors_of_real {K : Type*} [Field K] (ρ : K →+* ℝ) (z : K) (h : z ^ 7 = 1) : z = 1 := by
  have h1 : (ρ z) ^ 7 = 1 := by
    rw [← map_pow ρ z 7, h, map_one ρ]
  have hpos : 0 < ρ z := by
    by_contra hn
    have hle : ρ z ≤ 0 := not_lt.mp hn
    have h3 : 0 ≤ (-(ρ z)) * ((ρ z) ^ 3) ^ 2 := mul_nonneg (neg_nonneg.mpr hle) (sq_nonneg _)
    have h4 : (ρ z) ^ 7 = -((-(ρ z)) * ((ρ z) ^ 3) ^ 2) := by ring
    linarith
  have h2 : ρ z = 1 := (pow_eq_one_iff_of_nonneg hpos.le (by norm_num)).mp h1
  apply ρ.injective
  rw [h2, map_one ρ]

/-! ## Numerators and denominators -/

/-- A positive rational number is `M/N` with `M, N > 0` coprime. -/
theorem rat_pos_data {h : ℚ} (hh0 : 0 < h) :
    ∃ M N : ℕ, 0 < M ∧ 0 < N ∧ Nat.Coprime M N ∧ h * (N : ℚ) = (M : ℚ) := by
  have hnum : 0 < h.num := Rat.num_pos.mpr hh0
  have hne : h.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum.ne'
  refine ⟨h.num.natAbs, h.den, Nat.pos_of_ne_zero hne, h.den_pos, h.reduced, ?_⟩
  have e : ((h.num.natAbs : ℕ) : ℤ) = h.num := Int.natAbs_of_nonneg hnum.le
  have e3 : (((h.num.natAbs : ℕ) : ℤ) : ℚ) = ((h.num.natAbs : ℕ) : ℚ) := Int.cast_natCast _
  have e2 : ((h.num.natAbs : ℕ) : ℚ) = (h.num : ℚ) := by
    rw [← e3, e]
  rw [e2]
  exact Rat.mul_den_eq_num h

/-- A rational number is `n/d` with `d > 0` and `n, d` coprime. -/
theorem rat_data (τ : ℚ) :
    ∃ (d : ℕ) (n : ℤ), 0 < d ∧ Nat.Coprime n.natAbs d ∧ τ * (d : ℚ) = (n : ℚ) :=
  ⟨τ.den, τ.num, τ.den_pos, τ.reduced, Rat.mul_den_eq_num τ⟩

/-- `7` does not divide both of two coprime numbers. -/
theorem not_dvd_of_coprime {a b : ℕ} (h : Nat.Coprime a b) (ha : 7 ∣ a) : ¬ 7 ∣ b := by
  intro hb
  have hg : 7 ∣ Nat.gcd a b := Nat.dvd_gcd ha hb
  rw [Nat.Coprime.gcd_eq_one h] at hg
  exact absurd hg (by norm_num)

/-- The conditions `h ≠ 1`, `τ ≠ 1`, `τ ≠ h²` in terms of numerators and denominators. -/
theorem can_facts {h τ : ℚ} {M N d : ℕ} {n : ℤ} (hN : 0 < N) (hd : 0 < d)
    (hhN : h * (N : ℚ) = (M : ℚ)) (hτd : τ * (d : ℚ) = (n : ℚ)) (hh1 : h ≠ 1) (hτ1 : τ ≠ 1)
    (hτh : τ ≠ h ^ 2) :
    M ≠ N ∧ n ≠ (d : ℤ) ∧ n * (N : ℤ) ^ 2 ≠ (M : ℤ) ^ 2 * (d : ℤ) := by
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro e
    apply hh1
    have e2 : h * (N : ℚ) = 1 * (N : ℚ) := by
      rw [hhN, e, one_mul]
    exact mul_right_cancel₀ hNq e2
  · intro e
    apply hτ1
    have e2 : τ * (d : ℚ) = 1 * (d : ℚ) := by
      rw [hτd, e, one_mul, Int.cast_natCast]
    exact mul_right_cancel₀ hdq e2
  · intro e
    apply hτh
    have e' : (n : ℚ) * (N : ℚ) ^ 2 = (M : ℚ) ^ 2 * (d : ℚ) := by exact_mod_cast e
    have e3 : (τ - h ^ 2) * ((d : ℚ) * (N : ℚ) ^ 2) = 0 := by
      linear_combination ((N : ℚ) ^ 2) * hτd + e' - ((d : ℚ) * (h * (N : ℚ) + (M : ℚ))) * hhN
    rcases mul_eq_zero.mp e3 with h3 | h3
    · exact sub_eq_zero.mp h3
    · exfalso
      exact mul_ne_zero hdq (pow_ne_zero 2 hNq) h3

/-! ## The coefficient equations -/

section Lam

variable {K : Type*} [Field K] [CharZero K]

/-- `D ≠ 0`, `λ₁ = r`, `λ₂ = ⋯ = λ₅ = 0` for a canonical datum, with the matrix entries
written `1, -h, τ`. -/
theorem can_lam {ρ : K →+* ℝ} {h τ B C r : ℚ} {x y : K} (E : EData ρ 1 (-h) τ B C r x y) :
    hessDet 1 (-(h : K)) (τ : K) (x / (1 - x)) (y / (1 - y)) ≠ 0 ∧
      lam 1 (-(h : K)) (τ : K) (B : K) (C : K) (x / (1 - x)) (y / (1 - y)) 1 = (r : K) ∧
      ∀ j ∈ [2, 3, 4, 5],
        lam 1 (-(h : K)) (τ : K) (B : K) (C : K) (x / (1 - x)) (y / (1 - y)) j = 0 := by
  have hD := E.hD
  have hl1 := E.hl1
  rw [Rat.cast_one, Rat.cast_neg] at hD hl1
  refine ⟨hD, hl1, fun j hj => ?_⟩
  have hj' := E.hl j hj
  rw [Rat.cast_one, Rat.cast_neg] at hj'
  exact hj'

/-- The four letters `X, 1 + X, Y, 1 + Y` at a place where `x, 1 - x, y, 1 - y` are units. -/
theorem four_of_U {x y : K} (hx1 : x ≠ 1) (hy1 : y ≠ 1) (σ : K →ₐ[ℚ] PadicAlgCl 7)
    (h : ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1) :
    ‖emb σ (x / (1 - x))‖ = 1 ∧ ‖emb σ (1 + x / (1 - x))‖ = 1 ∧ ‖emb σ (y / (1 - y))‖ = 1 ∧
      ‖emb σ (1 + y / (1 - y))‖ = 1 := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have h1Y : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  have nX : ‖emb σ (x / (1 - x))‖ = 1 := by
    have e : emb σ (x / (1 - x)) * emb σ (1 - x) = emb σ x := by
      rw [← RingHom.map_mul (emb σ), hXx]
    have e2 := congrArg norm e
    rw [norm_mul, a2, mul_one, a1] at e2
    exact e2
  have nX1 : ‖emb σ (1 + x / (1 - x))‖ = 1 := by
    have e : emb σ (1 + x / (1 - x)) * emb σ (1 - x) = 1 := by
      rw [← RingHom.map_mul (emb σ), h1X, RingHom.map_one (emb σ)]
    have e2 := congrArg norm e
    rw [norm_mul, a2, mul_one, norm_one] at e2
    exact e2
  have nY : ‖emb σ (y / (1 - y))‖ = 1 := by
    have e : emb σ (y / (1 - y)) * emb σ (1 - y) = emb σ y := by
      rw [← RingHom.map_mul (emb σ), hYy]
    have e2 := congrArg norm e
    rw [norm_mul, a4, mul_one, a3] at e2
    exact e2
  have nY1 : ‖emb σ (1 + y / (1 - y))‖ = 1 := by
    have e : emb σ (1 + y / (1 - y)) * emb σ (1 - y) = 1 := by
      rw [← RingHom.map_mul (emb σ), h1Y, RingHom.map_one (emb σ)]
    have e2 := congrArg norm e
    rw [norm_mul, a4, mul_one, norm_one] at e2
    exact e2
  exact ⟨nX, nX1, nY, nY1⟩

end Lam

/-! ## Norms of quotients -/

/-- An integer prime to `7` is a unit of `ℂ₇`. -/
theorem norm_int_unit {n : ℤ} (h : ¬ 7 ∣ n.natAbs) : ‖(n : C7)‖ = 1 :=
  SemTr14.norm_int_eq_one ((Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr h)

/-- `q = M/N` with `M, N` prime to `7` is a unit. -/
theorem unit_of_mul_nat {q : ℚ} {M N : ℕ} (e : q * (N : ℚ) = (M : ℚ)) (hM : ¬ 7 ∣ M)
    (hN : ¬ 7 ∣ N) : ‖(q : C7)‖ = 1 := by
  have h := norm_mul_nat e
  rw [unit_of_not_dvd hN, unit_of_not_dvd hM, mul_one] at h
  exact h

/-- `q = M/N` with `N` prime to `7` is integral. -/
theorem le_of_mul_nat {q : ℚ} {M N : ℕ} (e : q * (N : ℚ) = (M : ℚ)) (hN : ¬ 7 ∣ N) :
    ‖(q : C7)‖ ≤ 1 := by
  have h := norm_mul_nat e
  rw [unit_of_not_dvd hN, mul_one] at h
  rw [h]
  exact FlatExtra.norm_nat_le M

/-- `q = n/d` with `d` prime to `7` is integral. -/
theorem le_of_mul_int {q : ℚ} {d : ℕ} {n : ℤ} (e : q * (d : ℚ) = (n : ℚ)) (hd : ¬ 7 ∣ d) :
    ‖(q : C7)‖ ≤ 1 := by
  have h := norm_mul_int e
  rw [unit_of_not_dvd hd, mul_one] at h
  rw [h]
  exact FlatExtra.norm_int_le n

/-- `q = n/d` with `7 ∣ d` and `n` prime to `7` has a pole. -/
theorem pole_of_mul_int {q : ℚ} {d : ℕ} {n : ℤ} (e : q * (d : ℚ) = (n : ℚ)) (hd : 7 ∣ d)
    (hn : ¬ 7 ∣ n.natAbs) : 1 < ‖(q : C7)‖ := by
  have h := norm_mul_int e
  rw [norm_int_unit hn] at h
  have hs : ‖(d : C7)‖ < 1 := small_of_dvd hd
  by_contra hle
  have hle' : ‖(q : C7)‖ ≤ 1 := not_lt.mp hle
  have h2 : ‖(q : C7)‖ * ‖(d : C7)‖ ≤ 1 * ‖(d : C7)‖ :=
    mul_le_mul_of_nonneg_right hle' (norm_nonneg _)
  linarith

/-! ## Elements of `ℤ₇` -/

/-- A rational number that is integral at `7` defines an element of `ℤ₇`. -/
theorem exists_zint {q : ℚ} (h : ‖(q : C7)‖ ≤ 1) : ∃ z : ℤ_[7], (z : ℚ_[7]) = (q : ℚ_[7]) :=
  ⟨⟨(q : ℚ_[7]), by
    rw [← norm_ratC q]
    exact h⟩, rfl⟩

/-- `N z = M` in `ℤ₇` for `z = q` and `q N = M`. -/
theorem zmul_nat {q : ℚ} {N M : ℕ} {z : ℤ_[7]} (hz : (z : ℚ_[7]) = (q : ℚ_[7]))
    (e : q * (N : ℚ) = (M : ℚ)) : (N : ℤ_[7]) * z = (M : ℤ_[7]) := by
  apply PadicInt.ext
  have h1 := congrArg (fun r : ℚ => (r : ℚ_[7])) e
  simp only [Rat.cast_mul, Rat.cast_natCast] at h1
  simp only [PadicInt.coe_mul, PadicInt.coe_natCast, hz]
  rw [mul_comm]
  exact h1

/-! ## Poles of the shifts -/

/-- One of two rational numbers is not integral. -/
theorem one_lt_max {B C : ℚ} (h : ¬(‖(B : C7)‖ ≤ 1 ∧ ‖(C : C7)‖ ≤ 1)) :
    1 < max ‖(B : C7)‖ ‖(C : C7)‖ := by
  by_cases hB : ‖(B : C7)‖ ≤ 1
  · have hC : 1 < ‖(C : C7)‖ := by
      by_contra hn
      exact h ⟨hB, not_lt.mp hn⟩
    exact lt_of_lt_of_le hC (le_max_right _ _)
  · exact lt_of_lt_of_le (not_le.mp hB) (le_max_left _ _)

/-- One of two rational numbers has norm at least `7`. -/
theorem seven_le_max {B C : ℚ} (h : ¬(‖(B : C7)‖ ≤ 1 ∧ ‖(C : C7)‖ ≤ 1)) :
    7 ≤ max ‖(B : C7)‖ ‖(C : C7)‖ := by
  by_cases hB : ‖(B : C7)‖ ≤ 1
  · have hC : 1 < ‖(C : C7)‖ := by
      by_contra hn
      exact h ⟨hB, not_lt.mp hn⟩
    exact le_trans (rat_pole hC) (le_max_right _ _)
  · exact le_trans (rat_pole (not_le.mp hB)) (le_max_left _ _)

/-- One of two rational numbers is not integral, in `ℚ₇`. -/
theorem one_lt_maxQ {B C : ℚ} (h : ¬(‖(B : C7)‖ ≤ 1 ∧ ‖(C : C7)‖ ≤ 1)) :
    1 < max ‖(B : ℚ_[7])‖ ‖(C : ℚ_[7])‖ := by
  rw [← norm_ratC B, ← norm_ratC C]
  exact one_lt_max h

/-- The norm in `ℚ₇` of a rational number that is integral in `ℂ₇`. -/
theorem normQ_le {B : ℚ} (h : ‖(B : C7)‖ ≤ 1) : ‖(B : ℚ_[7])‖ ≤ 1 := by
  rw [← norm_ratC B]
  exact h

/-! ## The inverse shift variables -/

/-- The inverse shift variables: `B = J - hK`, `C = -hJ + τK`, `r = Rscalar h τ J K R`. -/
theorem inv_shift {h τ B C r : ℚ} (hτh : τ ≠ h ^ 2) :
    ∃ J Kq R : ℚ, B = J - h * Kq ∧ C = -(h * J) + τ * Kq ∧ r = Shift11.Rscalar h τ J Kq R := by
  have hΔ : τ - h ^ 2 ≠ 0 := sub_ne_zero.mpr hτh
  have hi : (τ - h ^ 2) * (τ - h ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hΔ
  refine ⟨(τ * B + h * C) * (τ - h ^ 2)⁻¹, (h * B + C) * (τ - h ^ 2)⁻¹,
    (((τ * B + h * C) * (τ - h ^ 2)⁻¹) ^ 2 -
      2 * h * ((τ * B + h * C) * (τ - h ^ 2)⁻¹) * ((h * B + C) * (τ - h ^ 2)⁻¹) +
      τ * ((h * B + C) * (τ - h ^ 2)⁻¹) ^ 2) / 2 + 1 / 12 - r, ?_, ?_, ?_⟩
  · linear_combination (-B) * hi
  · linear_combination (-C) * hi
  · unfold Shift11.Rscalar
    ring

/-- `τ* ≠ (1/h)²` when `τ ≠ h²`, for `τ* = 1 + (1 - τ)/h²`. -/
theorem tauS_ne {h τ : ℚ} (hh0 : h ≠ 0) (hτh : τ ≠ h ^ 2) : Recip.tauS h τ ≠ h⁻¹ ^ 2 := by
  intro e
  apply hτh
  have hi : h * h⁻¹ = 1 := mul_inv_cancel₀ hh0
  have e2 : (Recip.tauS h τ - h⁻¹ ^ 2) * h ^ 2 = h ^ 2 - τ := by
    unfold Recip.tauS
    linear_combination (-τ * (h * h⁻¹ + 1)) * hi
  rw [e, sub_self, zero_mul] at e2
  linarith

end NahmDR.Entry
