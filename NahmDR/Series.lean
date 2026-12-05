import NahmDR.Naturality

/-!
# Formal power series facts for `cpow`, `expSeq` and `logSeq`

`Coefficients.lean` writes `exp` and `log` of a series directly on coefficient sequences. This
file connects those definitions to Mathlib's `PowerSeries` and proves the facts that the transport
under the reflection `J` needs.

* `cpow f k n` is the coefficient of `Xⁿ` in `(mk f)^k` (`cpow_eq_coeff`).
* `exp` satisfies `E' = f' E` (`derivative_expSeq`); with uniqueness for this equation,
  `exp (f + g) = exp f · exp g` (`expSeq_add`).
* `log (1 + u)` satisfies `(1 + u) L' = u'` (`derivative_logSeq`); hence the logarithm of a
  product is the sum of the logarithms (`logSeq_mul`).
* Rescaling `s ↦ c s` (`expSeq_scale`, `logSeq_scale`), `log (exp (c t)) = c t` (`logSeq_exp`),
  and the coefficients of `exp (c s²)` (`expSeq_sqSeq`).

Each identity is proved by comparing derivatives: a truncation of the defining sum differs from
the series only in high degree, which is enough to identify every coefficient.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NahmDR

open PowerSeries

/-! ## Coefficient sequences as power series -/

section Bridge

variable {R : Type*} [CommSemiring R]

theorem cauchy_eq_coeff (f g : ℕ → R) (n : ℕ) : cauchy f g n = coeff n (mk f * mk g) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk f) * coeff j (mk g)) n]
  simp only [cauchy, coeff_mk, Nat.succ_eq_add_one]

theorem mk_cpow (f : ℕ → R) (k : ℕ) : mk (cpow f k) = mk f ^ k := by
  induction k with
  | zero =>
    refine PowerSeries.ext fun n => ?_
    rw [coeff_mk, pow_zero, coeff_one]
    simp only [cpow, unitSeq]
  | succ k ih =>
    refine PowerSeries.ext fun n => ?_
    rw [coeff_mk, pow_succ, ← ih]
    simp only [cpow]
    exact cauchy_eq_coeff _ _ n

theorem cpow_eq_coeff (f : ℕ → R) (k n : ℕ) : cpow f k n = coeff n (mk f ^ k) := by
  rw [← mk_cpow, coeff_mk]

theorem X_dvd_mk {f : ℕ → R} (hf : f 0 = 0) : (X : PowerSeries R) ∣ mk f :=
  X_dvd_iff.mpr (by rw [constantCoeff_mk]; exact hf)

/-- If `f 0 = 0`, then `f^k` has no terms below degree `k`. -/
theorem cpow_eq_zero_of_lt {f : ℕ → R} (hf : f 0 = 0) {k n : ℕ} (h : n < k) :
    cpow f k n = 0 := by
  rw [cpow_eq_coeff]
  exact X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_mk hf) k) n h

theorem mk_add (f g : ℕ → R) : mk (fun k => f k + g k) = mk f + mk g := by
  refine PowerSeries.ext fun n => ?_
  simp only [map_add, coeff_mk]

theorem X_pow_dvd_derivative {N : ℕ} {A : PowerSeries R} (h : (X : PowerSeries R) ^ (N + 1) ∣ A) :
    (X : PowerSeries R) ^ N ∣ derivative R A := by
  rw [X_pow_dvd_iff] at h ⊢
  intro m hm
  rw [coeff_derivative, h (m + 1) (by omega), zero_mul]

/-- The derivative of `c · Q` for a constant `c`. -/
theorem dC_mul (a : R) (Q : PowerSeries R) :
    derivative R (PowerSeries.C a * Q) = PowerSeries.C a * derivative R Q := by
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]

/-- A sum over `0, …, 2j` whose odd terms vanish is the sum of its even terms. -/
theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (h : ℕ → M) (j : ℕ)
    (hodd : ∀ i < j, h (2 * i + 1) = 0) :
    ∑ m ∈ Finset.range (2 * j + 1), h m = ∑ i ∈ Finset.range (j + 1), h (2 * i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih (fun i hi => hodd i (by omega)), hodd j (by omega), add_zero,
      Finset.sum_range_succ (fun i => h (2 * i)) (j + 1), show 2 * j + 1 + 1 = 2 * (j + 1) by ring]

end Bridge

/-! ## Uniqueness from the derivative -/

section Unique

variable {R : Type*} [CommRing R] [NoZeroDivisors R]

/-- A series is determined by its constant term and its derivative. -/
theorem eq_of_derivative_eq (hn : ∀ n : ℕ, (n : R) + 1 ≠ 0) {G H : PowerSeries R}
    (hD : derivative R G = derivative R H) (h0 : constantCoeff G = constantCoeff H) : G = H := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h0]
  | succ n =>
    have e := congrArg (coeff n) hD
    rw [coeff_derivative, coeff_derivative] at e
    exact mul_right_cancel₀ (hn n) e

/-- Uniqueness of solutions of `G' = A G` with a given constant term. -/
theorem eq_of_derivative_eq_mul (hn : ∀ n : ℕ, (n : R) + 1 ≠ 0) {A G H : PowerSeries R}
    (hG : derivative R G = A * G) (hH : derivative R H = A * H)
    (h0 : constantCoeff G = constantCoeff H) : G = H := by
  have hW : derivative R (G - H) = A * (G - H) := by rw [map_sub, hG, hH, mul_sub]
  have hc : constantCoeff (G - H) = 0 := by rw [map_sub, h0, sub_self]
  have key : ∀ n, coeff n (G - H) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => rw [coeff_zero_eq_constantCoeff_apply, hc]
      | succ n =>
        have hz : coeff n (A * (G - H)) = 0 := by
          rw [coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hp' := Finset.mem_antidiagonal.mp hp
          rw [ih p.2 (by omega), mul_zero]
        have e := congrArg (coeff n) hW
        rw [coeff_derivative, hz] at e
        exact (mul_eq_zero.mp e).resolve_right (hn n)
  rw [← sub_eq_zero]
  exact PowerSeries.ext fun n => by rw [key n, map_zero]

end Unique

/-! ## Rescaling `s ↦ c s` -/

theorem cpow_scale {R : Type*} [CommSemiring R] (c : R) (f : ℕ → R) (k n : ℕ) :
    cpow (fun i => c ^ i * f i) k n = c ^ n * cpow f k n := by
  induction k generalizing n with
  | zero =>
    simp only [cpow, unitSeq]
    split_ifs with h
    · rw [h, pow_zero, mul_one]
    · rw [mul_zero]
  | succ k ih =>
    simp only [cpow, cauchy]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ih i]
    calc c ^ i * cpow f k i * (c ^ (n - i) * f (n - i))
        = (c ^ i * c ^ (n - i)) * (cpow f k i * f (n - i)) := by ring
      _ = c ^ n * (cpow f k i * f (n - i)) := by rw [← pow_add, Nat.add_sub_of_le hi']

variable {F : Type*} [Field F] [CharZero F]

theorem expSeq_scale (c : MvPolynomial (Fin 2) F) (f : ℕ → MvPolynomial (Fin 2) F) (n : ℕ) :
    expSeq (fun i => c ^ i * f i) n = c ^ n * expSeq f n := by
  simp only [expSeq, cpow_scale, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem logSeq_scale (c : F) (u : ℕ → F) (n : ℕ) :
    logSeq (fun i => c ^ i * u i) n = c ^ n * logSeq u n := by
  simp only [logSeq, cpow_scale, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-! ## The exponential -/

theorem natCast_add_one_ne_zero_mv (n : ℕ) : ((n : MvPolynomial (Fin 2) F) + 1) ≠ 0 := by
  have h : ((n : MvPolynomial (Fin 2) F) + 1) = MvPolynomial.C ((n : F) + 1) := by
    rw [map_add, map_one, map_natCast]
  rw [h, ne_eq, MvPolynomial.C_eq_zero]
  exact Nat.cast_add_one_ne_zero n

theorem fact_inv_mul (n : ℕ) :
    (Nat.factorial (n + 1) : F)⁻¹ * ((n + 1 : ℕ) : F) = (Nat.factorial n : F)⁻¹ := by
  have h1 : ((n + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.add_one_ne_zero n)
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm ((n + 1 : ℕ) : F)⁻¹, mul_assoc,
    inv_mul_cancel₀ h1, mul_one]

theorem expSeq_zero (f : ℕ → MvPolynomial (Fin 2) F) : expSeq f 0 = 1 := by
  simp [expSeq, cpow, unitSeq]

/-- The truncation `∑_{k ≤ N} P^k / k!`. -/
def expT (P : PowerSeries (MvPolynomial (Fin 2) F)) (N : ℕ) : PowerSeries (MvPolynomial (Fin 2) F) :=
  ∑ k ∈ Finset.range (N + 1), PowerSeries.C (MvPolynomial.C ((Nat.factorial k : F)⁻¹)) * P ^ k

theorem coeff_expT {f : ℕ → MvPolynomial (Fin 2) F} (hf : f 0 = 0) {m N : ℕ} (hm : m ≤ N) :
    coeff m (expT (mk f) N) = expSeq f m := by
  simp only [expT, expSeq, map_sum, coeff_C_mul, ← cpow_eq_coeff]
  symm
  refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
  · rw [Finset.mem_range] at hk ⊢
    omega
  · rw [Finset.mem_range] at hk
    rw [cpow_eq_zero_of_lt (k := k) (n := m) hf (by omega), mul_zero]

theorem expT_approx {f : ℕ → MvPolynomial (Fin 2) F} (hf : f 0 = 0) (N : ℕ) :
    (X : PowerSeries (MvPolynomial (Fin 2) F)) ^ (N + 1) ∣ mk (expSeq f) - expT (mk f) N := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, coeff_mk, coeff_expT (m := m) (N := N) hf (by omega), sub_self]

theorem expT_succ (P : PowerSeries (MvPolynomial (Fin 2) F)) (N : ℕ) :
    expT P (N + 1) = expT P N +
      PowerSeries.C (MvPolynomial.C ((Nat.factorial (N + 1) : F)⁻¹)) * P ^ (N + 1) := by
  simp only [expT]
  rw [Finset.sum_range_succ]

theorem derivative_expT (P : PowerSeries (MvPolynomial (Fin 2) F)) (N : ℕ) :
    derivative (MvPolynomial (Fin 2) F) (expT P (N + 1)) = derivative (MvPolynomial (Fin 2) F) P * expT P N := by
  induction N with
  | zero =>
    rw [expT_succ]
    simp [expT]
  | succ N ih =>
    rw [expT_succ P (N + 1), map_add, ih, dC_mul, Derivation.leibniz_pow, expT_succ P N]
    have hs : PowerSeries.C (MvPolynomial.C ((Nat.factorial (N + 1 + 1) : F)⁻¹)) *
        ((N + 1 + 1 : ℕ) : PowerSeries (MvPolynomial (Fin 2) F)) =
        PowerSeries.C (MvPolynomial.C ((Nat.factorial (N + 1) : F)⁻¹)) := by
      rw [← fact_inv_mul (F := F) (N + 1), map_mul, map_mul, map_natCast, map_natCast]
    simp only [add_tsub_cancel_right, smul_eq_mul, nsmul_eq_mul]
    rw [← hs]
    ring

/-- **The exponential satisfies `E' = f' E`.** -/
theorem derivative_expSeq {f : ℕ → MvPolynomial (Fin 2) F} (hf : f 0 = 0) :
    derivative (MvPolynomial (Fin 2) F) (mk (expSeq f)) = derivative (MvPolynomial (Fin 2) F) (mk f) * mk (expSeq f) := by
  refine PowerSeries.ext fun n => ?_
  have h1 := X_pow_dvd_derivative (expT_approx hf (n + 1 + 1))
  rw [map_sub, derivative_expT] at h1
  have h2 := Dvd.dvd.mul_left (expT_approx hf (n + 1)) (derivative (MvPolynomial (Fin 2) F) (mk f))
  have h3 : (X : PowerSeries (MvPolynomial (Fin 2) F)) ^ (n + 1 + 1) ∣
      derivative (MvPolynomial (Fin 2) F) (mk (expSeq f)) - derivative (MvPolynomial (Fin 2) F) (mk f) * mk (expSeq f) := by
    convert dvd_sub h1 h2 using 1
    ring
  rw [← sub_eq_zero, ← map_sub]
  exact X_pow_dvd_iff.mp h3 n (by omega)

/-- **`exp (f + g) = exp f · exp g`.** -/
theorem expSeq_add (f g : ℕ → MvPolynomial (Fin 2) F) (hf : f 0 = 0) (hg : g 0 = 0) (n : ℕ) :
    expSeq (fun k => f k + g k) n = cauchy (expSeq f) (expSeq g) n := by
  have hfg : (fun k => f k + g k) 0 = 0 := by simp [hf, hg]
  have key : mk (expSeq (fun k => f k + g k)) = mk (expSeq f) * mk (expSeq g) := by
    refine eq_of_derivative_eq_mul natCast_add_one_ne_zero_mv
      (derivative_expSeq (f := fun k => f k + g k) hfg) ?_ ?_
    · rw [Derivation.leibniz, derivative_expSeq hf, derivative_expSeq hg, mk_add, map_add,
        smul_eq_mul, smul_eq_mul]
      ring
    · rw [map_mul, constantCoeff_mk, constantCoeff_mk, constantCoeff_mk, expSeq_zero, expSeq_zero,
        expSeq_zero, mul_one]
  rw [cauchy_eq_coeff, ← key, coeff_mk]

/-! ## `exp (c s²)` -/

/-- The series `c s²`. -/
def sqSeq (c : F) : ℕ → MvPolynomial (Fin 2) F :=
  fun n => if n = 2 then MvPolynomial.C c else 0

/-- The coefficients of `exp (c s²) = ∑ cⁱ s²ⁱ / i!`. -/
def sqCoeff (c : F) (m : ℕ) : F :=
  if m % 2 = 0 then c ^ (m / 2) / (Nat.factorial (m / 2) : F) else 0

theorem derivative_mk_sqSeq (c : F) :
    derivative (MvPolynomial (Fin 2) F) (mk (sqSeq c)) = PowerSeries.C (MvPolynomial.C (2 * c)) * X := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_derivative, coeff_mk, coeff_C_mul, coeff_X]
  simp only [sqSeq]
  by_cases h : n = 1
  · subst h
    have h2 : (MvPolynomial.C (2 : F) : MvPolynomial (Fin 2) F) = 2 := by
      simpa using map_natCast (MvPolynomial.C (σ := Fin 2) (R := F)) 2
    first
    | (simp [map_mul, h2]; done)
    | (simp [map_mul, h2]; ring)
  · rw [if_neg (show n + 1 ≠ 2 by omega), if_neg h, zero_mul, mul_zero]

theorem sq_coeff_identity (c : F) (k : ℕ) :
    c ^ (k + 1) / (Nat.factorial (k + 1) : F) * (((2 * k + 1 : ℕ) : F) + 1) =
      2 * c * (c ^ k / (Nat.factorial k : F)) := by
  have hk : (Nat.factorial k : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : F) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  rw [Nat.factorial_succ]
  push_cast
  first
  | (field_simp; done)
  | (field_simp; ring)

/-- **`exp (c s²)`.** -/
theorem expSeq_sqSeq (c : F) (m : ℕ) : expSeq (sqSeq c) m = MvPolynomial.C (sqCoeff c m) := by
  have key : mk (expSeq (sqSeq c)) = mk (fun m => MvPolynomial.C (sqCoeff c m)) := by
    refine eq_of_derivative_eq_mul natCast_add_one_ne_zero_mv
      (derivative_expSeq (f := sqSeq c) (by simp [sqSeq])) ?_ ?_
    · rw [derivative_mk_sqSeq]
      refine PowerSeries.ext fun n => ?_
      rw [coeff_derivative, coeff_mk, mul_assoc, coeff_C_mul]
      cases n with
      | zero =>
        rw [coeff_zero_X_mul, mul_zero]
        simp [sqCoeff]
      | succ n =>
        rw [coeff_succ_X_mul, coeff_mk]
        obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
        · have e1 : (2 * k + 1 + 1) % 2 = 0 := by omega
          have e2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
          have e3 : (2 * k) % 2 = 0 := by omega
          have e4 : (2 * k) / 2 = k := by omega
          have hc : ((2 * k + 1 : ℕ) : MvPolynomial (Fin 2) F) + 1 =
              MvPolynomial.C (((2 * k + 1 : ℕ) : F) + 1) := by
            rw [map_add, map_one, map_natCast]
          simp only [sqCoeff]
          rw [if_pos e1, if_pos e3, e2, e4, hc, ← map_mul, ← map_mul, sq_coeff_identity]
        · have o1 : ¬ (2 * k + 1 + 1 + 1) % 2 = 0 := by omega
          have o2 : ¬ (2 * k + 1) % 2 = 0 := by omega
          simp only [sqCoeff]
          rw [if_neg o1, if_neg o2]
          simp only [map_zero, zero_mul, mul_zero]
    · rw [constantCoeff_mk, constantCoeff_mk, expSeq_zero]
      simp [sqCoeff]
  have := congrArg (coeff m) key
  rwa [coeff_mk, coeff_mk] at this

/-! ## The logarithm -/

theorem logSeq_zero (u : ℕ → F) : logSeq u 0 = 0 := by
  simp [logSeq]

/-- The truncation `∑_{1 ≤ k ≤ N} (-1)^{k+1} P^k / k`. -/
def logT (P : PowerSeries F) (N : ℕ) : PowerSeries F :=
  ∑ k ∈ Finset.range (N + 1),
    PowerSeries.C (if k = 0 then (0 : F) else (-1 : F) ^ (k + 1) / (k : F)) * P ^ k

theorem coeff_logT {u : ℕ → F} (hu : u 0 = 0) {m N : ℕ} (hm : m ≤ N) :
    coeff m (logT (mk u) N) = logSeq u m := by
  simp only [logT, logSeq, map_sum, coeff_C_mul, ← cpow_eq_coeff, ite_mul, zero_mul]
  symm
  refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
  · rw [Finset.mem_range] at hk ⊢
    omega
  · rw [Finset.mem_range] at hk
    rw [cpow_eq_zero_of_lt (k := k) (n := m) hu (by omega), mul_zero, ite_self]

theorem logT_approx {u : ℕ → F} (hu : u 0 = 0) (N : ℕ) :
    (X : PowerSeries F) ^ (N + 1) ∣ mk (logSeq u) - logT (mk u) N := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, coeff_mk, coeff_logT (m := m) (N := N) hu (by omega), sub_self]

theorem logT_succ (P : PowerSeries F) (N : ℕ) :
    logT P (N + 1) = logT P N +
      PowerSeries.C ((-1 : F) ^ (N + 1 + 1) / ((N + 1 : ℕ) : F)) * P ^ (N + 1) := by
  simp only [logT]
  rw [Finset.sum_range_succ, if_neg (Nat.add_one_ne_zero N)]

theorem derivative_logT (P : PowerSeries F) (N : ℕ) :
    (1 + P) * derivative F (logT P N) = derivative F P * (1 - (-1) ^ N * P ^ N) := by
  induction N with
  | zero => simp [logT]
  | succ N ih =>
    rw [logT_succ, map_add, mul_add, ih, dC_mul, Derivation.leibniz_pow]
    simp only [add_tsub_cancel_right, smul_eq_mul, nsmul_eq_mul]
    have hs : PowerSeries.C ((-1 : F) ^ (N + 1 + 1) / ((N + 1 : ℕ) : F)) *
        ((N + 1 : ℕ) : PowerSeries F) = (-1) ^ N := by
      have hne : ((N + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.add_one_ne_zero N)
      have hs' : (-1 : F) ^ (N + 1 + 1) / ((N + 1 : ℕ) : F) * ((N + 1 : ℕ) : F) = (-1) ^ N := by
        first
        | (field_simp; done)
        | (field_simp; ring)
      rw [← map_natCast (PowerSeries.C (R := F)) (N + 1), ← map_mul, hs', map_pow, map_neg, map_one]
    rw [← mul_assoc (PowerSeries.C ((-1 : F) ^ (N + 1 + 1) / ((N + 1 : ℕ) : F))), hs]
    ring

/-- **The logarithm satisfies `(1 + u) L' = u'`.** -/
theorem derivative_logSeq {u : ℕ → F} (hu : u 0 = 0) :
    (1 + mk u) * derivative F (mk (logSeq u)) = derivative F (mk u) := by
  refine PowerSeries.ext fun n => ?_
  have h1 := Dvd.dvd.mul_left (X_pow_dvd_derivative (logT_approx hu (n + 1))) (1 + mk u)
  rw [map_sub, mul_sub, derivative_logT] at h1
  have h2 : (X : PowerSeries F) ^ (n + 1) ∣
      derivative F (mk u) * ((-1) ^ (n + 1) * mk u ^ (n + 1)) :=
    Dvd.dvd.mul_left (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (X_dvd_mk hu) _) _) _
  have h3 : (X : PowerSeries F) ^ (n + 1) ∣
      (1 + mk u) * derivative F (mk (logSeq u)) - derivative F (mk u) := by
    convert dvd_sub h1 h2 using 1
    ring
  rw [← sub_eq_zero, ← map_sub]
  exact X_pow_dvd_iff.mp h3 n (by omega)

/-- **The logarithm of a product is the sum of the logarithms.** -/
theorem logSeq_mul {u v w : ℕ → F} (hu : u 0 = 0) (hv : v 0 = 0)
    (h : 1 + mk w = (1 + mk u) * (1 + mk v)) (n : ℕ) :
    logSeq w n = logSeq u n + logSeq v n := by
  have hw : w 0 = 0 := by
    have := congrArg constantCoeff h
    simpa [hu, hv] using this
  have hne : (1 + mk w : PowerSeries F) ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h0
    simp [hw] at this
  have key : mk (logSeq w) = mk (logSeq u) + mk (logSeq v) := by
    refine eq_of_derivative_eq (fun n => Nat.cast_add_one_ne_zero n) ?_ ?_
    · apply mul_left_cancel₀ hne
      have hd : derivative F (mk w) = derivative F ((1 + mk u) * (1 + mk v)) := by
        rw [← h, map_add, Derivation.map_one_eq_zero, zero_add]
      rw [derivative_logSeq hw, map_add, mul_add, h, hd, Derivation.leibniz, smul_eq_mul,
        smul_eq_mul, map_add, Derivation.map_one_eq_zero, zero_add, map_add,
        Derivation.map_one_eq_zero, zero_add, ← derivative_logSeq hu, ← derivative_logSeq hv]
      ring
    · rw [map_add, constantCoeff_mk, constantCoeff_mk, constantCoeff_mk, logSeq_zero, logSeq_zero,
        logSeq_zero, add_zero]
  have := congrArg (coeff n) key
  rwa [map_add, coeff_mk, coeff_mk, coeff_mk] at this

theorem one_add_mk_ite (s : ℕ → F) (h0 : s 0 = 1) :
    1 + mk (fun k => if k = 0 then (0 : F) else s k) = mk s := by
  refine PowerSeries.ext fun m => ?_
  rw [map_add, coeff_one, coeff_mk, coeff_mk]
  cases m with
  | zero => simp [h0]
  | succ m => simp

theorem derivative_expc (c : F) :
    derivative F (mk (fun k => c ^ k / (Nat.factorial k : F))) =
      PowerSeries.C c * mk (fun k => c ^ k / (Nat.factorial k : F)) := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_derivative, coeff_C_mul]
  simp only [coeff_mk]
  have hm : (Nat.factorial m : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : (m : F) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  rw [Nat.factorial_succ]
  push_cast
  first
  | (field_simp; done)
  | (field_simp; ring)

/-- **`log (exp (c t)) = c t`.** -/
theorem logSeq_exp (c : F) (n : ℕ) :
    logSeq (fun k => if k = 0 then (0 : F) else c ^ k / (Nat.factorial k : F)) n =
      if n = 1 then c else 0 := by
  have hu : (fun k => if k = 0 then (0 : F) else c ^ k / (Nat.factorial k : F)) 0 = 0 := by simp
  have h1 := one_add_mk_ite (fun k => c ^ k / (Nat.factorial k : F)) (by simp)
  have hne : mk (fun k => c ^ k / (Nat.factorial k : F)) ≠ 0 := by
    intro h0
    have := congrArg (coeff 0) h0
    simp at this
  have hdu : derivative F (mk (fun k => if k = 0 then (0 : F) else c ^ k / (Nat.factorial k : F))) =
      PowerSeries.C c * mk (fun k => c ^ k / (Nat.factorial k : F)) := by
    rw [← derivative_expc, ← h1, map_add, Derivation.map_one_eq_zero, zero_add]
  have key : mk (logSeq (fun k => if k = 0 then (0 : F) else c ^ k / (Nat.factorial k : F))) =
      PowerSeries.C c * X := by
    refine eq_of_derivative_eq (fun n => Nat.cast_add_one_ne_zero n) ?_ ?_
    · apply mul_left_cancel₀ hne
      have h := derivative_logSeq
        (u := fun k => if k = 0 then (0 : F) else c ^ k / (Nat.factorial k : F)) hu
      rw [h1] at h
      rw [h, hdu, dC_mul, derivative_X, mul_one]
      ring
    · rw [constantCoeff_mk, logSeq_zero]
      simp
  have := congrArg (coeff n) key
  rw [coeff_mk, coeff_C_mul, coeff_X] at this
  rw [this]
  split_ifs <;> simp

end NahmDR
