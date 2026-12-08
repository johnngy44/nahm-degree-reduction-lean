import NahmDR.FamilyHRoot
import NahmDR.FPoly

/-!
# Family H: the Nahm relation and the reduction of the minimal polynomial

Row E1a.H of Table 6 (Section 7 of "A complete classification of modular Nahm sums of rank two",
arXiv:2611.12868). Family H is `A = (1, -1; -1, τ)` with `τ > 1`. The first Nahm equation gives
`y = x/(1 - x)`; the second then reads `(1 - y)/(1 + y) = y^{τ - 1}`, so with `τ - 1 = m/n`

  `(1 - y)ⁿ = yᵐ (1 + y)ⁿ`   (`famH_rel`).

Hence `X = y` is a root of the monic `f = Xᵐ (X + 1)ⁿ - (1 - X)ⁿ ∈ ℤ[X]` (`fH_monic`): `X` is an
algebraic integer, and the reduction `μ̄` of its minimal polynomial divides `f̄`; since
`f̄(0) = -1`, `f̄(1) = 2ⁿ`, `f̄(-1) = -2ⁿ`, `μ̄` is coprime to `X`, `X - 1`, `X + 1`
(`famH_mod7`).

Multiplicities (`deriv_identity`): `X (1 - X²) f' = K f + (1 - X)ⁿ L` with
`L = m (1 - X²) + 2n X = n D_N`. So a square factor `p²` of `μ̄` gives `p ∣ L̄`, and a cube factor
`p³` gives `p² ∣ L̄` (`sq_dvd_L`, `cube_dvd_L`).
-/

set_option linter.unusedSectionVars false

namespace NahmDR

namespace FamilyH

open Polynomial

/-! ## The relation -/

theorem famH_rel_real (t : ℝ) (m n : ℕ) (hn : 0 < n) (ht : t = (m : ℝ) / (n : ℝ)) (y : ℝ)
    (hy : 0 < y) (h : 1 - y = (1 + y) * y ^ t) : (1 - y) ^ n = y ^ m * (1 + y) ^ n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpow : (y ^ t) ^ n = y ^ m := by
    rw [← Real.rpow_natCast (y ^ t) n, ← Real.rpow_mul hy.le, ht, div_mul_cancel₀ (m : ℝ) hn0,
      Real.rpow_natCast]
  rw [h, mul_pow, hpow, mul_comm]

/-- **The Nahm relation of family H.** With `m = num (τ - 1)` and `n = den (τ - 1)`. -/
theorem famH_rel (τ : ℚ) (hτ : 1 < τ) (x y : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hN₁ : 1 - x = x ^ ((1 : ℚ) : ℝ) * y ^ ((-1 : ℚ) : ℝ))
    (hN₂ : 1 - y = x ^ ((-1 : ℚ) : ℝ) * y ^ ((τ : ℚ) : ℝ)) :
    y = x / (1 - x) ∧ 1 ≤ (τ - 1).num.toNat ∧
      (1 - y) ^ (τ - 1).den = y ^ (τ - 1).num.toNat * (1 + y) ^ (τ - 1).den := by
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hx1' : (1 : ℝ) - x ≠ 0 := hx1.ne'
  have hy0 : 0 < y := hy.1
  have hyX : y = x / (1 - x) := by
    have e := hN₁
    rw [show ((1 : ℚ) : ℝ) = 1 by norm_num, show ((-1 : ℚ) : ℝ) = -1 by norm_num, Real.rpow_one,
      Real.rpow_neg_one] at e
    rw [eq_div_iff hx1']
    field_simp at e
    linear_combination e
  have hxY : x = y / (1 + y) := by
    rw [eq_div_iff (show (0 : ℝ) < 1 + y by linarith).ne', hyX]
    field_simp
    ring
  have h2 : 1 - y = (1 + y) * y ^ ((τ : ℝ) - 1) := by
    have e := hN₂
    rw [show ((-1 : ℚ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, hxY, inv_div] at e
    rw [Real.rpow_sub_one hy0.ne', e, div_mul_eq_mul_div, mul_div_assoc]
  have hpos : 0 < (τ - 1).num := Rat.num_pos.mpr (by linarith)
  have hm : (((τ - 1).num.toNat : ℕ) : ℤ) = (τ - 1).num := Int.toNat_of_nonneg hpos.le
  have ht : (τ : ℝ) - 1 = ((τ - 1).num.toNat : ℝ) / ((τ - 1).den : ℝ) := by
    have h1 : ((τ - 1 : ℚ) : ℝ) = ((τ - 1).num : ℝ) / ((τ - 1).den : ℝ) := by
      rw [Rat.cast_def]
    rw [← hm] at h1
    push_cast at h1
    exact h1
  refine ⟨hyX, ?_, famH_rel_real _ _ _ (τ - 1).den_pos ht y hy0 h2⟩
  omega

/-! ## Integrality and the reduction -/

/-- `Xᵐ (X + 1)ⁿ - (1 - X)ⁿ`. -/
noncomputable def fH (R : Type*) [CommRing R] (m n : ℕ) : R[X] :=
  X ^ m * (X + 1) ^ n - (1 - X) ^ n

theorem fH_monic (m n : ℕ) (hm : 1 ≤ m) : (fH ℤ m n).Monic := by
  have hm1 : (X + 1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1 : ℤ)
  have hd1 : (X + 1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℤ)
  have hP : (X ^ m * (X + 1) ^ n : ℤ[X]).Monic := (monic_X_pow m).mul (hm1.pow n)
  have hPd : (X ^ m * (X + 1) ^ n : ℤ[X]).natDegree = m + n := by
    rw [(monic_X_pow m).natDegree_mul (hm1.pow n), natDegree_X_pow, hm1.natDegree_pow n,
      hd1, mul_one]
  have hQd : ((1 - X) ^ n : ℤ[X]).natDegree ≤ n := by
    have h1 : (1 - X : ℤ[X]).natDegree ≤ 1 := by compute_degree
    calc ((1 - X) ^ n : ℤ[X]).natDegree ≤ n * (1 - X : ℤ[X]).natDegree := natDegree_pow_le
      _ ≤ n * 1 := Nat.mul_le_mul_left n h1
      _ = n := mul_one n
  unfold fH
  apply hP.sub_of_left
  apply Polynomial.degree_lt_degree
  rw [hPd]
  omega

theorem map_fH (m n : ℕ) : (fH ℤ m n).map (Int.castRingHom (ZMod 7)) = fH (ZMod 7) m n := by
  simp [fH]

theorem eval_fH {R : Type*} [CommRing R] (m n : ℕ) (c : R) :
    (fH R m n).eval c = c ^ m * (c + 1) ^ n - (1 - c) ^ n := by
  simp [fH]

theorem coprime_of_eval {μ f : (ZMod 7)[X]} (hμ : μ ∣ f) {c : ZMod 7} (hc : f.eval c ≠ 0) :
    IsCoprime μ (X - C c) := by
  have h1 : IsCoprime (X - C c) f := by
    rw [(Polynomial.irreducible_X_sub_C c).coprime_iff_not_dvd, Polynomial.dvd_iff_isRoot]
    exact hc
  exact (h1.of_isCoprime_of_dvd_right hμ).symm

/-- **The reduction of the minimal polynomial.** -/
theorem famH_mod7 {Xv : ℝ} (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hrel : (1 - Xv) ^ n = Xv ^ m * (1 + Xv) ^ n) :
    IsIntegral ℤ Xv ∧ (minpoly ℤ Xv).map (Int.castRingHom (ZMod 7)) ∣ fH (ZMod 7) m n ∧
      IsCoprime ((minpoly ℤ Xv).map (Int.castRingHom (ZMod 7))) X ∧
      IsCoprime ((minpoly ℤ Xv).map (Int.castRingHom (ZMod 7))) (X - 1) ∧
      IsCoprime ((minpoly ℤ Xv).map (Int.castRingHom (ZMod 7))) (X + 1) := by
  have haeval : aeval Xv (fH ℤ m n) = 0 := by
    simp only [fH, map_sub, map_mul, map_pow, map_add, aeval_X, map_one]
    rw [hrel]
    ring
  have hint : IsIntegral ℤ Xv := ⟨fH ℤ m n, fH_monic m n hm, haeval⟩
  have hdvd := minpoly.isIntegrallyClosed_dvd hint haeval
  have hdvd7 := Polynomial.map_dvd (Int.castRingHom (ZMod 7)) hdvd
  rw [map_fH] at hdvd7
  have h2 : (2 : ZMod 7) ^ n ≠ 0 := pow_ne_zero n (by decide)
  have e0 : (fH (ZMod 7) m n).eval 0 ≠ 0 := by
    rw [eval_fH, zero_pow (show m ≠ 0 by omega)]
    simp
  have e1 : (fH (ZMod 7) m n).eval 1 ≠ 0 := by
    rw [eval_fH, sub_self, zero_pow (show n ≠ 0 by omega), sub_zero, one_pow, one_mul]
    have e : (1 + 1 : ZMod 7) = 2 := by norm_num
    rw [e]
    exact h2
  have em : (fH (ZMod 7) m n).eval (-1) ≠ 0 := by
    rw [eval_fH, neg_add_cancel, zero_pow (show n ≠ 0 by omega), mul_zero, zero_sub, neg_ne_zero]
    have e : (1 - -1 : ZMod 7) = 2 := by norm_num
    rw [e]
    exact h2
  refine ⟨hint, hdvd7, ?_, ?_, ?_⟩
  · have := coprime_of_eval hdvd7 e0
    simpa using this
  · have := coprime_of_eval hdvd7 e1
    simpa using this
  · have := coprime_of_eval hdvd7 em
    simpa using this

/-! ## Multiplicities -/

/-- `X (1 - X²) f' = K f + (1 - X)ⁿ L`. -/
theorem deriv_identity {R : Type*} [CommRing R] (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    X * (1 - X ^ 2) * derivative (fH R m n) =
      (C (m : R) * (1 - X ^ 2) + C (n : R) * X * (1 - X)) * fH R m n +
        (1 - X) ^ n * (C (m : R) * (1 - X ^ 2) + C (2 * n : R) * X) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [fH, derivative_sub, derivative_one, derivative_mul, derivative_X_pow, derivative_pow,
    derivative_add, derivative_X, add_zero, zero_sub, mul_one, Nat.add_sub_cancel, map_natCast,
    map_mul, map_ofNat]
  push_cast
  ring

theorem coprime_one_sub_X {μ p : (ZMod 7)[X]} (hcop : IsCoprime μ (X - 1)) (hp : p ∣ μ) (n : ℕ) :
    IsCoprime p ((1 - X) ^ n) := by
  have h1 : IsCoprime p (X - 1) := hcop.of_isCoprime_of_dvd_left hp
  have h2 : IsCoprime p (1 - X) := by
    have := h1.neg_right
    rwa [neg_sub] at this
  exact h2.pow_right

/-- A square factor of `μ̄` divides `L̄ = m (1 - X²) + 2n X`. -/
theorem sq_dvd_L {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {μ p : (ZMod 7)[X]}
    (hμ : μ ∣ fH (ZMod 7) m n) (hcop : IsCoprime μ (X - 1)) (hp : p ^ 2 ∣ μ) :
    p ∣ C (m : ZMod 7) * (1 - X ^ 2) + C (2 * n : ZMod 7) * X := by
  have hpf : p ^ 2 ∣ fH (ZMod 7) m n := hp.trans hμ
  have hd : p ∣ derivative (fH (ZMod 7) m n) := by
    have := pow_sub_one_dvd_derivative_of_pow_dvd hpf
    simpa using this
  have hp1 : p ∣ fH (ZMod 7) m n := (dvd_pow_self p two_ne_zero).trans hpf
  have hid := deriv_identity (R := ZMod 7) m n hm hn
  have h1 : p ∣ (1 - X) ^ n * (C (m : ZMod 7) * (1 - X ^ 2) + C (2 * n : ZMod 7) * X) := by
    have e : (1 - X) ^ n * (C (m : ZMod 7) * (1 - X ^ 2) + C (2 * n : ZMod 7) * X) =
        X * (1 - X ^ 2) * derivative (fH (ZMod 7) m n) -
          (C (m : ZMod 7) * (1 - X ^ 2) + C (n : ZMod 7) * X * (1 - X)) * fH (ZMod 7) m n := by
      rw [hid]
      ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hp1 _)
  exact (coprime_one_sub_X hcop ((dvd_pow_self p two_ne_zero).trans hp) n).dvd_of_dvd_mul_left h1

/-- A cube factor `p³` of `μ̄` gives `p² ∣ L̄`. -/
theorem cube_dvd_L {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {μ p : (ZMod 7)[X]}
    (hμ : μ ∣ fH (ZMod 7) m n) (hcop : IsCoprime μ (X - 1)) (hp : p ^ 3 ∣ μ) :
    p ^ 2 ∣ C (m : ZMod 7) * (1 - X ^ 2) + C (2 * n : ZMod 7) * X := by
  have hpf : p ^ 3 ∣ fH (ZMod 7) m n := hp.trans hμ
  have hd : p ^ 2 ∣ derivative (fH (ZMod 7) m n) := by
    have := pow_sub_one_dvd_derivative_of_pow_dvd hpf
    simpa using this
  have hp2 : p ^ 2 ∣ fH (ZMod 7) m n := (pow_dvd_pow p (by norm_num : 2 ≤ 3)).trans hpf
  have hid := deriv_identity (R := ZMod 7) m n hm hn
  have h1 : p ^ 2 ∣ (1 - X) ^ n * (C (m : ZMod 7) * (1 - X ^ 2) + C (2 * n : ZMod 7) * X) := by
    have e : (1 - X) ^ n * (C (m : ZMod 7) * (1 - X ^ 2) + C (2 * n : ZMod 7) * X) =
        X * (1 - X ^ 2) * derivative (fH (ZMod 7) m n) -
          (C (m : ZMod 7) * (1 - X ^ 2) + C (n : ZMod 7) * X * (1 - X)) * fH (ZMod 7) m n := by
      rw [hid]
      ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hp2 _)
  have hcp : IsCoprime (p ^ 2) ((1 - X) ^ n) :=
    coprime_one_sub_X hcop ((pow_dvd_pow p (by norm_num : 2 ≤ 3)).trans hp) n
  exact hcp.dvd_of_dvd_mul_left h1

end FamilyH

end NahmDR
