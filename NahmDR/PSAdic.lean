import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Power series over a complete local ring are complete for their maximal ideal

For a local ring `R` that is complete for its maximal ideal `𝔪`, the power series ring `R⟦X⟧` is
local, and it is complete for its maximal ideal `M = 𝔪 + (X)`. The proof describes the powers of
`M` by the coefficients:

  `f ∈ M ^ n ↔ ∀ k < n, coeff k f ∈ 𝔪 ^ (n - k)`    (`pow_le_S`, `S_le_pow`).

So Weierstrass preparation (`PowerSeries.exists_isWeierstrassFactorization`) applies to power
series over `ℤ_[7]⟦X⟧`, that is, to power series in two variables over `ℤ_[7]`.
-/

open PowerSeries IsLocalRing

namespace NahmDR.PSAdic

variable {R : Type*} [CommRing R] [IsLocalRing R]

theorem mem_maximalIdeal_iff {f : R⟦X⟧} :
    f ∈ maximalIdeal R⟦X⟧ ↔ constantCoeff f ∈ maximalIdeal R := by
  rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    isUnit_iff_constantCoeff]

theorem X_mem_maximalIdeal : (X : R⟦X⟧) ∈ maximalIdeal R⟦X⟧ := by
  rw [mem_maximalIdeal_iff, constantCoeff_X]
  exact Ideal.zero_mem _

theorem C_mem_pow {c : R} {j : ℕ} (hc : c ∈ maximalIdeal R ^ j) :
    (C c : R⟦X⟧) ∈ maximalIdeal R⟦X⟧ ^ j := by
  have h1 : Ideal.map (C (R := R)) (maximalIdeal R) ≤ maximalIdeal R⟦X⟧ := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, mem_maximalIdeal_iff, constantCoeff_C]
    exact hx
  have h2 : (C c : R⟦X⟧) ∈ Ideal.map (C (R := R)) (maximalIdeal R ^ j) :=
    Ideal.mem_map_of_mem _ hc
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h1 j h2

/-- The series whose `k`-th coefficient lies in `𝔪 ^ (n - k)` for `k < n`. -/
def S (n : ℕ) : Ideal R⟦X⟧ where
  carrier := {f | ∀ k < n, coeff k f ∈ maximalIdeal R ^ (n - k)}
  add_mem' {f g} hf hg k hk := by
    rw [map_add]
    exact Ideal.add_mem _ (hf k hk) (hg k hk)
  zero_mem' k hk := by
    rw [map_zero]
    exact Ideal.zero_mem _
  smul_mem' c {f} hf k hk := by
    rw [smul_eq_mul, coeff_mul]
    refine Ideal.sum_mem _ fun p hp => ?_
    have hpk : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    exact Ideal.mul_mem_left _ _
      (Ideal.pow_le_pow_right (show n - k ≤ n - p.2 by omega) (hf p.2 (by omega)))

theorem mem_S {f : R⟦X⟧} {n : ℕ} :
    f ∈ S n ↔ ∀ k < n, coeff k f ∈ maximalIdeal R ^ (n - k) := Iff.rfl

/-- The powers of the maximal ideal are contained in `S`. -/
theorem pow_le_S : ∀ n : ℕ, maximalIdeal R⟦X⟧ ^ n ≤ S n
  | 0 => fun f _ => mem_S.mpr fun k hk => absurd hk (Nat.not_lt_zero k)
  | n + 1 => by
    rw [pow_succ]
    refine Ideal.mul_le.mpr fun f hf g hg => mem_S.mpr fun k hk => ?_
    have hf' := mem_S.mp (pow_le_S n hf)
    have hg0 : constantCoeff g ∈ maximalIdeal R := mem_maximalIdeal_iff.mp hg
    rw [coeff_mul]
    refine Ideal.sum_mem _ fun p hp => ?_
    have hpk : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    rcases Nat.eq_zero_or_pos p.2 with h2 | h2
    · -- the coefficient of `g` is its constant coefficient, in `𝔪`
      have e : coeff p.2 g = constantCoeff g := by
        rw [h2, coeff_zero_eq_constantCoeff_apply]
      rw [e]
      rcases Nat.lt_or_ge p.1 n with hlt | hge
      · have hm := Ideal.mul_mem_mul (hf' p.1 hlt) hg0
        rw [← pow_succ] at hm
        exact Ideal.pow_le_pow_right (show n + 1 - k ≤ n - p.1 + 1 by omega) hm
      · have e1 : n + 1 - k = 1 := by omega
        rw [e1, pow_one]
        exact Ideal.mul_mem_left _ _ hg0
    · exact Ideal.mul_mem_right _ _
        (Ideal.pow_le_pow_right (show n + 1 - k ≤ n - p.1 by omega) (hf' p.1 (by omega)))

/-- `S` is contained in the powers of the maximal ideal. -/
theorem S_le_pow : ∀ n : ℕ, S (R := R) n ≤ maximalIdeal R⟦X⟧ ^ n
  | 0 => by
    rw [pow_zero, Ideal.one_eq_top]
    exact le_top
  | n + 1 => by
    intro f hf
    have hf' := mem_S.mp hf
    have hg : (mk fun p => coeff (p + 1) f) ∈ S (R := R) n := by
      refine mem_S.mpr fun k hk => ?_
      rw [coeff_mk]
      have h := hf' (k + 1) (by omega)
      have e : n + 1 - (k + 1) = n - k := by omega
      rwa [e] at h
    have h0 : constantCoeff f ∈ maximalIdeal R ^ (n + 1) := by
      have h := hf' 0 (by omega)
      rwa [Nat.sub_zero, coeff_zero_eq_constantCoeff_apply] at h
    rw [eq_X_mul_shift_add_const f]
    refine Ideal.add_mem _ ?_ (C_mem_pow h0)
    rw [pow_succ']
    exact Ideal.mul_mem_mul X_mem_maximalIdeal (S_le_pow n hg)

theorem mem_pow_iff {f : R⟦X⟧} {n : ℕ} :
    f ∈ maximalIdeal R⟦X⟧ ^ n ↔ ∀ k < n, coeff k f ∈ maximalIdeal R ^ (n - k) :=
  ⟨fun h => mem_S.mp (pow_le_S n h), fun h => S_le_pow n (mem_S.mpr h)⟩

theorem smodEq_iff {A : Type*} [CommRing A] {I : Ideal A} {n : ℕ} {x y : A} :
    x ≡ y [SMOD (I ^ n • ⊤ : Submodule A A)] ↔ x - y ∈ I ^ n := by
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]

/-- **`R⟦X⟧` is complete for its maximal ideal.** -/
instance isAdicComplete [IsAdicComplete (maximalIdeal R) R] :
    IsAdicComplete (maximalIdeal R⟦X⟧) R⟦X⟧ where
  haus' := by
    intro x hx
    ext k
    rw [map_zero]
    refine IsHausdorff.haus' (I := maximalIdeal R) (coeff k x) fun j => ?_
    refine smodEq_iff.mpr ?_
    rw [sub_zero]
    rcases Nat.eq_zero_or_pos j with hj | hj
    · rw [hj, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    · have h := smodEq_iff.mp (hx (j + k))
      rw [sub_zero] at h
      have h2 := mem_pow_iff.mp h k (by omega)
      rwa [show j + k - k = j by omega] at h2
  prec' := by
    intro f hf
    have hc : ∀ k, ∃ L : R, ∀ j, coeff k (f (j + k)) ≡ L
        [SMOD (maximalIdeal R ^ j • ⊤ : Submodule R R)] := by
      intro k
      refine IsPrecomplete.prec' (I := maximalIdeal R) (fun j => coeff k (f (j + k))) ?_
      intro m n hmn
      have h := smodEq_iff.mp (hf (m := m + k) (n := n + k) (by omega))
      refine smodEq_iff.mpr ?_
      show coeff k (f (m + k)) - coeff k (f (n + k)) ∈ maximalIdeal R ^ m
      rw [← map_sub]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · rw [hm, pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
      · have h2 := mem_pow_iff.mp h k (by omega)
        rwa [show m + k - k = m by omega] at h2
    choose L hL using hc
    refine ⟨mk L, fun n => smodEq_iff.mpr (mem_pow_iff.mpr fun k hk => ?_)⟩
    have h := smodEq_iff.mp (hL k (n - k))
    rw [show n - k + k = n by omega] at h
    rw [map_sub, coeff_mk]
    exact h

/-- In particular, power series in two variables over `ℤ_[7]`. -/
example [Fact (Nat.Prime 7)] : IsAdicComplete (maximalIdeal ℤ_[7]⟦X⟧) ℤ_[7]⟦X⟧ :=
  inferInstance

end NahmDR.PSAdic
