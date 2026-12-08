import NahmDR.LamOne

/-!
# Transport of the coefficients under the legal moves (Proposition 19.1)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, version of
8 November 2026), Section 19.1. The paper proves the transport identities for `j ≤ 5` by expanding
`Ψ_j` (up to about 1.1 million terms) and substituting. Here they are proved structurally, for all
orders at once, where a structural reason exists:

* `S` (exchange of the coordinates): `lam_swap`, below.
* `J` (the reflection `q ↦ q⁻¹`): to follow; it rests on `P_n(-1-u) = (-1)^{n+1} P_n(u)`.
* `I = J ∘ T₂ ∘ T₁` on the data, so only `T₁` remains; it is a genuine duality.

This file: general facts about `wick` (its value on monomials, its behaviour under exchanging the
variables), the compatibility of `cpow` and `expSeq` with ring and algebra maps, and the
transport under `S`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NahmDR

variable {F : Type*} [Field F] [CharZero F]

/-! ## `wick` on monomials and under exchange of the variables -/

section Wick

variable (s11 s12 s22 : F)

theorem wick_zero : wick s11 s12 s22 0 = 0 := by simp [wick]

theorem wick_monomial (u : Fin 2 →₀ ℕ) (c : F) :
    wick s11 s12 s22 (MvPolynomial.monomial u c) = c * moment s11 s12 s22 (u 0) (u 1) := by
  rw [wick_eq_sum_of_subset s11 s12 s22 MvPolynomial.support_monomial_subset,
    Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

end Wick

/-- The Gaussian moments are symmetric under exchanging the two coordinates. -/
theorem moment_swap (s11 s12 s22 : F) (i k : ℕ) :
    moment s22 s12 s11 k i = moment s11 s12 s22 i k := by
  unfold moment
  rw [min_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : (i - m) % 2 = 0 ∧ (k - m) % 2 = 0
  · rw [if_pos ⟨h.2, h.1⟩, if_pos h]
    ring
  · rw [if_neg (fun h' => h ⟨h'.2, h'.1⟩), if_neg h]

theorem wick_rename_swap (s11 s12 s22 : F) (p : MvPolynomial (Fin 2) F) :
    wick s11 s12 s22 (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p) = wick s22 s12 s11 p := by
  refine MvPolynomial.induction_on' p ?_ ?_
  · intro u c
    have h0 : (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) u) 0 = u 1 := by
      have := Finsupp.mapDomain_apply (Equiv.swap (0 : Fin 2) 1).injective u 1
      simpa using this
    have h1 : (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) u) 1 = u 0 := by
      have := Finsupp.mapDomain_apply (Equiv.swap (0 : Fin 2) 1).injective u 0
      simpa using this
    rw [MvPolynomial.rename_monomial, wick_monomial, wick_monomial, h0, h1,
      moment_swap s22 s12 s11 (u 0) (u 1)]
  · intro p q hp hq
    rw [map_add, wick_add, wick_add, hp, hq]

/-! ## `cpow` and `expSeq` commute with ring and algebra maps -/

section Maps

variable {R S G : Type*} [CommSemiring R] [CommSemiring S] [FunLike G R S] [RingHomClass G R S]

theorem cauchy_map (φ : G) (f g : ℕ → R) (n : ℕ) :
    φ (cauchy f g n) = cauchy (fun k => φ (f k)) (fun k => φ (g k)) n := by
  simp only [cauchy, map_sum, map_mul]

theorem unitSeq_map (φ : G) (n : ℕ) : φ (unitSeq n : R) = (unitSeq n : S) := by
  simp only [unitSeq]
  split_ifs <;> simp

theorem cpow_map (φ : G) (f : ℕ → R) (k n : ℕ) :
    φ (cpow f k n) = cpow (fun i => φ (f i)) k n := by
  induction k generalizing n with
  | zero => exact unitSeq_map φ n
  | succ k ih =>
    simp only [cpow]
    rw [cauchy_map]
    congr 1
    funext i
    exact ih i

end Maps

theorem expSeq_algHom (ψ : MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 2) F)
    (f : ℕ → MvPolynomial (Fin 2) F) (n : ℕ) :
    ψ (expSeq f n) = expSeq (fun k => ψ (f k)) n := by
  have hC : ∀ c : F, ψ (MvPolynomial.C c) = MvPolynomial.C c := fun c => ψ.commutes c
  simp only [expSeq, map_sum, map_mul, cpow_map, hC]

/-! ## Transport under `S` -/

theorem U_swap (B C X Y : F) (n : ℕ) :
    U C B Y X n = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (U B C X Y n) := by
  unfold U
  rw [map_sub, map_neg, map_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, map_add, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  · split_ifs
    · simp only [map_add, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    · simp

theorem Tcoeff_swap (a b d B C X Y : F) (j : ℕ) :
    Tcoeff d b a C B Y X j = Tcoeff a b d B C X Y j := by
  have hD : hessDet d b a Y X = hessDet a b d X Y := by unfold hessDet; ring
  have hf : (fun n => if n = 0 then (0 : MvPolynomial (Fin 2) F) else U C B Y X n) =
      fun n => MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
        (if n = 0 then (0 : MvPolynomial (Fin 2) F) else U B C X Y n) := by
    funext n
    split_ifs
    · simp
    · exact U_swap B C X Y n
  simp only [Tcoeff]
  rw [hD, hf, ← expSeq_algHom (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)), wick_rename_swap]

/-- **Transport under `S`.** Exchanging the two coordinates (`a ↔ d`, `B ↔ C`, `X ↔ Y`) leaves
every `λ_j` unchanged. -/
theorem lam_swap (a b d B C X Y : F) (j : ℕ) : lam d b a C B Y X j = lam a b d B C X Y j := by
  have h : (fun k => if k = 0 then (0 : F) else Tcoeff d b a C B Y X k) =
      fun k => if k = 0 then (0 : F) else Tcoeff a b d B C X Y k := by
    funext k
    by_cases hk : k = 0
    · rw [if_pos hk, if_pos hk]
    · rw [if_neg hk, if_neg hk]
      exact Tcoeff_swap a b d B C X Y k
  unfold lam
  rw [h]

theorem Psi_swap (a b d B C X Y : F) (j : ℕ) : Psi d b a C B Y X j = Psi a b d B C X Y j := by
  have hD : hessDet d b a Y X = hessDet a b d X Y := by unfold hessDet; ring
  unfold Psi
  rw [hD, lam_swap]

end NahmDR
