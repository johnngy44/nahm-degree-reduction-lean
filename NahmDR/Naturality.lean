import NahmDR.Transport

/-!
# Naturality of the coefficients, and the twist `z ↦ κ z`

Two pieces of machinery for the transport under the reflection `J` (Section 19.1).

* **Naturality.** Every step in the definition of `λ_j` commutes with a homomorphism of fields
  `φ : F →+* K`, so `φ (λ_j(a, …, Y)) = λ_j(φ a, …, φ Y)` (`map_lam`). This lets an identity be
  proved in a larger field (one containing `√-1`) and read off in `ℝ`; it also transfers values
  computed over `ℚ` to `ℝ`.
* **The twist.** `twist κ` substitutes `z_i ↦ κ z_i`. A Gaussian moment of total degree `i + k`
  scales by `κ^(i+k)` when the covariance is scaled by `κ²` (`moment_scale`), hence
  `wick s (twist κ p) = wick (κ² s) p` (`wick_twist`). With `κ² = -1` this turns the covariance
  `-H⁻¹` of the reflected datum back into `H⁻¹`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NahmDR

variable {F K : Type*} [Field F] [CharZero F] [Field K] [CharZero K]

/-! ## Naturality -/

theorem map_evalP (φ : F →+* K) (k : ℕ) (u : F) : φ (evalP k u) = evalP k (φ u) := by
  unfold evalP
  rw [Polynomial.hom_eval₂, RingHom.ext_int (φ.comp (Int.castRingHom F)) (Int.castRingHom K)]

theorem map_U (φ : F →+* K) (B C X Y : F) (n : ℕ) :
    MvPolynomial.map φ (U B C X Y n) = U (φ B) (φ C) (φ X) (φ Y) n := by
  have hc : ∀ j : ℕ, φ ((bernoulli j : F) * (-1 : F) ^ (n + 2 - 2 * j) /
      ((Nat.factorial j : F) * (Nat.factorial (n + 2 - 2 * j) : F))) =
      (bernoulli j : K) * (-1 : K) ^ (n + 2 - 2 * j) /
        ((Nat.factorial j : K) * (Nat.factorial (n + 2 - 2 * j) : K)) := fun j => by
    simp only [map_div₀, map_mul, map_ratCast, map_pow, map_neg, map_one, map_natCast]
  unfold U
  split_ifs
  · simp only [map_sub, map_neg, map_sum, map_mul, map_add, map_pow, MvPolynomial.map_C,
      MvPolynomial.map_X, hc, map_evalP]
  · simp only [map_sub, map_neg, map_sum, map_mul, map_add, map_pow, MvPolynomial.map_C,
      MvPolynomial.map_X, hc, map_evalP, map_zero]

theorem map_expSeq (φ : F →+* K) (f : ℕ → MvPolynomial (Fin 2) F) (n : ℕ) :
    MvPolynomial.map φ (expSeq f n) = expSeq (fun k => MvPolynomial.map φ (f k)) n := by
  simp only [expSeq, map_sum, map_mul, MvPolynomial.map_C, map_inv₀, map_natCast, cpow_map]

theorem map_moment (φ : F →+* K) (s11 s12 s22 : F) (i k : ℕ) :
    φ (moment s11 s12 s22 i k) = moment (φ s11) (φ s12) (φ s22) i k := by
  unfold moment
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · simp only [map_mul, map_div₀, map_pow, map_natCast, map_ofNat]
  · exact map_zero φ

theorem map_wick (φ : F →+* K) (s11 s12 s22 : F) (p : MvPolynomial (Fin 2) F) :
    φ (wick s11 s12 s22 p) = wick (φ s11) (φ s12) (φ s22) (MvPolynomial.map φ p) := by
  refine MvPolynomial.induction_on' p ?_ ?_
  · intro u c
    rw [MvPolynomial.map_monomial, wick_monomial, wick_monomial, map_mul, map_moment]
  · intro p q hp hq
    simp only [wick_add, map_add, hp, hq]

theorem map_Tcoeff (φ : F →+* K) (a b d B C X Y : F) (j : ℕ) :
    φ (Tcoeff a b d B C X Y j) = Tcoeff (φ a) (φ b) (φ d) (φ B) (φ C) (φ X) (φ Y) j := by
  have hf : (fun k => MvPolynomial.map φ
        (if k = 0 then (0 : MvPolynomial (Fin 2) F) else U B C X Y k)) =
      fun k => if k = 0 then (0 : MvPolynomial (Fin 2) K) else U (φ B) (φ C) (φ X) (φ Y) k := by
    funext k
    by_cases hk : k = 0
    · rw [if_pos hk, if_pos hk, map_zero]
    · rw [if_neg hk, if_neg hk, map_U]
  simp only [Tcoeff]
  rw [map_wick, map_expSeq, hf]
  simp [hessDet, map_div₀]

theorem map_logSeq (φ : F →+* K) (u : ℕ → F) (n : ℕ) :
    φ (logSeq u n) = logSeq (fun k => φ (u k)) n := by
  unfold logSeq
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · simp
  · simp [map_div₀, map_natCast, cpow_map]

/-- **Naturality.** The coefficients commute with homomorphisms of fields. -/
theorem map_lam (φ : F →+* K) (a b d B C X Y : F) (j : ℕ) :
    φ (lam a b d B C X Y j) = lam (φ a) (φ b) (φ d) (φ B) (φ C) (φ X) (φ Y) j := by
  have h : (fun k => φ (if k = 0 then (0 : F) else Tcoeff a b d B C X Y k)) =
      fun k => if k = 0 then (0 : K) else Tcoeff (φ a) (φ b) (φ d) (φ B) (φ C) (φ X) (φ Y) k := by
    funext k
    by_cases hk : k = 0
    · rw [if_pos hk, if_pos hk, map_zero]
    · rw [if_neg hk, if_neg hk, map_Tcoeff]
  unfold lam
  rw [map_logSeq, h]

/-! ## The twist `z ↦ κ z` -/

/-- The substitution `z_i ↦ κ z_i`. -/
def twist (κ : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval fun i => MvPolynomial.C κ * MvPolynomial.X i

theorem twist_C (κ c : K) : twist κ (MvPolynomial.C c) = MvPolynomial.C c :=
  (twist κ).commutes c

theorem twist_X (κ : K) (i : Fin 2) :
    twist κ (MvPolynomial.X i) = MvPolynomial.C κ * MvPolynomial.X i := by
  simp [twist]

/-- Scaling the covariance by `κ²` scales a moment of total degree `i + k` by `κ^(i+k)`. -/
theorem moment_scale (κ s11 s12 s22 : K) (i k : ℕ) :
    moment (κ ^ 2 * s11) (κ ^ 2 * s12) (κ ^ 2 * s22) i k = κ ^ (i + k) * moment s11 s12 s22 i k := by
  unfold moment
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ min i k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  split_ifs with h
  · have he : i + k = 2 * ((i - m) / 2) + 2 * ((k - m) / 2) + 2 * m := by omega
    rw [he]
    ring
  · simp

theorem wick_twist (κ s11 s12 s22 : K) (p : MvPolynomial (Fin 2) K) :
    wick s11 s12 s22 (twist κ p) = wick (κ ^ 2 * s11) (κ ^ 2 * s12) (κ ^ 2 * s22) p := by
  refine MvPolynomial.induction_on' p ?_ ?_
  · intro u c
    have hu : MvPolynomial.monomial u c =
        MvPolynomial.C c * (MvPolynomial.X 0 ^ u 0 * MvPolynomial.X 1 ^ u 1) := by
      rw [MvPolynomial.monomial_eq,
        Finsupp.prod_fintype u (fun n e => (MvPolynomial.X n : MvPolynomial (Fin 2) K) ^ e)
          (fun i => pow_zero _), Fin.prod_univ_two]
    have ht : twist κ (MvPolynomial.monomial u c) =
        MvPolynomial.C (c * κ ^ (u 0 + u 1)) * (MvPolynomial.X 0 ^ u 0 * MvPolynomial.X 1 ^ u 1) := by
      rw [hu]
      simp only [map_mul, map_pow, twist_C, twist_X, pow_add]
      ring
    rw [ht, wick_C_mul, wick_X_pow_mul_X_pow, wick_monomial, moment_scale]
    ring
  · intro p q hp hq
    simp only [map_add, wick_add, hp, hq]

end NahmDR
