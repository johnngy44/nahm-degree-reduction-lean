import NahmDR.QuintT

/-!
# Family H: a pole of the matrix parameter

Row E1a.H of Table 6 (Section 7 of "A complete classification of modular Nahm sums of rank two",
arXiv:2611.12868): the charts with `v₇(τ) < 0`. In the paper these are cells of the normal fan
(Proposition 7.4), including the ray `(k, 0, k)` that needs a refinement to depth two. Here one
algebraic argument covers all of them.

Put `u = τ - 1`, `ε = 2/u` and `D̃ = X² - εX - 1`, so that `D_N = -u D̃`. When `τ` has a pole,
`‖ε‖ < 1`: `D̃` is monic with `7`-integral coefficients and `D̃ ≡ X² - 1 (mod 7)`.

* **Division by `D̃`** (`div_id`): `F_H = D̃ q + (r₁ X + r₀)`, where the quotient and the
  remainder are `ℤ[ε]`-combinations of the coefficients `c₀, …, c₆` of `F_H`, and
  `r₀ = -10 (u² + 1)/(3u²)`, `r₁ = -5 (u² + 1)(u² + 4)/(3u³)` depend on `τ` only (`r0_eq`,
  `r1_eq`): all the shift and `λ₁` dependence of `F_H` is divisible by `D_N`.
* **Content** (`content_contra`): if some coefficient has norm `> ‖u‖`, divide `F_H` by the
  coefficient `κ` of largest norm. The reduction is `(X² - 1) q̄` with `q̄ ≠ 0` of degree `≤ 4`;
  the reduction `μ̄` of the minimal polynomial of `X` divides it and is coprime to `X ± 1`, so
  `deg μ̄ ≤ 4`.
* **Digits** (`digits_contra`): otherwise every coefficient has norm `≤ ‖u‖`, hence so do the
  first digit `s₁ + s₂ X` of `q` and the coefficient `d₂₁` of the second digit. These are explicit
  in `τ, B, C` (`s1_eq`, `s2_eq`, `d21_eq`), and an exact identity (`key_identity`) gives
  `11 = λ Π(λ, σ₁, σ₂, δ)` with `λ = 1/u`, `σᵢ = sᵢ/u`, `δ = d₂₁/u` and `Π` with integer
  coefficients. All of these are `7`-integral and `λ ≡ 0`, so `11 ≡ 0 (mod 7)`.

Hence `[K : ℚ] ≤ 4` whenever `7 ∣ den τ` (`famH_tpole`).
-/

set_option linter.unusedSectionVars false

namespace NahmDR

namespace FamilyHPole

open Polynomial FPoly Residue7 QuintT

/-! ## Division by `X² - εX - 1` -/

section Division

variable {R : Type*} [CommRing R]

/-- The quotient of `∑_{i ≤ 6} cᵢ Xⁱ` by `X² - εX - 1` (coefficient of `X⁴`). -/
def q4 (c : ℕ → R) : R := c 6
def q3 (c : ℕ → R) (ε : R) : R := c 5 + ε * q4 c
def q2 (c : ℕ → R) (ε : R) : R := c 4 + ε * q3 c ε + q4 c
def q1 (c : ℕ → R) (ε : R) : R := c 3 + ε * q2 c ε + q3 c ε
def q0 (c : ℕ → R) (ε : R) : R := c 2 + ε * q1 c ε + q2 c ε
/-- The remainder `r₁ X + r₀`. -/
def r1 (c : ℕ → R) (ε : R) : R := c 1 + ε * q0 c ε + q1 c ε
def r0 (c : ℕ → R) (ε : R) : R := c 0 + q0 c ε
/-- The quotient of the quotient (coefficients `p₀, p₁, p₂`). -/
def p2 (c : ℕ → R) : R := q4 c
def p1 (c : ℕ → R) (ε : R) : R := q3 c ε + ε * p2 c
def p0 (c : ℕ → R) (ε : R) : R := q2 c ε + ε * p1 c ε + p2 c
/-- The first digit `s₁ + s₂ X` of `F_H` and the coefficient of `X` of the second digit. -/
def s1 (c : ℕ → R) (ε : R) : R := q0 c ε + p0 c ε
def s2 (c : ℕ → R) (ε : R) : R := q1 c ε + ε * p0 c ε + p1 c ε
def d21 (c : ℕ → R) (ε : R) : R := q3 c ε + 2 * ε * q4 c

theorem div_id (c : ℕ → R) (ε x : R) :
    c 0 + c 1 * x + c 2 * x ^ 2 + c 3 * x ^ 3 + c 4 * x ^ 4 + c 5 * x ^ 5 + c 6 * x ^ 6 =
      (x ^ 2 - ε * x - 1) *
          (q0 c ε + q1 c ε * x + q2 c ε * x ^ 2 + q3 c ε * x ^ 3 + q4 c * x ^ 4) +
        (r1 c ε * x + r0 c ε) := by
  simp only [q0, q1, q2, q3, q4, r0, r1]
  ring

/-- The division, coefficient by coefficient. -/
theorem div_coeffs (c : ℕ → R) (ε : R) :
    c 6 = q4 c ∧ c 5 = q3 c ε - ε * q4 c ∧ c 4 = q2 c ε - ε * q3 c ε - q4 c ∧
      c 3 = q1 c ε - ε * q2 c ε - q3 c ε ∧ c 2 = q0 c ε - ε * q1 c ε - q2 c ε ∧
      c 1 = r1 c ε - ε * q0 c ε - q1 c ε ∧ c 0 = r0 c ε - q0 c ε := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [q0, q1, q2, q3, q4, r0, r1] <;> ring

end Division

/-! ## Norm bounds -/

section Norms

theorem norm_two_le : ‖(2 : ℚ_[7])‖ ≤ 1 := by
  have := Padic.norm_int_le_one (p := 7) 2
  simpa using this

theorem nmul_le {ε y : ℚ_[7]} {M : ℝ} (hε : ‖ε‖ ≤ 1) (hy : ‖y‖ ≤ M) : ‖ε * y‖ ≤ M := by
  rw [norm_mul]
  calc ‖ε‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hε (norm_nonneg _)
    _ = ‖y‖ := one_mul _
    _ ≤ M := hy

/-- All the division data are bounded by the largest coefficient. -/
theorem norm_div_le {c : ℕ → ℚ_[7]} {ε : ℚ_[7]} {M : ℝ} (hc : ∀ i ≤ 6, ‖c i‖ ≤ M)
    (hε : ‖ε‖ ≤ 1) :
    ‖q4 c‖ ≤ M ∧ ‖q3 c ε‖ ≤ M ∧ ‖q2 c ε‖ ≤ M ∧ ‖q1 c ε‖ ≤ M ∧ ‖q0 c ε‖ ≤ M ∧
      ‖r1 c ε‖ ≤ M ∧ ‖r0 c ε‖ ≤ M ∧ ‖s1 c ε‖ ≤ M ∧ ‖s2 c ε‖ ≤ M ∧ ‖d21 c ε‖ ≤ M := by
  have h4 : ‖q4 c‖ ≤ M := hc 6 (by norm_num)
  have h3 : ‖q3 c ε‖ ≤ M := nadd_le (hc 5 (by norm_num)) (nmul_le hε h4)
  have h2 : ‖q2 c ε‖ ≤ M := nadd_le (nadd_le (hc 4 (by norm_num)) (nmul_le hε h3)) h4
  have h1 : ‖q1 c ε‖ ≤ M := nadd_le (nadd_le (hc 3 (by norm_num)) (nmul_le hε h2)) h3
  have h0 : ‖q0 c ε‖ ≤ M := nadd_le (nadd_le (hc 2 (by norm_num)) (nmul_le hε h1)) h2
  have hr1 : ‖r1 c ε‖ ≤ M := nadd_le (nadd_le (hc 1 (by norm_num)) (nmul_le hε h0)) h1
  have hr0 : ‖r0 c ε‖ ≤ M := nadd_le (hc 0 (by norm_num)) h0
  have hp2 : ‖p2 c‖ ≤ M := h4
  have hp1 : ‖p1 c ε‖ ≤ M := nadd_le h3 (nmul_le hε hp2)
  have hp0 : ‖p0 c ε‖ ≤ M := nadd_le (nadd_le h2 (nmul_le hε hp1)) hp2
  have hs1 : ‖s1 c ε‖ ≤ M := nadd_le h0 hp0
  have hs2 : ‖s2 c ε‖ ≤ M := nadd_le (nadd_le h1 (nmul_le hε hp0)) hp1
  have h2ε : ‖2 * ε‖ ≤ 1 := by
    rw [norm_mul]
    calc ‖(2 : ℚ_[7])‖ * ‖ε‖ ≤ 1 * 1 :=
          mul_le_mul norm_two_le hε (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _
  have hd : ‖d21 c ε‖ ≤ M := nadd_le h3 (nmul_le h2ε h4)
  exact ⟨h4, h3, h2, h1, h0, hr1, hr0, hs1, hs2, hd⟩

/-- The division data commute with ring homomorphisms. -/
theorem map_div {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : ℕ → R) (ε : R) :
    f (q4 c) = q4 (fun i => f (c i)) ∧ f (q3 c ε) = q3 (fun i => f (c i)) (f ε) ∧
      f (q2 c ε) = q2 (fun i => f (c i)) (f ε) ∧ f (q1 c ε) = q1 (fun i => f (c i)) (f ε) ∧
      f (q0 c ε) = q0 (fun i => f (c i)) (f ε) ∧ f (r1 c ε) = r1 (fun i => f (c i)) (f ε) ∧
      f (r0 c ε) = r0 (fun i => f (c i)) (f ε) ∧ f (s1 c ε) = s1 (fun i => f (c i)) (f ε) ∧
      f (s2 c ε) = s2 (fun i => f (c i)) (f ε) ∧ f (d21 c ε) = d21 (fun i => f (c i)) (f ε) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [q0, q1, q2, q3, q4, r0, r1, p0, p1, p2, s1, s2, d21, map_add, map_mul, map_ofNat]

end Norms

/-! ## The coefficients of `F_H` and the closed forms -/

/-- The coefficients of `F_H` by index. -/
noncomputable def cHf (τ B C r : ℚ) : ℕ → ℚ
  | 0 => FamilyOne.cH0 τ B C r
  | 1 => FamilyOne.cH1 τ B C r
  | 2 => FamilyOne.cH2 τ B C r
  | 3 => FamilyOne.cH3 τ B C r
  | 4 => FamilyOne.cH4 τ B C r
  | 5 => FamilyOne.cH5 τ B C r
  | 6 => FamilyOne.cH6 τ B C r
  | _ => 0

section Closed

variable (τ B C r : ℚ) (hu : τ - 1 ≠ 0)
include hu

theorem r0_eq : r0 (cHf τ B C r) (2 / (τ - 1)) =
    -10 * ((τ - 1) ^ 2 + 1) / (3 * (τ - 1) ^ 2) := by
  simp only [r0, q0, q1, q2, q3, q4, cHf, FamilyOne.cH0, FamilyOne.cH1, FamilyOne.cH2,
    FamilyOne.cH3, FamilyOne.cH4, FamilyOne.cH5, FamilyOne.cH6]
  field_simp
  ring

theorem r1_eq : r1 (cHf τ B C r) (2 / (τ - 1)) =
    -5 * ((τ - 1) ^ 2 + 1) * ((τ - 1) ^ 2 + 4) / (3 * (τ - 1) ^ 3) := by
  simp only [r1, q0, q1, q2, q3, q4, cHf, FamilyOne.cH0, FamilyOne.cH1, FamilyOne.cH2,
    FamilyOne.cH3, FamilyOne.cH4, FamilyOne.cH5, FamilyOne.cH6]
  field_simp
  ring

theorem s1_eq : s1 (cHf τ B C r) (2 / (τ - 1)) =
    -(6 * B * (τ - 1) ^ 4 - 6 * B * (τ - 1) ^ 3 - 12 * C * (τ - 1) ^ 2 + 4 * (τ - 1) ^ 4
      + 3 * (τ - 1) ^ 3 + 34 * (τ - 1) ^ 2 + 20) / (6 * (τ - 1) ^ 2) := by
  simp only [s1, p0, p1, p2, q0, q1, q2, q3, q4, cHf, FamilyOne.cH0, FamilyOne.cH1,
    FamilyOne.cH2, FamilyOne.cH3, FamilyOne.cH4, FamilyOne.cH5, FamilyOne.cH6]
  field_simp
  ring

theorem s2_eq : s2 (cHf τ B C r) (2 / (τ - 1)) =
    (6 * B * (τ - 1) ^ 3 - 6 * B * (τ - 1) ^ 2 + 12 * B * (τ - 1) + 12 * C * (τ - 1) ^ 2
      + 24 * C - 3 * (τ - 1) ^ 3 - 21 * (τ - 1) ^ 2 - 6 * (τ - 1) - 38) / (6 * (τ - 1)) := by
  simp only [s2, p0, p1, p2, q0, q1, q2, q3, q4, cHf, FamilyOne.cH0, FamilyOne.cH1,
    FamilyOne.cH2, FamilyOne.cH3, FamilyOne.cH4, FamilyOne.cH5, FamilyOne.cH6]
  field_simp
  ring

theorem d21_eq : d21 (cHf τ B C r) (2 / (τ - 1)) =
    -(τ - 1) * (12 * B ^ 2 * (τ - 1) ^ 2 + 24 * B * C * (τ - 1) - 24 * B * (τ - 1)
      + 24 * C ^ 2 - 12 * C * (τ - 1) - 48 * C + (τ - 1) ^ 2 + 12 * (τ - 1) + 24) / 24 := by
  simp only [d21, q3, q4, cHf, FamilyOne.cH5, FamilyOne.cH6]
  field_simp
  ring

end Closed

/-- The polynomial `Π` of the key identity. -/
def PiK {R : Type*} [CommRing R] (l a b d : R) : R :=
  144 * (1 + l ^ 2) * l * d + 36 * (1 + 4 * l ^ 2) * l * a ^ 2 - 144 * l ^ 2 * a * b
    + 12 * (1 + 14 * l ^ 2 + 80 * l ^ 4 + 80 * l ^ 6) * a + 36 * l * b ^ 2
    + 24 * l * (2 - 15 * l ^ 2 - 20 * l ^ 4) * b + 48 * l + 284 * l ^ 3 + 1460 * l ^ 5
    + 2800 * l ^ 7 + 1600 * l ^ 9

theorem map_PiK {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (l a b d : R) :
    f (PiK l a b d) = PiK (f l) (f a) (f b) (f d) := by
  simp only [PiK, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]

/-- **The key identity**: `11 = λ Π(λ, s₁/u, s₂/u, d₂₁/u)`, `λ = 1/u`. -/
theorem key_identity (u B C : ℚ) (hu : u ≠ 0) :
    (11 : ℚ) = (1 / u) * PiK (1 / u)
      ((-(6 * B * u ^ 4 - 6 * B * u ^ 3 - 12 * C * u ^ 2 + 4 * u ^ 4 + 3 * u ^ 3 + 34 * u ^ 2
        + 20) / (6 * u ^ 2)) / u)
      (((6 * B * u ^ 3 - 6 * B * u ^ 2 + 12 * B * u + 12 * C * u ^ 2 + 24 * C - 3 * u ^ 3
        - 21 * u ^ 2 - 6 * u - 38) / (6 * u)) / u)
      ((-u * (12 * B ^ 2 * u ^ 2 + 24 * B * C * u - 24 * B * u + 24 * C ^ 2 - 12 * C * u
        - 48 * C + u ^ 2 + 12 * u + 24) / 24) / u) := by
  simp only [PiK]
  field_simp
  ring

/-! ## The minimal polynomial and `7`-integral polynomials -/

/-- The reduction of the minimal polynomial divides the reduction of every `7`-integral
polynomial vanishing at `X`. -/
theorem minpoly_dvd_red {Xv : ℝ} (hint : IsIntegral ℤ Xv) (P : S7[X])
    (hP : Polynomial.aeval Xv (P.map S7.subtype) = 0) :
    (minpoly ℤ Xv).map (Int.castRingHom (ZMod 7)) ∣ P.map res7 := by
  have hmon : (minpoly ℤ Xv).Monic := minpoly.monic hint
  have hmin : minpoly ℚ Xv = (minpoly ℤ Xv).map (Int.castRingHom ℚ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, algebraMap_int_eq]
  have hdvdS : (minpoly ℤ Xv).map (Int.castRingHom S7) ∣ P := by
    rw [← Polynomial.map_dvd_map S7.subtype (fun a b hab => Subtype.ext hab)
        (hmon.map (Int.castRingHom S7)), Polynomial.map_map,
      RingHom.ext_int (S7.subtype.comp (Int.castRingHom S7)) (Int.castRingHom ℚ), ← hmin]
    exact minpoly.dvd ℚ Xv hP
  have h7 := Polynomial.map_dvd res7 hdvdS
  rwa [Polynomial.map_map, RingHom.ext_int (res7.comp (Int.castRingHom S7))
    (Int.castRingHom (ZMod 7))] at h7

theorem res7_eq_zero_of_norm_lt {s : S7} (h : ‖((s : ℚ) : ℚ_[7])‖ < 1) : res7 s = 0 :=
  (res7_eq_zero_iff s).mpr h

/-- The remainder of `F_H` by `D̃` has norm at most `‖u‖`. -/
theorem norm_r_le (u : ℚ) (hu : 1 < ‖(u : ℚ_[7])‖) :
    ‖((-10 * (u ^ 2 + 1) / (3 * u ^ 2) : ℚ) : ℚ_[7])‖ ≤ ‖(u : ℚ_[7])‖ ∧
      ‖((-5 * (u ^ 2 + 1) * (u ^ 2 + 4) / (3 * u ^ 3) : ℚ) : ℚ_[7])‖ ≤ ‖(u : ℚ_[7])‖ := by
  have hU0 : (u : ℚ_[7]) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu
    linarith
  have hl : ‖(u : ℚ_[7])⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hu.le
  have hl2 : ‖(u : ℚ_[7])⁻¹ ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hl
  have h3lt : ¬ ‖((3 : ℕ) : ℚ_[7])‖ < 1 := fun h => by
    have := Padic.norm_natCast_lt_one_iff.mp h
    norm_num at this
  have h3 : 1 ≤ ‖(3 : ℚ_[7])‖ := by
    have := not_lt.mp h3lt
    simpa using this
  have n3 : ‖(3 : ℚ_[7])⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ h3
  have nint : ∀ n : ℤ, ‖(n : ℚ_[7])‖ ≤ 1 := fun n => Padic.norm_int_le_one n
  have n10 : ‖(-10 : ℚ_[7])‖ ≤ 1 := by simpa using nint (-10)
  have n5 : ‖(-5 : ℚ_[7])‖ ≤ 1 := by simpa using nint (-5)
  have n4 : ‖(4 : ℚ_[7])‖ ≤ 1 := by simpa using nint 4
  have hA : ‖(1 + (u : ℚ_[7])⁻¹ ^ 2 : ℚ_[7])‖ ≤ 1 := nadd_le (by rw [norm_one]) hl2
  have hB : ‖(1 + 4 * (u : ℚ_[7])⁻¹ ^ 2 : ℚ_[7])‖ ≤ 1 := by
    refine nadd_le (by rw [norm_one]) ?_
    rw [norm_mul]
    calc ‖(4 : ℚ_[7])‖ * ‖(u : ℚ_[7])⁻¹ ^ 2‖ ≤ 1 * 1 :=
          mul_le_mul n4 hl2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _
  constructor
  · have e : ((-10 * (u ^ 2 + 1) / (3 * u ^ 2) : ℚ) : ℚ_[7]) =
        -10 * (3 : ℚ_[7])⁻¹ * (1 + (u : ℚ_[7])⁻¹ ^ 2) := by
      push_cast
      field_simp
    rw [e, norm_mul, norm_mul]
    have h1 : ‖(-10 : ℚ_[7])‖ * ‖(3 : ℚ_[7])⁻¹‖ ≤ 1 * 1 :=
      mul_le_mul n10 n3 (norm_nonneg _) zero_le_one
    have h2 : ‖(-10 : ℚ_[7])‖ * ‖(3 : ℚ_[7])⁻¹‖ * ‖(1 + (u : ℚ_[7])⁻¹ ^ 2 : ℚ_[7])‖ ≤
        1 * 1 * 1 := mul_le_mul h1 hA (norm_nonneg _) (by norm_num)
    linarith
  · have e : ((-5 * (u ^ 2 + 1) * (u ^ 2 + 4) / (3 * u ^ 3) : ℚ) : ℚ_[7]) =
        -5 * (3 : ℚ_[7])⁻¹ * (u : ℚ_[7]) * (1 + (u : ℚ_[7])⁻¹ ^ 2) *
          (1 + 4 * (u : ℚ_[7])⁻¹ ^ 2) := by
      push_cast
      field_simp
    rw [e, norm_mul, norm_mul, norm_mul, norm_mul]
    have h1 : ‖(-5 : ℚ_[7])‖ * ‖(3 : ℚ_[7])⁻¹‖ ≤ 1 * 1 :=
      mul_le_mul n5 n3 (norm_nonneg _) zero_le_one
    have h2 : ‖(-5 : ℚ_[7])‖ * ‖(3 : ℚ_[7])⁻¹‖ * ‖(u : ℚ_[7])‖ ≤ 1 * 1 * ‖(u : ℚ_[7])‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h3' : ‖(-5 : ℚ_[7])‖ * ‖(3 : ℚ_[7])⁻¹‖ * ‖(u : ℚ_[7])‖ *
        ‖(1 + (u : ℚ_[7])⁻¹ ^ 2 : ℚ_[7])‖ ≤ 1 * 1 * ‖(u : ℚ_[7])‖ * 1 :=
      mul_le_mul h2 hA (norm_nonneg _) (by positivity)
    have h4 : ‖(-5 : ℚ_[7])‖ * ‖(3 : ℚ_[7])⁻¹‖ * ‖(u : ℚ_[7])‖ *
        ‖(1 + (u : ℚ_[7])⁻¹ ^ 2 : ℚ_[7])‖ * ‖(1 + 4 * (u : ℚ_[7])⁻¹ ^ 2 : ℚ_[7])‖ ≤
        1 * 1 * ‖(u : ℚ_[7])‖ * 1 * 1 :=
      mul_le_mul h3' hB (norm_nonneg _) (by positivity)
    linarith

/-! ## The two cases -/

section Cases

variable {τ B C r : ℚ} {Xv : ℝ}

/-- Every coefficient has norm `≤ ‖u‖`: impossible. -/
theorem digits_contra (hu : 1 < ‖((τ - 1 : ℚ) : ℚ_[7])‖)
    (hall : ∀ i ≤ 6, ‖((cHf τ B C r i : ℚ) : ℚ_[7])‖ ≤ ‖((τ - 1 : ℚ) : ℚ_[7])‖) : False := by
  set u : ℚ := τ - 1 with hu_def
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, norm_zero] at hu
    linarith
  have hupos : 0 < ‖(u : ℚ_[7])‖ := by linarith
  set ε : ℚ := 2 / u with hε_def
  have hε : ‖(ε : ℚ_[7])‖ ≤ 1 := by
    rw [hε_def, Rat.cast_div, norm_div, Rat.cast_ofNat, div_le_one hupos]
    exact norm_two_le.trans hu.le
  -- the bounds in `ℚ₇`
  have hb := norm_div_le (c := fun i => ((cHf τ B C r i : ℚ) : ℚ_[7])) (ε := (ε : ℚ_[7]))
    hall hε
  obtain ⟨-, -, -, -, -, -, -, hs1, hs2, hd⟩ := hb
  obtain ⟨-, -, -, -, -, -, -, ms1, ms2, md⟩ := map_div (Rat.castHom ℚ_[7]) (cHf τ B C r) ε
  have hs1' : ‖((s1 (cHf τ B C r) ε : ℚ) : ℚ_[7])‖ ≤ ‖(u : ℚ_[7])‖ := by
    have := ms1
    simp only [Rat.coe_castHom] at this
    rw [this]
    exact hs1
  have hs2' : ‖((s2 (cHf τ B C r) ε : ℚ) : ℚ_[7])‖ ≤ ‖(u : ℚ_[7])‖ := by
    have := ms2
    simp only [Rat.coe_castHom] at this
    rw [this]
    exact hs2
  have hd' : ‖((d21 (cHf τ B C r) ε : ℚ) : ℚ_[7])‖ ≤ ‖(u : ℚ_[7])‖ := by
    have := md
    simp only [Rat.coe_castHom] at this
    rw [this]
    exact hd
  -- the normalized quantities are integral, `λ` is small
  have hdivle : ∀ q : ℚ, ‖(q : ℚ_[7])‖ ≤ ‖(u : ℚ_[7])‖ → ‖((q / u : ℚ) : ℚ_[7])‖ ≤ 1 := by
    intro q hq
    rw [Rat.cast_div, norm_div, div_le_one hupos]
    exact hq
  have hl : ‖((1 / u : ℚ) : ℚ_[7])‖ < 1 := by
    rw [Rat.cast_div, Rat.cast_one, norm_div, norm_one, div_lt_one hupos]
    exact hu
  obtain ⟨lS, hlS⟩ : ∃ s : S7, (s : ℚ) = 1 / u := ⟨⟨1 / u, mem_S7.mpr hl.le⟩, rfl⟩
  obtain ⟨aS, haS⟩ : ∃ s : S7, (s : ℚ) = s1 (cHf τ B C r) ε / u :=
    ⟨⟨s1 (cHf τ B C r) ε / u, mem_S7.mpr (hdivle _ hs1')⟩, rfl⟩
  obtain ⟨bS, hbS⟩ : ∃ s : S7, (s : ℚ) = s2 (cHf τ B C r) ε / u :=
    ⟨⟨s2 (cHf τ B C r) ε / u, mem_S7.mpr (hdivle _ hs2')⟩, rfl⟩
  obtain ⟨dS, hdS⟩ : ∃ s : S7, (s : ℚ) = d21 (cHf τ B C r) ε / u :=
    ⟨⟨d21 (cHf τ B C r) ε / u, mem_S7.mpr (hdivle _ hd')⟩, rfl⟩
  have hl0 : res7 lS = 0 := res7_eq_zero_of_norm_lt (by rw [hlS]; exact hl)
  -- the identity in `ℚ`
  have key := key_identity u B C hu0
  have e1 := s1_eq τ B C r hu0
  have e2 := s2_eq τ B C r hu0
  have e3 := d21_eq τ B C r hu0
  rw [← hu_def] at e1 e2 e3
  rw [← e1, ← e2, ← e3] at key
  -- lift to `ℚ ∩ ℤ₇`
  have hS : (11 : S7) = lS * PiK lS aS bS dS := by
    apply Subtype.ext
    show S7.subtype 11 = S7.subtype (lS * PiK lS aS bS dS)
    rw [map_mul, map_PiK, map_ofNat]
    have f1 : S7.subtype lS = 1 / u := hlS
    have f2 : S7.subtype aS = s1 (cHf τ B C r) ε / u := haS
    have f3 : S7.subtype bS = s2 (cHf τ B C r) ε / u := hbS
    have f4 : S7.subtype dS = d21 (cHf τ B C r) ε / u := hdS
    rw [f1, f2, f3, f4, hε_def]
    exact key
  have h7 := congrArg res7 hS
  rw [map_mul, hl0, zero_mul, map_ofNat] at h7
  exact absurd h7 (by decide)

/-- Some coefficient has norm `> ‖u‖`: impossible when `deg μ ≥ 5`. -/
theorem content_contra (hu : 1 < ‖((τ - 1 : ℚ) : ℚ_[7])‖) (hint : IsIntegral ℤ Xv)
    (hroot : Polynomial.aeval Xv (FamilyOne.FHpoly τ B C r) = 0)
    (hcop1 : IsCoprime ((minpoly ℤ Xv).map (Int.castRingHom (ZMod 7))) (X - 1))
    (hcop2 : IsCoprime ((minpoly ℤ Xv).map (Int.castRingHom (ZMod 7))) (X + 1))
    (h5 : 5 ≤ (minpoly ℤ Xv).natDegree)
    (hbig : ∃ i ≤ 6, ‖((τ - 1 : ℚ) : ℚ_[7])‖ < ‖((cHf τ B C r i : ℚ) : ℚ_[7])‖) : False := by
  set u : ℚ := τ - 1 with hu_def
  have hupos : 0 < ‖(u : ℚ_[7])‖ := by linarith
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, norm_zero] at hupos
    exact lt_irrefl _ hupos
  set ε : ℚ := 2 / u with hε_def
  have hε : ‖(ε : ℚ_[7])‖ < 1 := by
    rw [hε_def, Rat.cast_div, norm_div, Rat.cast_ofNat, div_lt_one hupos]
    exact lt_of_le_of_lt norm_two_le hu
  set c := cHf τ B C r with hc_def
  -- the coefficient of largest norm
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range 7)
    (fun i => ‖((c i : ℚ) : ℚ_[7])‖) ⟨0, by simp⟩
  have hj6 : j ≤ 6 := by
    have := Finset.mem_range.mp hj
    omega
  have hmax' : ∀ i ≤ 6, ‖((c i : ℚ) : ℚ_[7])‖ ≤ ‖((c j : ℚ) : ℚ_[7])‖ :=
    fun i hi => hmax i (Finset.mem_range.mpr (by omega))
  obtain ⟨i0, hi0, hbig0⟩ := hbig
  have hκ : ‖(u : ℚ_[7])‖ < ‖((c j : ℚ) : ℚ_[7])‖ := lt_of_lt_of_le hbig0 (hmax' i0 hi0)
  set κ : ℚ := c j with hκ_def
  have hκpos : 0 < ‖(κ : ℚ_[7])‖ := lt_trans hupos hκ
  have hκ0 : κ ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, norm_zero] at hκpos
    exact lt_irrefl _ hκpos
  -- bounds for the division data
  have hb := norm_div_le (c := fun i => ((c i : ℚ) : ℚ_[7])) (ε := (ε : ℚ_[7])) hmax' hε.le
  obtain ⟨b4, b3, b2, b1, b0, -, -, -, -, -⟩ := hb
  obtain ⟨m4, m3, m2, m1, m0, mr1, mr0, -, -, -⟩ := map_div (Rat.castHom ℚ_[7]) c ε
  simp only [Rat.coe_castHom] at m4 m3 m2 m1 m0 mr1 mr0
  have hdivle : ∀ q : ℚ, ‖(q : ℚ_[7])‖ ≤ ‖(κ : ℚ_[7])‖ → ‖((q / κ : ℚ) : ℚ_[7])‖ ≤ 1 := by
    intro q hq
    rw [Rat.cast_div, norm_div, div_le_one hκpos]
    exact hq
  have hdivlt : ∀ q : ℚ, ‖(q : ℚ_[7])‖ ≤ ‖(u : ℚ_[7])‖ → ‖((q / κ : ℚ) : ℚ_[7])‖ < 1 := by
    intro q hq
    rw [Rat.cast_div, norm_div, div_lt_one hκpos]
    exact lt_of_le_of_lt hq hκ
  -- the remainder is small: `‖r₀‖ ≤ ‖u‖`, `‖r₁‖ ≤ ‖u‖`
  have hr := norm_r_le u hu
  have hr0 : ‖((r0 c ε : ℚ) : ℚ_[7])‖ ≤ ‖(u : ℚ_[7])‖ := by
    have e : r0 c ε = -10 * (u ^ 2 + 1) / (3 * u ^ 2) := by
      have h := r0_eq τ B C r hu0
      rw [← hu_def] at h
      exact h
    rw [e]
    exact hr.1
  have hr1 : ‖((r1 c ε : ℚ) : ℚ_[7])‖ ≤ ‖(u : ℚ_[7])‖ := by
    have e : r1 c ε = -5 * (u ^ 2 + 1) * (u ^ 2 + 4) / (3 * u ^ 3) := by
      have h := r1_eq τ B C r hu0
      rw [← hu_def] at h
      exact h
    rw [e]
    exact hr.2
  -- the elements of `ℚ ∩ ℤ₇`
  obtain ⟨PS, hPS⟩ : ∃ PS : ℕ → S7, ∀ i ≤ 6, S7.subtype (PS i) = c i / κ :=
    ⟨fun i => if h : i ≤ 6 then ⟨c i / κ, mem_S7.mpr (hdivle _ (hmax' i h))⟩ else 0,
      fun i hi => by simp only [dif_pos hi] <;> rfl⟩
  obtain ⟨Q4, hQ4⟩ : ∃ s : S7, S7.subtype s = q4 c / κ :=
    ⟨⟨q4 c / κ, mem_S7.mpr (hdivle (q4 c) (by rw [m4]; exact b4))⟩, rfl⟩
  obtain ⟨Q3, hQ3⟩ : ∃ s : S7, S7.subtype s = q3 c ε / κ :=
    ⟨⟨q3 c ε / κ, mem_S7.mpr (hdivle (q3 c ε) (by rw [m3]; exact b3))⟩, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ s : S7, S7.subtype s = q2 c ε / κ :=
    ⟨⟨q2 c ε / κ, mem_S7.mpr (hdivle (q2 c ε) (by rw [m2]; exact b2))⟩, rfl⟩
  obtain ⟨Q1, hQ1⟩ : ∃ s : S7, S7.subtype s = q1 c ε / κ :=
    ⟨⟨q1 c ε / κ, mem_S7.mpr (hdivle (q1 c ε) (by rw [m1]; exact b1))⟩, rfl⟩
  obtain ⟨Q0, hQ0⟩ : ∃ s : S7, S7.subtype s = q0 c ε / κ :=
    ⟨⟨q0 c ε / κ, mem_S7.mpr (hdivle (q0 c ε) (by rw [m0]; exact b0))⟩, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ s : S7, S7.subtype s = r1 c ε / κ :=
    ⟨⟨r1 c ε / κ, mem_S7.mpr (hdivlt (r1 c ε) hr1).le⟩, rfl⟩
  obtain ⟨R0, hR0⟩ : ∃ s : S7, S7.subtype s = r0 c ε / κ :=
    ⟨⟨r0 c ε / κ, mem_S7.mpr (hdivlt (r0 c ε) hr0).le⟩, rfl⟩
  obtain ⟨ES, hES⟩ : ∃ s : S7, S7.subtype s = ε := ⟨⟨ε, mem_S7.mpr hε.le⟩, rfl⟩
  have rR1 : res7 R1 = 0 := res7_eq_zero_of_norm_lt (by
    rw [show ((R1 : S7) : ℚ) = r1 c ε / κ from hR1]
    exact hdivlt _ hr1)
  have rR0 : res7 R0 = 0 := res7_eq_zero_of_norm_lt (by
    rw [show ((R0 : S7) : ℚ) = r0 c ε / κ from hR0]
    exact hdivlt _ hr0)
  have rE : res7 ES = 0 := res7_eq_zero_of_norm_lt (by
    rw [show ((ES : S7) : ℚ) = ε from hES]
    exact hε)
  -- the division relations in `ℚ ∩ ℤ₇`
  obtain ⟨d6, d5, d4, d3, d2, d1, d0⟩ := div_coeffs c ε
  have hrel6 : PS 6 = Q4 := by
    apply Subtype.ext
    show S7.subtype (PS 6) = S7.subtype Q4
    rw [hPS 6 (by norm_num), hQ4, d6]
  have hrel5 : PS 5 = Q3 - ES * Q4 := by
    apply Subtype.ext
    show S7.subtype (PS 5) = S7.subtype (Q3 - ES * Q4)
    rw [map_sub, map_mul, hPS 5 (by norm_num), hQ3, hES, hQ4, d5]
    ring
  have hrel4 : PS 4 = Q2 - ES * Q3 - Q4 := by
    apply Subtype.ext
    show S7.subtype (PS 4) = S7.subtype (Q2 - ES * Q3 - Q4)
    rw [map_sub, map_sub, map_mul, hPS 4 (by norm_num), hQ2, hES, hQ3, hQ4, d4]
    ring
  have hrel3 : PS 3 = Q1 - ES * Q2 - Q3 := by
    apply Subtype.ext
    show S7.subtype (PS 3) = S7.subtype (Q1 - ES * Q2 - Q3)
    rw [map_sub, map_sub, map_mul, hPS 3 (by norm_num), hQ1, hES, hQ2, hQ3, d3]
    ring
  have hrel2 : PS 2 = Q0 - ES * Q1 - Q2 := by
    apply Subtype.ext
    show S7.subtype (PS 2) = S7.subtype (Q0 - ES * Q1 - Q2)
    rw [map_sub, map_sub, map_mul, hPS 2 (by norm_num), hQ0, hES, hQ1, hQ2, d2]
    ring
  have hrel1 : PS 1 = R1 - ES * Q0 - Q1 := by
    apply Subtype.ext
    show S7.subtype (PS 1) = S7.subtype (R1 - ES * Q0 - Q1)
    rw [map_sub, map_sub, map_mul, hPS 1 (by norm_num), hR1, hES, hQ0, hQ1, d1]
    ring
  have hrel0 : PS 0 = R0 - Q0 := by
    apply Subtype.ext
    show S7.subtype (PS 0) = S7.subtype (R0 - Q0)
    rw [map_sub, hPS 0 (by norm_num), hR0, hQ0, d0]
    ring
  -- the polynomial `F_H / κ` over `ℚ ∩ ℤ₇`
  obtain ⟨PP, hPP⟩ : ∃ P : S7[X], P = Polynomial.C (PS 0) + Polynomial.C (PS 1) * X
      + Polynomial.C (PS 2) * X ^ 2 + Polynomial.C (PS 3) * X ^ 3 + Polynomial.C (PS 4) * X ^ 4
      + Polynomial.C (PS 5) * X ^ 5 + Polynomial.C (PS 6) * X ^ 6 := ⟨_, rfl⟩
  have hPPmap : PP.map S7.subtype = Polynomial.C κ⁻¹ * FamilyOne.FHpoly τ B C r := by
    rw [hPP]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    rw [hPS 0 (by norm_num), hPS 1 (by norm_num), hPS 2 (by norm_num), hPS 3 (by norm_num),
      hPS 4 (by norm_num), hPS 5 (by norm_num), hPS 6 (by norm_num)]
    simp only [FamilyOne.FHpoly, hc_def, cHf, div_eq_inv_mul, Polynomial.C_mul]
    ring
  have hPP0 : Polynomial.aeval Xv (PP.map S7.subtype) = 0 := by
    rw [hPPmap, map_mul, hroot, mul_zero]
  have hdvd := minpoly_dvd_red hint PP hPP0
  -- the reduction is `(X² - 1) q̄`
  obtain ⟨QQ, hQQ⟩ : ∃ Q : (ZMod 7)[X], Q = Polynomial.C (res7 Q0) + Polynomial.C (res7 Q1) * X
      + Polynomial.C (res7 Q2) * X ^ 2 + Polynomial.C (res7 Q3) * X ^ 3
      + Polynomial.C (res7 Q4) * X ^ 4 := ⟨_, rfl⟩
  have hred : PP.map res7 = (X - 1) * ((X + 1) * QQ) := by
    rw [hPP]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    rw [hrel6, hrel5, hrel4, hrel3, hrel2, hrel1, hrel0]
    simp only [map_sub, map_mul, rR1, rR0, rE, zero_mul, zero_sub, sub_zero, Polynomial.C_neg,
      Polynomial.C_sub]
    rw [hQQ]
    ring
  rw [hred] at hdvd
  have hQ : (minpoly ℤ Xv).map (Int.castRingHom (ZMod 7)) ∣ QQ :=
    hcop2.dvd_of_dvd_mul_left (hcop1.dvd_of_dvd_mul_left hdvd)
  -- `q̄ ≠ 0`: the coefficient of index `j` of the reduction is `1`
  have hQ0' : QQ ≠ 0 := by
    intro h0
    have hz : PP.map res7 = 0 := by rw [hred, h0, mul_zero, mul_zero]
    have hcoef : ∀ i ≤ 6, (PP.map res7).coeff i = res7 (PS i) := by
      intro i hi
      rw [hPP]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X]
      interval_cases i <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    have hcj := hcoef j hj6
    have hPj : PS j = 1 := by
      apply Subtype.ext
      show S7.subtype (PS j) = S7.subtype 1
      rw [hPS j hj6, map_one]
      exact div_self hκ0
    rw [hz, Polynomial.coeff_zero, hPj, map_one] at hcj
    exact zero_ne_one hcj
  have hdegQ : QQ.natDegree ≤ 4 := by
    rw [hQQ]
    compute_degree
  have hle := Polynomial.natDegree_le_of_dvd hQ hQ0'
  rw [(minpoly.monic hint).natDegree_map] at hle
  omega

end Cases

/-- **Family H, pole of the matrix parameter.** If `7 ∣ den τ`, then `[ℚ(X) : ℚ] ≥ 5` is
impossible for a root `X` of `F_H` whose minimal polynomial reduces coprime to `X ± 1`. -/
theorem famH_tpole (τ B C r : ℚ) (hτ7 : 7 ∣ τ.den) {Xv : ℝ} (hint : IsIntegral ℤ Xv)
    (hroot : Polynomial.aeval Xv (FamilyOne.FHpoly τ B C r) = 0)
    (hcop1 : IsCoprime ((minpoly ℤ Xv).map (Int.castRingHom (ZMod 7))) (X - 1))
    (hcop2 : IsCoprime ((minpoly ℤ Xv).map (Int.castRingHom (ZMod 7))) (X + 1))
    (h5 : 5 ≤ (minpoly ℤ Xv).natDegree) : False := by
  have hT : 1 < ‖(τ : ℚ_[7])‖ := one_lt_norm_of_dvd_den hτ7
  have hu : 1 < ‖((τ - 1 : ℚ) : ℚ_[7])‖ := by
    rw [Rat.cast_sub, Rat.cast_one, sub_eq_add_neg, nadd_eq_left]
    · exact hT
    · rw [norm_neg, norm_one]
      exact hT
  by_cases hall : ∀ i ≤ 6, ‖((cHf τ B C r i : ℚ) : ℚ_[7])‖ ≤ ‖((τ - 1 : ℚ) : ℚ_[7])‖
  · exact digits_contra hu hall
  · push_neg at hall
    exact content_contra hu hint hroot hcop1 hcop2 h5 hall

end FamilyHPole

end NahmDR
