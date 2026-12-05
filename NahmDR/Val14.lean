import NahmDR.FlatExtra
import NahmDR.Geom7

/-!
# The valuation analysis at a simple determinant centre (Lemma 14.6, Propositions 14.7, 14.8)

"Classification of symmetric rank-two modular Nahm sums" (arXiv:2611.12868), Section 14.4.
At a place over a simple admissible centre write `t = h - H` (`H` the centre, `h = a + X`) and
`D` for the Hessian determinant. Multiplying `R, J₂, A_G, J₃, V_G` by `h^3, h^4, h^2, h^6, h^4`
gives polynomials `R♯, J₂♯, A♯, J₃♯, V♯` in `(t, D)`; their low coefficients (the *jets*) are
the fields of `Jets`, and the rest is a remainder of weighted order `4` (`t` of weight one, `D` of
weight two), resp. `2` and `3` for `A♯` and `V♯` (`Pt`). With `R = r D³`, `Ψ₂ = Ψ₃ = 0` and
`D ≠ 0` the three equations are (`Pt.E1`, `Pt.E2`, `Pt.E3`)

  `R♯ = r h³ D³`,   `J₂♯ + r D² h² A♯ + (36/5) r² D⁴ h⁴ = 0`,
  `J₃♯ + r D² h² V♯ + (138/5) r² D⁴ h⁴ A♯ + (2652/25) r³ D⁶ h⁶ = 0`.

The facts `(F1)–(F6)` of Lemma 14.5 are the norm conditions of `Facts`: `‖ρ₂₀‖ = ‖ρ₀₁‖ = 1`, `J₂♯`
and `J₃♯` vanish at the centre modulo `7` with unit quotients `A₂, A₃` (`‖j₀₀‖ = ‖k₀₀‖ = 1/7`), the
linear jets `j₁₀, k₁₀`, the quadratic jet `K₂ = k₂₀ + k₀₁D₂` of `J₃` along `R = 0`, and `α₀₀, v₀₀,
v₁₀` are divisible by `7`. Here `D₂ = -ρ₂₀/ρ₀₁`, `D₃ = -(ρ₃₀ + ρ₁₁D₂)/ρ₀₁` (`R = 0` is
`D = D₂t² + D₃t³ + …`).

* `rD2_lt`, `two_balance` (Lemma 14.6): `‖rD²‖ < 1`, `‖D‖ = ‖t‖²` and `‖D − D₂t²‖ < ‖t‖²`.
* `pole` (Proposition 14.8): if `‖r‖ = 7^m`, `m ≥ 1`, and `‖t‖³ = 1/7` or `‖t‖² ≤ 1/7`, then
  `‖t‖³ = 1/7`, `m = 1`, `ζ = r D₂² t³` is a unit, and `Q(ζ) = H₂ + h²α₁₀ζ + (36/5)h⁴ζ²` and
  `k₀₀ r D₂² + ζ c(ζ)` are small, with
  `c(ζ) = T₃ + (k₀₁h³D₂/ρ₀₁ + h²V₂)ζ + (138/5)h⁴α₁₀ζ² + (2652/25)h⁶ζ³`.
* `integral` (Proposition 14.7): if `‖r‖ ≤ 1`, `‖t‖³ ≤ 1/7` and an element `H₂` of norm `< 1`
  has norm `≤ 1/7`, then `‖t‖³ = 1/7`, `‖H₂‖ ≤ 1/7`, `‖H₃‖ = ‖T₃‖ = 1` and
  `‖j₀₀T₃ − k₀₀H₃‖ < 1/7` (that is, `A₂T₃ ≡ A₃H₃`).

Write `τ = -log₇‖t‖`. No place has `τ > 1/2`, whatever the scalar (`pole_deep`: `E₂` forces
`‖rD²‖² = 1/7`, and then `k₀₀` dominates `E₃`). At a scalar pole `τ = 1/2` is impossible
(`pole_half`: `m = 1` and `k₀₀` dominates `E₃`), and `τ = 1/3` gives the conclusions
(`E2_main`, `E3_main`, through the identities `E₂ = t²Q(ζ) + R₂` and `E₃ = k₀₀ + t³c(ζ) + R₃` with
`‖R₂‖ < ‖t‖²`, `‖R₃‖ < ‖t‖³`). In the integral case `E₃` alone forces `τ = 1/3` (`k₁₀ ≡ K₂ ≡ 0`),
and then `E₂` forces `H₂ ≡ 0`.

The hypotheses on `‖t‖` come from the Nahm series at the centre (`‖t‖³ = 1/7` at an Eisenstein
centre, `‖t‖² ≤ 1/7` otherwise); no integrality of `τ` and not the paper's `e ≤ 3` are used. The proofs are norm estimates; the algebraic decompositions are
checked by `ring` / `linear_combination` (and, independently, by `tools/val14/check_val14.py`,
which reads the definitions from this file and verifies the identities with `sympy`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra

namespace NahmDR.Val14

/-! ## Helpers -/

theorem unitN {n : ℕ} (h : Nat.Coprime 7 n) : ‖(n : C7)‖ = 1 := C7.norm_natCast_eq_one h

theorem n36 : ‖(36 / 5 : C7)‖ = 1 := by
  have h1 : ‖((36 : ℕ) : C7)‖ = 1 := unitN (by norm_num)
  have h2 : ‖((5 : ℕ) : C7)‖ = 1 := unitN (by norm_num)
  push_cast at h1 h2
  rw [norm_div, h1, h2, div_one]

theorem n138 : ‖(138 / 5 : C7)‖ = 1 := by
  have h1 : ‖((138 : ℕ) : C7)‖ = 1 := unitN (by norm_num)
  have h2 : ‖((5 : ℕ) : C7)‖ = 1 := unitN (by norm_num)
  push_cast at h1 h2
  rw [norm_div, h1, h2, div_one]

theorem n2652 : ‖(2652 / 25 : C7)‖ = 1 := by
  have h1 : ‖((2652 : ℕ) : C7)‖ = 1 := unitN (by norm_num)
  have h2 : ‖((25 : ℕ) : C7)‖ = 1 := unitN (by norm_num)
  push_cast at h1 h2
  rw [norm_div, h1, h2, div_one]

theorem nle2 : ‖(2 : C7)‖ ≤ 1 := by simpa using norm_nat_le 2

theorem nle3 : ‖(3 : C7)‖ ≤ 1 := by simpa using norm_nat_le 3

theorem nlt_sub {x y : C7} {B : ℝ} (hx : ‖x‖ < B) (hy : ‖y‖ < B) : ‖x - y‖ < B := by
  rw [sub_eq_add_neg]
  exact nlt_add hx (by rwa [norm_neg])

theorem nle_sub {x y : C7} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖x - y‖ ≤ B := by
  rw [sub_eq_add_neg]
  exact nle_add hx (by rwa [norm_neg])

/-- `aⁿ < bⁿ`, `b ≥ 0`, `n ≠ 0` give `a < b`. -/
theorem lt_of_pow_lt {a b : ℝ} {n : ℕ} (hn : n ≠ 0) (hb : 0 ≤ b) (h : a ^ n < b ^ n) : a < b := by
  by_contra hc
  push_neg at hc
  exact absurd h (not_lt.mpr (pow_le_pow_left₀ hb hc n))

/-- `aⁿ ≤ bⁿ`, `b ≥ 0`, `n ≠ 0` give `a ≤ b`. -/
theorem le_of_pow_le {a b : ℝ} {n : ℕ} (hn : n ≠ 0) (hb : 0 ≤ b) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra hc
  push_neg at hc
  exact absurd h (not_le.mpr (pow_lt_pow_left₀ hc hb hn))

/-- `aⁿ = bⁿ` with `a, b ≥ 0`, `n ≠ 0` gives `a = b`. -/
theorem eq_of_pow_eq {a b : ℝ} {n : ℕ} (hn : n ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ n = b ^ n) : a = b :=
  le_antisymm (le_of_pow_le hn hb h.le) (le_of_pow_le hn ha h.ge)

/-- `a < A`, `b ≤ B`, `0 < B` give `a b < A B`. -/
theorem lt_mul_le {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a < A) (h2 : b ≤ B) (hB : 0 < B) :
    a * b < A * B :=
  calc a * b ≤ a * B := mul_le_mul_of_nonneg_left h2 ha
    _ < A * B := mul_lt_mul_of_pos_right h1 hB

/-- `‖x y‖ < A B` from `‖x‖ < A`, `‖y‖ ≤ B`, `0 < B`. -/
theorem nmul_lt {x y : C7} {A B : ℝ} (hx : ‖x‖ < A) (hy : ‖y‖ ≤ B) (hB : 0 < B) :
    ‖x * y‖ < A * B := by
  rw [norm_mul]
  exact lt_mul_le (norm_nonneg _) (norm_nonneg _) hx hy hB

/-- `‖x y‖ ≤ A B` from `‖x‖ ≤ A`, `‖y‖ ≤ B`, `0 ≤ A`. -/
theorem nmul_le {x y : C7} {A B : ℝ} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) (hA : 0 ≤ A) :
    ‖x * y‖ ≤ A * B := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) hA

/-- A sum `x + y` with `‖y‖ < ‖x‖` is not zero. -/
theorem add_ne_zero_of_lt {x y : C7} (h : ‖y‖ < ‖x‖) : x + y ≠ 0 := by
  intro h0
  have e := nadd_of_lt h
  rw [h0, norm_zero] at e
  rw [← e] at h
  exact absurd h (not_lt.mpr (norm_nonneg _))

/-- `‖c gⁿ x‖ = ‖x‖` for `‖c‖ = ‖g‖ = 1`. -/
theorem ncu {c g x : C7} {n : ℕ} (hc : ‖c‖ = 1) (hg : ‖g‖ = 1) : ‖c * g ^ n * x‖ = ‖x‖ := by
  simp only [norm_mul, norm_pow, hc, hg, one_pow, one_mul]

/-! ## The data -/

/-- `max(‖t‖⁴, ‖t‖²‖D‖, ‖D‖²)`. -/
def W4 (t D : C7) : ℝ := max (‖t‖ ^ 4) (max (‖t‖ ^ 2 * ‖D‖) (‖D‖ ^ 2))

/-- `max(‖t‖³, ‖t‖ ‖D‖)`. -/
def W3 (t D : C7) : ℝ := max (‖t‖ ^ 3) (‖t‖ * ‖D‖)

/-- `max(‖t‖², ‖D‖)`. -/
def W2 (t D : C7) : ℝ := max (‖t‖ ^ 2) ‖D‖

/-- The jets of `R♯, J₂♯, A♯, J₃♯, V♯` at the centre, and the coefficients `D₂, D₃` of `R = 0`. -/
structure Jets where
  (ρ20 ρ30 ρ01 ρ11 D2 D3 j00 j10 j20 j30 j01 j11 α00 α10 k00 k10 k20 k30 k01 k11
    v00 v10 v20 v01 : C7)

namespace Jets

variable (J : Jets)

/-- The quadratic jet of `J₂` along `R = 0`. -/
def H2 : C7 := J.j20 + J.j01 * J.D2

/-- The cubic jet of `J₂` along `R = 0`. -/
def H3 : C7 := J.j30 + J.j01 * J.D3 + J.j11 * J.D2

/-- The quadratic jet of `J₃` along `R = 0`. -/
def K2 : C7 := J.k20 + J.k01 * J.D2

/-- The cubic jet of `J₃` along `R = 0`. -/
def T3 : C7 := J.k30 + J.k01 * J.D3 + J.k11 * J.D2

/-- The quadratic jet of `V_G` along `R = 0`. -/
def V2 : C7 := J.v20 + J.v01 * J.D2

end Jets

/-- The facts `(F1)–(F6)` in the chart. -/
structure Facts (J : Jets) : Prop where
  hD2 : J.ρ01 * J.D2 = -J.ρ20
  hD3 : J.ρ01 * J.D3 = -(J.ρ30 + J.ρ11 * J.D2)
  ρ20 : ‖J.ρ20‖ = 1
  ρ01 : ‖J.ρ01‖ = 1
  ρ30 : ‖J.ρ30‖ ≤ 1
  ρ11 : ‖J.ρ11‖ ≤ 1
  j00 : ‖J.j00‖ = 7⁻¹
  j10 : ‖J.j10‖ ≤ 7⁻¹
  j20 : ‖J.j20‖ ≤ 1
  j30 : ‖J.j30‖ ≤ 1
  j01 : ‖J.j01‖ ≤ 1
  j11 : ‖J.j11‖ ≤ 1
  α00 : ‖J.α00‖ ≤ 7⁻¹
  α10 : ‖J.α10‖ ≤ 1
  k00 : ‖J.k00‖ = 7⁻¹
  k10 : ‖J.k10‖ ≤ 7⁻¹
  K2 : ‖J.K2‖ ≤ 7⁻¹
  k20 : ‖J.k20‖ ≤ 1
  k30 : ‖J.k30‖ ≤ 1
  k01 : ‖J.k01‖ ≤ 1
  k11 : ‖J.k11‖ ≤ 1
  v00 : ‖J.v00‖ ≤ 7⁻¹
  v10 : ‖J.v10‖ ≤ 7⁻¹
  v20 : ‖J.v20‖ ≤ 1
  v01 : ‖J.v01‖ ≤ 1

/-- `R♯` at the point. -/
def Rs (J : Jets) (t D e1 : C7) : C7 :=
  J.ρ20 * t ^ 2 + J.ρ30 * t ^ 3 + J.ρ01 * D + J.ρ11 * (t * D) + e1

/-- `J₂♯` at the point. -/
def J2s (J : Jets) (t D e2 : C7) : C7 :=
  J.j00 + J.j10 * t + J.j20 * t ^ 2 + J.j30 * t ^ 3 + J.j01 * D + J.j11 * (t * D) + e2

/-- `A♯` at the point. -/
def As (J : Jets) (t eA : C7) : C7 := J.α00 + J.α10 * t + eA

/-- `J₃♯` at the point. -/
def J3s (J : Jets) (t D e3 : C7) : C7 :=
  J.k00 + J.k10 * t + J.k20 * t ^ 2 + J.k30 * t ^ 3 + J.k01 * D + J.k11 * (t * D) + e3

/-- `V♯` at the point. -/
def Vs (J : Jets) (t D eV : C7) : C7 := J.v00 + J.v10 * t + J.v20 * t ^ 2 + J.v01 * D + eV

/-- A point of the chart with the three coefficient equations. -/
structure Pt (J : Jets) (t D r h e1 e2 e3 eA eV : C7) : Prop where
  hh : ‖h‖ = 1
  ht : ‖t‖ < 1
  hD0 : D ≠ 0
  hD : ‖D‖ < 1
  E1 : Rs J t D e1 = r * h ^ 3 * D ^ 3
  E2 : J2s J t D e2 + r * D ^ 2 * h ^ 2 * As J t eA + 36 / 5 * r ^ 2 * D ^ 4 * h ^ 4 = 0
  E3 : J3s J t D e3 + r * D ^ 2 * h ^ 2 * Vs J t D eV + 138 / 5 * r ^ 2 * D ^ 4 * h ^ 4 * As J t eA +
    2652 / 25 * r ^ 3 * D ^ 6 * h ^ 6 = 0
  e1 : ‖e1‖ ≤ W4 t D
  e2 : ‖e2‖ ≤ W4 t D
  e3 : ‖e3‖ ≤ W4 t D
  eA : ‖eA‖ ≤ W2 t D
  eV : ‖eV‖ ≤ W3 t D

/-- The `ζ` of Proposition 14.8. -/
def zeta (J : Jets) (r t : C7) : C7 := r * J.D2 ^ 2 * t ^ 3

/-- `Q(ζ)`. -/
def Qv (J : Jets) (h z : C7) : C7 := J.H2 + h ^ 2 * J.α10 * z + 36 / 5 * h ^ 4 * z ^ 2

/-- `c(ζ)`. -/
def cv (J : Jets) (h z : C7) : C7 :=
  J.T3 + (J.k01 * h ^ 3 * J.D2 * J.ρ01⁻¹ + h ^ 2 * J.V2) * z + 138 / 5 * h ^ 4 * J.α10 * z ^ 2 +
    2652 / 25 * h ^ 6 * z ^ 3

/-- `ε₁ = r D² − ζ t`. -/
def eps (J : Jets) (r t D : C7) : C7 := r * D ^ 2 - zeta J r t * t

/-- The part `v₀₀ + v₁₀t + v₀₁(D − D₂t²) + e_V` of `V♯`. -/
def Vb (J : Jets) (t D eV : C7) : C7 := J.v00 + J.v10 * t + J.v01 * (D - J.D2 * t ^ 2) + eV

/-- The remainder in `E₂ = t² Q(ζ) + R₂` (scalar pole). -/
def R2 (J : Jets) (t D r h e2 eA : C7) : C7 :=
  (J.j00 + J.j10 * t + J.j30 * t ^ 3 + J.j01 * (D - J.D2 * t ^ 2) + J.j11 * (t * D) + e2) +
    (zeta J r t * h ^ 2 * t * (J.α00 + eA) + eps J r t D * h ^ 2 * As J t eA) +
    36 / 5 * h ^ 4 * (2 * zeta J r t * t * eps J r t D + eps J r t D ^ 2)

/-- The remainder in `E₃ = k₀₀ + t³ c(ζ) + R₃` (scalar pole, on `R♯ = r h³D³`). -/
def R3 (J : Jets) (t D r h e1 e3 eA eV : C7) : C7 :=
  (J.k10 * t + J.K2 * t ^ 2 + J.k11 * (t * (D - J.D2 * t ^ 2)) + e3) +
    J.k01 * J.ρ01⁻¹ * (h ^ 3 * (zeta J r t * t * (D - J.D2 * t ^ 2) + eps J r t D * D)) -
    J.k01 * J.ρ01⁻¹ * (J.ρ11 * (t * (D - J.D2 * t ^ 2)) + e1) +
    (zeta J r t * h ^ 2 * t * Vb J t D eV + eps J r t D * h ^ 2 * Vs J t D eV) +
    138 / 5 * h ^ 4 * (zeta J r t ^ 2 * t ^ 2 * (J.α00 + eA) +
      (2 * zeta J r t * t * eps J r t D + eps J r t D ^ 2) * As J t eA) +
    2652 / 25 * h ^ 6 * (3 * zeta J r t ^ 2 * t ^ 2 * eps J r t D +
      3 * zeta J r t * t * eps J r t D ^ 2 + eps J r t D ^ 3)

/-- The remainder in `E₂ = j₀₀ + j₁₀t + H₂t² + H₃t³ + B₂` (integral scalar). -/
def B2 (J : Jets) (t D r h e2 eA : C7) : C7 :=
  J.j01 * (D - J.D2 * t ^ 2 - J.D3 * t ^ 3) + J.j11 * (t * (D - J.D2 * t ^ 2)) + e2 +
    r * D ^ 2 * h ^ 2 * As J t eA + 36 / 5 * r ^ 2 * D ^ 4 * h ^ 4

/-- The remainder in `E₃ = k₀₀ + k₁₀t + K₂t² + T₃t³ + B₃` (integral scalar). -/
def B3 (J : Jets) (t D r h e3 eA eV : C7) : C7 :=
  J.k01 * (D - J.D2 * t ^ 2 - J.D3 * t ^ 3) + J.k11 * (t * (D - J.D2 * t ^ 2)) + e3 +
    r * D ^ 2 * h ^ 2 * Vs J t D eV + 138 / 5 * r ^ 2 * D ^ 4 * h ^ 4 * As J t eA +
    2652 / 25 * r ^ 3 * D ^ 6 * h ^ 6

variable {J : Jets} {t D r h e1 e2 e3 eA eV : C7}

/-! ## First bounds -/

theorem nD2 (F : Facts J) : ‖J.D2‖ = 1 := by
  have h := congrArg (fun z : C7 => ‖z‖) F.hD2
  simp only [norm_mul, norm_neg, F.ρ01, F.ρ20, one_mul] at h
  exact h

theorem nD3 (F : Facts J) : ‖J.D3‖ ≤ 1 := by
  have h := congrArg (fun z : C7 => ‖z‖) F.hD3
  simp only [norm_mul, norm_neg, F.ρ01, one_mul] at h
  rw [h]
  exact nle_add F.ρ30 (by rw [norm_mul, nD2 F, mul_one]; exact F.ρ11)

theorem nH2 (F : Facts J) : ‖J.H2‖ ≤ 1 := by
  unfold Jets.H2
  exact nle_add F.j20 (by rw [norm_mul, nD2 F, mul_one]; exact F.j01)

theorem nH3 (F : Facts J) : ‖J.H3‖ ≤ 1 := by
  unfold Jets.H3
  refine nle_add (nle_add F.j30 ?_) (by rw [norm_mul, nD2 F, mul_one]; exact F.j11)
  exact (nmul_le F.j01 (nD3 F) zero_le_one).trans (le_of_eq (one_mul 1))

theorem nT3 (F : Facts J) : ‖J.T3‖ ≤ 1 := by
  unfold Jets.T3
  refine nle_add (nle_add F.k30 ?_) (by rw [norm_mul, nD2 F, mul_one]; exact F.k11)
  exact (nmul_le F.k01 (nD3 F) zero_le_one).trans (le_of_eq (one_mul 1))

theorem ρ01_ne (F : Facts J) : J.ρ01 ≠ 0 := by
  intro h0
  have h := F.ρ01
  rw [h0, norm_zero] at h
  exact zero_ne_one h

theorem W4_lt_one (ht : ‖t‖ < 1) (hD : ‖D‖ < 1) : W4 t D < 1 := by
  have h0 := norm_nonneg t
  have h1 := norm_nonneg D
  unfold W4
  refine max_lt (pow_lt_one₀ h0 ht (by norm_num)) (max_lt ?_ (pow_lt_one₀ h1 hD (by norm_num)))
  calc ‖t‖ ^ 2 * ‖D‖ ≤ 1 * ‖D‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ h0 ht.le) h1
    _ < 1 := by linarith

theorem W3_lt_one (ht : ‖t‖ < 1) (hD : ‖D‖ < 1) : W3 t D < 1 := by
  unfold W3
  refine max_lt (pow_lt_one₀ (norm_nonneg t) ht (by norm_num)) ?_
  calc ‖t‖ * ‖D‖ ≤ 1 * ‖D‖ := mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
    _ < 1 := by linarith

theorem W2_lt_one (ht : ‖t‖ < 1) (hD : ‖D‖ < 1) : W2 t D < 1 :=
  max_lt (pow_lt_one₀ (norm_nonneg t) ht (by norm_num)) hD

theorem W4_eq (hDt : ‖D‖ = ‖t‖ ^ 2) : W4 t D = ‖t‖ ^ 4 := by
  unfold W4
  rw [hDt]
  have e1 : ‖t‖ ^ 2 * ‖t‖ ^ 2 = ‖t‖ ^ 4 := by ring
  have e2 : (‖t‖ ^ 2) ^ 2 = ‖t‖ ^ 4 := by ring
  rw [e1, e2]
  simp only [max_self]

theorem W3_eq (hDt : ‖D‖ = ‖t‖ ^ 2) : W3 t D = ‖t‖ ^ 3 := by
  unfold W3
  rw [hDt]
  have e : ‖t‖ * ‖t‖ ^ 2 = ‖t‖ ^ 3 := by ring
  rw [e]
  simp only [max_self]

theorem W2_eq (hDt : ‖D‖ = ‖t‖ ^ 2) : W2 t D = ‖t‖ ^ 2 := by
  unfold W2
  rw [hDt]
  simp only [max_self]

/-- A term `c x` with `‖c‖ ≤ 1` has norm at most `‖x‖`. -/
theorem nterm {c x : C7} (hc : ‖c‖ ≤ 1) : ‖c * x‖ ≤ ‖x‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hc

theorem J2s_lt (F : Facts J) (ht : ‖t‖ < 1) (hD : ‖D‖ < 1) (he : ‖e2‖ ≤ W4 t D) :
    ‖J2s J t D e2‖ < 1 := by
  have h0 := norm_nonneg t
  have t2 : ‖t ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ h0 ht (by norm_num)
  have t3 : ‖t ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ h0 ht (by norm_num)
  have tD : ‖t * D‖ < 1 := by
    rw [norm_mul]
    calc ‖t‖ * ‖D‖ ≤ 1 * ‖D‖ := mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
      _ < 1 := by linarith
  have j7 : (7⁻¹ : ℝ) < 1 := by norm_num
  unfold J2s
  refine nlt_add (nlt_add (nlt_add (nlt_add (nlt_add (nlt_add ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · rw [F.j00]; exact j7
  · exact lt_of_le_of_lt (nterm (F.j10.trans j7.le)) ht
  · exact lt_of_le_of_lt (nterm F.j20) t2
  · exact lt_of_le_of_lt (nterm F.j30) t3
  · exact lt_of_le_of_lt (nterm F.j01) hD
  · exact lt_of_le_of_lt (nterm F.j11) tD
  · exact lt_of_le_of_lt he (W4_lt_one ht hD)

theorem As_lt (F : Facts J) (ht : ‖t‖ < 1) (hD : ‖D‖ < 1) (he : ‖eA‖ ≤ W2 t D) :
    ‖As J t eA‖ < 1 := by
  unfold As
  refine nlt_add (nlt_add ?_ ?_) (lt_of_le_of_lt he (W2_lt_one ht hD))
  · exact lt_of_le_of_lt F.α00 (by norm_num)
  · exact lt_of_le_of_lt (nterm F.α10) ht

theorem Vs_lt (F : Facts J) (ht : ‖t‖ < 1) (hD : ‖D‖ < 1) (he : ‖eV‖ ≤ W3 t D) :
    ‖Vs J t D eV‖ < 1 := by
  have h0 := norm_nonneg t
  have t2 : ‖t ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ h0 ht (by norm_num)
  have j7 : (7⁻¹ : ℝ) < 1 := by norm_num
  unfold Vs
  refine nlt_add (nlt_add (nlt_add (nlt_add ?_ ?_) ?_) ?_) (lt_of_le_of_lt he (W3_lt_one ht hD))
  · exact lt_of_le_of_lt F.v00 j7
  · exact lt_of_le_of_lt (nterm (F.v10.trans j7.le)) ht
  · exact lt_of_le_of_lt (nterm F.v20) t2
  · exact lt_of_le_of_lt (nterm F.v01) hD

theorem nrD2h (hh : ‖h‖ = 1) (x : C7) : ‖r * D ^ 2 * h ^ 2 * x‖ = ‖r * D ^ 2‖ * ‖x‖ := by
  simp only [norm_mul, norm_pow, hh]
  ring

theorem nr36 (hh : ‖h‖ = 1) : ‖(36 / 5 : C7) * r ^ 2 * D ^ 4 * h ^ 4‖ = ‖r * D ^ 2‖ ^ 2 := by
  simp only [norm_mul, norm_pow, n36, hh]
  ring

theorem nr138 (hh : ‖h‖ = 1) (x : C7) :
    ‖(138 / 5 : C7) * r ^ 2 * D ^ 4 * h ^ 4 * x‖ = ‖r * D ^ 2‖ ^ 2 * ‖x‖ := by
  simp only [norm_mul, norm_pow, n138, hh]
  ring

theorem nr2652 (hh : ‖h‖ = 1) : ‖(2652 / 25 : C7) * r ^ 3 * D ^ 6 * h ^ 6‖ = ‖r * D ^ 2‖ ^ 3 := by
  simp only [norm_mul, norm_pow, n2652, hh]
  ring

/-! ## The algebraic decompositions -/

/-- `E₂ = t² Q(ζ) + R₂`. -/
theorem E2_split : J2s J t D e2 + r * D ^ 2 * h ^ 2 * As J t eA + 36 / 5 * r ^ 2 * D ^ 4 * h ^ 4 =
    t ^ 2 * Qv J h (zeta J r t) + R2 J t D r h e2 eA := by
  unfold J2s R2 Qv eps zeta Jets.H2 As
  ring

/-- `E₂ = j₀₀ + (j₁₀t + H₂t² + H₃t³ + B₂)`. -/
theorem E2_int : J2s J t D e2 + r * D ^ 2 * h ^ 2 * As J t eA + 36 / 5 * r ^ 2 * D ^ 4 * h ^ 4 =
    J.j00 + (J.j10 * t + J.H2 * t ^ 2 + J.H3 * t ^ 3 + B2 J t D r h e2 eA) := by
  unfold J2s B2 Jets.H2 Jets.H3
  ring

/-- `E₃ = k₀₀ + (k₁₀t + K₂t² + T₃t³ + B₃)`. -/
theorem E3_int : J3s J t D e3 + r * D ^ 2 * h ^ 2 * Vs J t D eV +
    138 / 5 * r ^ 2 * D ^ 4 * h ^ 4 * As J t eA + 2652 / 25 * r ^ 3 * D ^ 6 * h ^ 6 =
    J.k00 + (J.k10 * t + J.K2 * t ^ 2 + J.T3 * t ^ 3 + B3 J t D r h e3 eA eV) := by
  unfold J3s B3 Jets.K2 Jets.T3
  ring

/-! ## Lemma 14.6 -/

/-- **Lemma 14.6 (i).** `‖r D²‖ < 1`. -/
theorem rD2_lt (F : Facts J) (P : Pt J t D r h e1 e2 e3 eA eV) : ‖r * D ^ 2‖ < 1 := by
  by_contra hcon
  push_neg at hcon
  have h1 := J2s_lt F P.ht P.hD P.e2
  have h2 := As_lt F P.ht P.hD P.eA
  have hT2 : ‖r * D ^ 2 * h ^ 2 * As J t eA‖ < ‖r * D ^ 2‖ := by
    rw [norm_mul, norm_mul (r * D ^ 2), norm_pow, P.hh, one_pow, mul_one]
    calc ‖r * D ^ 2‖ * ‖As J t eA‖ < ‖r * D ^ 2‖ * 1 :=
          mul_lt_mul_of_pos_left h2 (by linarith)
      _ = ‖r * D ^ 2‖ := mul_one _
  have hT3 : ‖(36 / 5 : C7) * r ^ 2 * D ^ 4 * h ^ 4‖ = ‖r * D ^ 2‖ ^ 2 := nr36 P.hh
  have hle : ‖r * D ^ 2‖ ≤ ‖r * D ^ 2‖ ^ 2 := by nlinarith
  have hlt : ‖J2s J t D e2 + r * D ^ 2 * h ^ 2 * As J t eA‖ <
      ‖(36 / 5 : C7) * r ^ 2 * D ^ 4 * h ^ 4‖ := by
    rw [hT3]
    exact lt_of_lt_of_le (nlt_add (lt_of_lt_of_le h1 hcon) hT2) hle
  have hne := add_ne_zero_of_lt hlt
  apply hne
  linear_combination P.E2

/-- `ρ₀₁ (D − D₂t²) = r h³D³ − ρ₃₀t³ − ρ₁₁tD − e₁`. -/
theorem key_eq (F : Facts J) (P : Pt J t D r h e1 e2 e3 eA eV) :
    J.ρ01 * (D - J.D2 * t ^ 2) = r * h ^ 3 * D ^ 3 - J.ρ30 * t ^ 3 - J.ρ11 * (t * D) - e1 := by
  have e := P.E1
  unfold Rs at e
  linear_combination e - t ^ 2 * F.hD2

/-- `ρ₀₁ (D − D₂t² − D₃t³) = r h³D³ − ρ₁₁ t (D − D₂t²) − e₁`. -/
theorem refine_eq (F : Facts J) (P : Pt J t D r h e1 e2 e3 eA eV) :
    J.ρ01 * (D - J.D2 * t ^ 2 - J.D3 * t ^ 3) =
      r * h ^ 3 * D ^ 3 - J.ρ11 * (t * (D - J.D2 * t ^ 2)) - e1 := by
  have e := P.E1
  unfold Rs at e
  linear_combination e - t ^ 2 * F.hD2 - t ^ 3 * F.hD3

/-- **Lemma 14.6 (ii).** `‖D‖ = ‖t‖²` and `‖D − D₂t²‖ < ‖t‖²`. -/
theorem two_balance (F : Facts J) (P : Pt J t D r h e1 e2 e3 eA eV) :
    ‖D‖ = ‖t‖ ^ 2 ∧ ‖D - J.D2 * t ^ 2‖ < ‖t‖ ^ 2 := by
  have hN := rD2_lt F P
  have hT0 := norm_nonneg t
  have hDp : 0 < ‖D‖ := norm_pos_iff.mpr P.hD0
  set M := max (‖t‖ ^ 2) ‖D‖ with hMdef
  have hM : 0 < M := lt_of_lt_of_le hDp (le_max_right _ _)
  have hDM : ‖D‖ ≤ M := le_max_right _ _
  have htM : ‖t‖ ^ 2 ≤ M := le_max_left _ _
  have hRHS : ‖r * h ^ 3 * D ^ 3 - J.ρ30 * t ^ 3 - J.ρ11 * (t * D) - e1‖ < M := by
    refine nlt_sub (nlt_sub (nlt_sub ?_ ?_) ?_) ?_
    · have e : ‖r * h ^ 3 * D ^ 3‖ = ‖r * D ^ 2‖ * ‖D‖ := by
        simp only [norm_mul, norm_pow, P.hh]
        ring
      rw [e]
      calc ‖r * D ^ 2‖ * ‖D‖ < 1 * ‖D‖ := mul_lt_mul_of_pos_right hN hDp
        _ = ‖D‖ := one_mul _
        _ ≤ M := hDM
    · refine lt_of_le_of_lt (nterm F.ρ30) ?_
      rw [norm_pow]
      calc ‖t‖ ^ 3 = ‖t‖ ^ 2 * ‖t‖ := by ring
        _ ≤ M * ‖t‖ := mul_le_mul_of_nonneg_right htM hT0
        _ < M * 1 := mul_lt_mul_of_pos_left P.ht hM
        _ = M := mul_one _
    · refine lt_of_le_of_lt (nterm F.ρ11) ?_
      rw [norm_mul]
      calc ‖t‖ * ‖D‖ ≤ ‖t‖ * M := mul_le_mul_of_nonneg_left hDM hT0
        _ < 1 * M := mul_lt_mul_of_pos_right P.ht hM
        _ = M := one_mul _
    · refine lt_of_le_of_lt P.e1 ?_
      have t2 : ‖t‖ ^ 2 < 1 := pow_lt_one₀ hT0 P.ht (by norm_num)
      unfold W4
      refine max_lt ?_ (max_lt ?_ ?_)
      · calc ‖t‖ ^ 4 = ‖t‖ ^ 2 * ‖t‖ ^ 2 := by ring
          _ ≤ M * ‖t‖ ^ 2 := mul_le_mul_of_nonneg_right htM (by positivity)
          _ < M * 1 := mul_lt_mul_of_pos_left t2 hM
          _ = M := mul_one _
      · calc ‖t‖ ^ 2 * ‖D‖ ≤ M * ‖D‖ := mul_le_mul_of_nonneg_right htM (norm_nonneg _)
          _ < M * 1 := mul_lt_mul_of_pos_left P.hD hM
          _ = M := mul_one _
      · calc ‖D‖ ^ 2 = ‖D‖ * ‖D‖ := by ring
          _ ≤ M * ‖D‖ := mul_le_mul_of_nonneg_right hDM (norm_nonneg _)
          _ < M * 1 := mul_lt_mul_of_pos_left P.hD hM
          _ = M := mul_one _
  have hdiff : ‖D - J.D2 * t ^ 2‖ < M := by
    have e := congrArg (fun z : C7 => ‖z‖) (key_eq F P)
    simp only [norm_mul, F.ρ01, one_mul] at e
    rw [e]
    exact hRHS
  have hD2t : ‖J.D2 * t ^ 2‖ = ‖t‖ ^ 2 := by rw [norm_mul, nD2 F, one_mul, norm_pow]
  have heq : ‖D‖ = ‖t‖ ^ 2 := by
    by_contra hne
    have hne' : ‖D‖ ≠ ‖-(J.D2 * t ^ 2)‖ := by rw [norm_neg, hD2t]; exact hne
    have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne'
    rw [← sub_eq_add_neg, norm_neg, hD2t, max_comm] at e
    rw [e] at hdiff
    exact lt_irrefl _ hdiff
  refine ⟨heq, ?_⟩
  have hM2 : M = ‖t‖ ^ 2 := by rw [hMdef, heq, max_self]
  rw [← hM2]
  exact hdiff

/-! ## At a point -/

section Point

variable (F : Facts J) (P : Pt J t D r h e1 e2 e3 eA eV)

include F P

/-- `‖t‖ > 0`. -/
theorem t_pos : 0 < ‖t‖ := by
  have hDp : 0 < ‖D‖ := norm_pos_iff.mpr P.hD0
  have h := (two_balance F P).1
  rw [h] at hDp
  by_contra hc
  push_neg at hc
  have : ‖t‖ = 0 := le_antisymm hc (norm_nonneg _)
  rw [this] at hDp
  norm_num at hDp

/-- `‖r D²‖ = ‖r‖ ‖t‖⁴`. -/
theorem norm_rD2 : ‖r * D ^ 2‖ = ‖r‖ * ‖t‖ ^ 4 := by
  rw [norm_mul, norm_pow, (two_balance F P).1]
  ring

/-- `‖h^n x‖ = ‖x‖`. -/
theorem nhx (n : ℕ) (x : C7) : ‖h ^ n * x‖ = ‖x‖ := by
  rw [norm_mul, norm_pow, P.hh, one_pow, one_mul]

/-- `‖D − D₂t²‖ ≤ max(‖r D²‖ ‖D‖, ‖t‖³, W₄)`. -/
theorem dev_le : ‖D - J.D2 * t ^ 2‖ ≤ max (‖r * D ^ 2‖ * ‖D‖) (max (‖t‖ ^ 3) (W4 t D)) := by
  have e := congrArg (fun z : C7 => ‖z‖) (key_eq F P)
  simp only [norm_mul, F.ρ01, one_mul] at e
  rw [e]
  have hDt := (two_balance F P).1
  refine nle_sub (nle_sub (nle_sub ?_ ?_) ?_) ?_
  · have e2 : ‖r * h ^ 3 * D ^ 3‖ = ‖r * D ^ 2‖ * ‖D‖ := by
      simp only [norm_mul, norm_pow, P.hh]
      ring
    rw [e2]
    exact le_max_left _ _
  · refine (nterm F.ρ30).trans ?_
    rw [norm_pow]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · refine (nterm F.ρ11).trans ?_
    rw [norm_mul, hDt]
    calc ‖t‖ * ‖t‖ ^ 2 = ‖t‖ ^ 3 := by ring
      _ ≤ _ := (le_max_left _ _).trans (le_max_right _ _)
  · exact P.e1.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- `E₃ = k₀₀ + t³ c(ζ) + R₃` on `R♯ = r h³D³` (the `k₀₁D` term is traded through `R♯`). -/
theorem E3_decomp : J.k00 + t ^ 3 * cv J h (zeta J r t) + R3 J t D r h e1 e3 eA eV = 0 := by
  have e := P.E3
  have hf := refine_eq F P
  have hu : J.ρ01 * J.ρ01⁻¹ = 1 := mul_inv_cancel₀ (ρ01_ne F)
  unfold J3s Vs As at e
  unfold R3 cv eps zeta Vb Jets.T3 Jets.V2 Jets.K2 Vs As
  linear_combination e - (J.k01 * J.ρ01⁻¹) * hf + (J.k01 * (D - J.D2 * t ^ 2 - J.D3 * t ^ 3)) * hu

/-! ### No place with `τ > 1/2`; the scalar pole -/

/-- **No place with `τ > 1/2`** (`‖t‖² < 1/7`), whatever the scalar: `E₂` forces
`‖rD²‖² = 1/7` (otherwise `j₀₀` or `(36/5)r²D⁴h⁴` dominates), and then `k₀₀` dominates `E₃`. -/
theorem pole_deep (hT : ‖t‖ ^ 2 < 7⁻¹) : False := by
  have hTp := t_pos F P
  have hDt := (two_balance F P).1
  have hW4 := W4_eq hDt
  have hW3 := W3_eq hDt
  have hW2 := W2_eq hDt
  set T := ‖t‖ with hTdef
  set N := ‖r * D ^ 2‖ with hNdef
  have hN1 : N < 1 := rD2_lt F P
  have hN0 : 0 ≤ N := norm_nonneg _
  have hT1 : T < 1 := P.ht
  have hT2 : T ^ 2 < 7⁻¹ := hT
  have hT3 : T ^ 3 < 7⁻¹ := by
    calc T ^ 3 = T ^ 2 * T := by ring
      _ < 7⁻¹ * 1 := lt_mul_le (pow_nonneg hTp.le 2) hTp.le hT2 hT1.le (by norm_num)
      _ = 7⁻¹ := mul_one _
  have hT4 : T ^ 4 < 7⁻¹ := by
    calc T ^ 4 = T ^ 2 * T ^ 2 := by ring
      _ < 7⁻¹ * 1 := lt_mul_le (pow_nonneg hTp.le 2) (pow_nonneg hTp.le 2) hT2
          (pow_le_one₀ hTp.le hT1.le) (by norm_num)
      _ = 7⁻¹ := mul_one _
  -- the terms of `E₂`
  have hA : ‖J.j00‖ = 7⁻¹ := F.j00
  have hB : ‖J.j10 * t + J.j20 * t ^ 2 + J.j30 * t ^ 3 + J.j01 * D + J.j11 * (t * D) + e2‖ <
      7⁻¹ := by
    refine nlt_add (nlt_add (nlt_add (nlt_add (nlt_add ?_ ?_) ?_) ?_) ?_) ?_
    · rw [norm_mul]
      calc ‖J.j10‖ * T ≤ 7⁻¹ * T := mul_le_mul_of_nonneg_right F.j10 hTp.le
        _ < 7⁻¹ * 1 := mul_lt_mul_of_pos_left hT1 (by norm_num)
        _ = 7⁻¹ := mul_one _
    · exact lt_of_le_of_lt (nterm F.j20) (by rw [norm_pow]; exact hT2)
    · refine lt_of_le_of_lt (nterm F.j30) ?_
      rw [norm_pow]
      calc T ^ 3 = T ^ 2 * T := by ring
        _ < 7⁻¹ * 1 := lt_mul_le (pow_nonneg hTp.le 2) hTp.le hT2 hT1.le (by norm_num)
        _ = 7⁻¹ := mul_one _
    · exact lt_of_le_of_lt (nterm F.j01) (by rw [hDt]; exact hT2)
    · refine lt_of_le_of_lt (nterm F.j11) ?_
      rw [norm_mul, hDt]
      calc T * T ^ 2 = T ^ 2 * T := by ring
        _ < 7⁻¹ * 1 := lt_mul_le (pow_nonneg hTp.le 2) hTp.le hT2 hT1.le (by norm_num)
        _ = 7⁻¹ := mul_one _
    · exact lt_of_le_of_lt P.e2 (by rw [hW4]; exact hT4)
  have hAs : ‖As J t eA‖ ≤ max 7⁻¹ T := by
    unfold As
    refine nle_add (nle_add (F.α00.trans (le_max_left _ _)) ?_) ?_
    · exact (nterm F.α10).trans (le_max_right _ _)
    · refine P.eA.trans ?_
      rw [hW2]
      exact (lt_of_lt_of_le hT2 (le_max_left _ _)).le
  have hC : ‖r * D ^ 2 * h ^ 2 * As J t eA‖ ≤ N * max 7⁻¹ T := by
    rw [nrD2h P.hh]
    exact mul_le_mul_of_nonneg_left hAs hN0
  have hE : ‖(36 / 5 : C7) * r ^ 2 * D ^ 4 * h ^ 4‖ = N ^ 2 := nr36 P.hh
  have hsum : J.j00 + ((J.j10 * t + J.j20 * t ^ 2 + J.j30 * t ^ 3 + J.j01 * D + J.j11 * (t * D) +
      e2) + r * D ^ 2 * h ^ 2 * As J t eA + 36 / 5 * r ^ 2 * D ^ 4 * h ^ 4) = 0 := by
    have e := P.E2
    unfold J2s at e
    linear_combination e
  rcases lt_trichotomy (N ^ 2) 7⁻¹ with hlt | heq | hgt
  · -- `j₀₀` dominates
    have hNs : N * T < 7⁻¹ := by
      have : (N * T) ^ 2 < (7⁻¹ : ℝ) ^ 2 := by
        calc (N * T) ^ 2 = N ^ 2 * T ^ 2 := by ring
          _ < 7⁻¹ * 7⁻¹ := lt_mul_le (pow_nonneg hN0 2) (pow_nonneg hTp.le 2) hlt hT2.le
              (by norm_num)
          _ = 7⁻¹ ^ 2 := by ring
      exact lt_of_pow_lt (by norm_num) (by norm_num) this
    have hCl : N * max 7⁻¹ T < 7⁻¹ := by
      rcases le_total 7⁻¹ T with h | h
      · rw [max_eq_right h]; exact hNs
      · rw [max_eq_left h]
        calc N * 7⁻¹ < 1 * 7⁻¹ := mul_lt_mul_of_pos_right hN1 (by norm_num)
          _ = 7⁻¹ := one_mul _
    have hrest : ‖(J.j10 * t + J.j20 * t ^ 2 + J.j30 * t ^ 3 + J.j01 * D + J.j11 * (t * D) +
        e2) + r * D ^ 2 * h ^ 2 * As J t eA + 36 / 5 * r ^ 2 * D ^ 4 * h ^ 4‖ < ‖J.j00‖ := by
      rw [hA]
      exact nlt_add (nlt_add hB (lt_of_le_of_lt hC hCl)) (by rw [hE]; exact hlt)
    exact add_ne_zero_of_lt hrest hsum
  · -- the balance `N² = 1/7`: then `k₀₀` dominates `E₃`
    have hsum3 : J.k00 + (J.k10 * t + J.k20 * t ^ 2 + J.k30 * t ^ 3 + J.k01 * D +
        J.k11 * (t * D) + e3 + r * D ^ 2 * h ^ 2 * Vs J t D eV +
        138 / 5 * r ^ 2 * D ^ 4 * h ^ 4 * As J t eA + 2652 / 25 * r ^ 3 * D ^ 6 * h ^ 6) = 0 := by
      have e := P.E3
      unfold J3s at e
      linear_combination e
    have hVs : ‖Vs J t D eV‖ ≤ 7⁻¹ := by
      unfold Vs
      refine nle_add (nle_add (nle_add (nle_add F.v00 ?_) ?_) ?_) ?_
      · refine (nmul_le F.v10 (le_refl ‖t‖) (by norm_num)).trans ?_
        calc 7⁻¹ * T ≤ 7⁻¹ * 1 := mul_le_mul_of_nonneg_left hT1.le (by norm_num)
          _ = 7⁻¹ := mul_one _
      · exact (nterm F.v20).trans (by rw [norm_pow]; exact hT2.le)
      · exact (nterm F.v01).trans (by rw [hDt]; exact hT2.le)
      · exact P.eV.trans (by rw [hW3]; exact hT3.le)
    have hAs1 : ‖As J t eA‖ < 1 := As_lt F P.ht P.hD P.eA
    have hrest : ‖J.k10 * t + J.k20 * t ^ 2 + J.k30 * t ^ 3 + J.k01 * D + J.k11 * (t * D) + e3 +
        r * D ^ 2 * h ^ 2 * Vs J t D eV + 138 / 5 * r ^ 2 * D ^ 4 * h ^ 4 * As J t eA +
        2652 / 25 * r ^ 3 * D ^ 6 * h ^ 6‖ < ‖J.k00‖ := by
      rw [F.k00]
      refine nlt_add (nlt_add (nlt_add (nlt_add (nlt_add (nlt_add (nlt_add (nlt_add ?_ ?_) ?_) ?_)
        ?_) ?_) ?_) ?_) ?_
      · refine lt_of_le_of_lt (nmul_le F.k10 (le_refl ‖t‖) (by norm_num)) ?_
        calc 7⁻¹ * T < 7⁻¹ * 1 := mul_lt_mul_of_pos_left hT1 (by norm_num)
          _ = 7⁻¹ := mul_one _
      · exact lt_of_le_of_lt (nterm F.k20) (by rw [norm_pow]; exact hT2)
      · exact lt_of_le_of_lt (nterm F.k30) (by rw [norm_pow]; exact hT3)
      · exact lt_of_le_of_lt (nterm F.k01) (by rw [hDt]; exact hT2)
      · refine lt_of_le_of_lt (nterm F.k11) ?_
        rw [norm_mul, hDt]
        calc T * T ^ 2 = T ^ 3 := by ring
          _ < 7⁻¹ := hT3
      · exact lt_of_le_of_lt P.e3 (by rw [hW4]; exact hT4)
      · rw [nrD2h P.hh, ← hNdef]
        calc N * ‖Vs J t D eV‖ ≤ N * 7⁻¹ := mul_le_mul_of_nonneg_left hVs hN0
          _ < 1 * 7⁻¹ := mul_lt_mul_of_pos_right hN1 (by norm_num)
          _ = 7⁻¹ := one_mul _
      · rw [nr138 P.hh, ← hNdef, heq]
        calc (7⁻¹ : ℝ) * ‖As J t eA‖ < 7⁻¹ * 1 := mul_lt_mul_of_pos_left hAs1 (by norm_num)
          _ = 7⁻¹ := mul_one _
      · rw [nr2652 P.hh, ← hNdef]
        calc N ^ 3 = N * N ^ 2 := by ring
          _ = N * 7⁻¹ := by rw [heq]
          _ < 1 * 7⁻¹ := mul_lt_mul_of_pos_right hN1 (by norm_num)
          _ = 7⁻¹ := one_mul _
    exact add_ne_zero_of_lt hrest hsum3
  · -- `(36/5) r² D⁴ h⁴` dominates
    have hN7 : 7⁻¹ < N := by
      by_contra hc
      push_neg at hc
      have h1 : N ^ 2 ≤ 7⁻¹ * 7⁻¹ := by
        rw [sq]
        exact mul_le_mul hc hc hN0 (by norm_num)
      have h2 : (7⁻¹ : ℝ) * 7⁻¹ < 7⁻¹ := by norm_num
      exact absurd hgt (not_lt.mpr (h1.trans h2.le))
    have hTN : T < N := by
      have : T ^ 2 < N ^ 2 := lt_trans hT2 hgt
      exact lt_of_pow_lt (by norm_num) hN0 this
    have hCl : N * max 7⁻¹ T < N ^ 2 := by
      have hm : max 7⁻¹ T < N := max_lt hN7 hTN
      have hNp : 0 < N := lt_trans (by norm_num) hN7
      calc N * max 7⁻¹ T < N * N := mul_lt_mul_of_pos_left hm hNp
        _ = N ^ 2 := by ring
    have hrest : ‖J.j00 + ((J.j10 * t + J.j20 * t ^ 2 + J.j30 * t ^ 3 + J.j01 * D +
        J.j11 * (t * D) + e2) + r * D ^ 2 * h ^ 2 * As J t eA)‖ <
        ‖(36 / 5 : C7) * r ^ 2 * D ^ 4 * h ^ 4‖ := by
      rw [hE]
      refine nlt_add (by rw [hA]; exact hgt) (nlt_add (lt_trans hB hgt) (lt_of_le_of_lt hC hCl))
    have hsum' : 36 / 5 * r ^ 2 * D ^ 4 * h ^ 4 + (J.j00 + ((J.j10 * t + J.j20 * t ^ 2 +
        J.j30 * t ^ 3 + J.j01 * D + J.j11 * (t * D) + e2) + r * D ^ 2 * h ^ 2 * As J t eA)) = 0 := by
      linear_combination hsum
    exact add_ne_zero_of_lt hrest hsum'

/-- **The case `τ = 1/2`** (`‖t‖² = 1/7`): then `m = 1` and `k₀₀` dominates `E₃`. -/
theorem pole_half {m : ℕ} (hm : 1 ≤ m) (hr : ‖r‖ = 7 ^ m) (hT : ‖t‖ ^ 2 = 7⁻¹) : False := by
  have hTp := t_pos F P
  have hDt := (two_balance F P).1
  have hN1 := rD2_lt F P
  have hN := norm_rD2 F P
  have hT1 : ‖t‖ < 1 := P.ht
  have hT4 : ‖t‖ ^ 4 = 7⁻¹ ^ 2 := by
    calc ‖t‖ ^ 4 = (‖t‖ ^ 2) ^ 2 := by ring
      _ = 7⁻¹ ^ 2 := by rw [hT]
  have hT3 : ‖t‖ ^ 3 < 7⁻¹ := by
    calc ‖t‖ ^ 3 = ‖t‖ ^ 2 * ‖t‖ := by ring
      _ < ‖t‖ ^ 2 * 1 := mul_lt_mul_of_pos_left hT1 (pow_pos hTp 2)
      _ = 7⁻¹ := by rw [mul_one, hT]
  -- `m = 1`
  have hm1 : m = 1 := by
    by_contra hne
    have hm2 : 2 ≤ m := by omega
    have h49 : (7 : ℝ) ^ 2 ≤ 7 ^ m := pow_le_pow_right₀ (by norm_num) hm2
    have h1 : (1 : ℝ) ≤ ‖r * D ^ 2‖ := by
      rw [hN, hr, hT4]
      calc (1 : ℝ) = 7 ^ 2 * 7⁻¹ ^ 2 := by norm_num
        _ ≤ 7 ^ m * 7⁻¹ ^ 2 := mul_le_mul_of_nonneg_right h49 (by norm_num)
    exact absurd hN1 (not_lt.mpr h1)
  subst hm1
  have hND : ‖r * D ^ 2‖ = 7⁻¹ := by
    rw [hN, hr, hT4]
    norm_num
  have hD7 : ‖D‖ = 7⁻¹ := by rw [hDt, hT]
  have hW4 : W4 t D = 7⁻¹ ^ 2 := by rw [W4_eq hDt, hT4]
  have h77 : (7⁻¹ : ℝ) ^ 2 < 7⁻¹ := by norm_num
  have hdev : ‖D - J.D2 * t ^ 2‖ < 7⁻¹ := by
    refine lt_of_le_of_lt (dev_le F P) (max_lt ?_ (max_lt hT3 ?_))
    · rw [hND, hD7]; norm_num
    · rw [hW4]; exact h77
  -- the decomposition of `E₃`
  have hsum : J.k00 + (J.k10 * t + J.K2 * t ^ 2 + J.k30 * t ^ 3 + J.k01 * (D - J.D2 * t ^ 2) +
      J.k11 * (t * D) + e3 + r * D ^ 2 * h ^ 2 * Vs J t D eV +
      138 / 5 * r ^ 2 * D ^ 4 * h ^ 4 * As J t eA + 2652 / 25 * r ^ 3 * D ^ 6 * h ^ 6) = 0 := by
    have e := P.E3
    unfold J3s at e
    unfold Jets.K2
    linear_combination e
  have hVs : ‖Vs J t D eV‖ ≤ 7⁻¹ := by
    unfold Vs
    refine nle_add (nle_add (nle_add (nle_add F.v00 ?_) ?_) ?_) ?_
    · refine (nmul_le F.v10 (le_refl ‖t‖) (by norm_num)).trans ?_
      calc 7⁻¹ * ‖t‖ ≤ 7⁻¹ * 1 := mul_le_mul_of_nonneg_left hT1.le (by norm_num)
        _ = 7⁻¹ := mul_one _
    · exact (nterm F.v20).trans (by rw [norm_pow]; exact hT.le)
    · exact (nterm F.v01).trans hD7.le
    · exact P.eV.trans (by rw [W3_eq hDt]; exact hT3.le)
  have hAs : ‖As J t eA‖ ≤ 1 := (As_lt F P.ht P.hD P.eA).le
  have hrest : ‖J.k10 * t + J.K2 * t ^ 2 + J.k30 * t ^ 3 + J.k01 * (D - J.D2 * t ^ 2) +
      J.k11 * (t * D) + e3 + r * D ^ 2 * h ^ 2 * Vs J t D eV +
      138 / 5 * r ^ 2 * D ^ 4 * h ^ 4 * As J t eA + 2652 / 25 * r ^ 3 * D ^ 6 * h ^ 6‖ <
      ‖J.k00‖ := by
    rw [F.k00]
    refine nlt_add (nlt_add (nlt_add (nlt_add (nlt_add (nlt_add (nlt_add (nlt_add ?_ ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_
    · refine lt_of_le_of_lt (nmul_le F.k10 (le_refl ‖t‖) (by norm_num)) ?_
      calc 7⁻¹ * ‖t‖ < 7⁻¹ * 1 := mul_lt_mul_of_pos_left hT1 (by norm_num)
        _ = 7⁻¹ := mul_one _
    · refine lt_of_le_of_lt (nmul_le F.K2 (le_refl ‖t ^ 2‖) (by norm_num)) ?_
      rw [norm_pow, hT]
      norm_num
    · exact lt_of_le_of_lt (nterm F.k30) (by rw [norm_pow]; exact hT3)
    · exact lt_of_le_of_lt (nterm F.k01) hdev
    · refine lt_of_le_of_lt (nterm F.k11) ?_
      rw [norm_mul, hDt]
      calc ‖t‖ * ‖t‖ ^ 2 = ‖t‖ ^ 3 := by ring
        _ < 7⁻¹ := hT3
    · exact lt_of_le_of_lt P.e3 (by rw [hW4]; exact h77)
    · rw [nrD2h P.hh, hND]
      calc 7⁻¹ * ‖Vs J t D eV‖ ≤ 7⁻¹ * 7⁻¹ := mul_le_mul_of_nonneg_left hVs (by norm_num)
        _ < 7⁻¹ := by norm_num
    · rw [nr138 P.hh, hND]
      calc (7⁻¹ : ℝ) ^ 2 * ‖As J t eA‖ ≤ 7⁻¹ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hAs (by norm_num)
        _ < 7⁻¹ := by norm_num
    · rw [nr2652 P.hh, hND]
      norm_num
  exact add_ne_zero_of_lt hrest hsum

section Main

/-! ### The case `τ = 1/3` of the scalar pole -/

variable (hT : ‖t‖ ^ 3 = 7⁻¹) (hr : ‖r‖ = 7)

include hT hr

theorem zeta_norm : ‖zeta J r t‖ = 1 := by
  unfold zeta
  rw [norm_mul, norm_mul, norm_pow, norm_pow, hr, nD2 F, hT]
  norm_num

/-- `ε₁ = rD² − ζt` is smaller than `t`. -/
theorem eps_lt : ‖eps J r t D‖ < ‖t‖ := by
  have hTp := t_pos F P
  obtain ⟨hDt, hdev⟩ := two_balance F P
  have e : eps J r t D = r * ((D - J.D2 * t ^ 2) * (D + J.D2 * t ^ 2)) := by
    unfold eps zeta
    ring
  have hplus : ‖D + J.D2 * t ^ 2‖ ≤ ‖t‖ ^ 2 :=
    nle_add hDt.le (le_of_eq (by rw [norm_mul, nD2 F, one_mul, norm_pow]))
  rw [e, norm_mul, norm_mul, hr]
  have hT4 : 7 * ‖t‖ ^ 4 = ‖t‖ := by
    calc 7 * ‖t‖ ^ 4 = 7 * ‖t‖ ^ 3 * ‖t‖ := by ring
      _ = ‖t‖ := by rw [hT, mul_inv_cancel₀ (by norm_num : (7 : ℝ) ≠ 0), one_mul]
  calc 7 * (‖D - J.D2 * t ^ 2‖ * ‖D + J.D2 * t ^ 2‖) < 7 * (‖t‖ ^ 2 * ‖t‖ ^ 2) := by
        refine mul_lt_mul_of_pos_left ?_ (by norm_num)
        exact lt_mul_le (norm_nonneg _) (norm_nonneg _) hdev hplus (pow_pos hTp 2)
    _ = 7 * ‖t‖ ^ 4 := by ring
    _ = ‖t‖ := hT4

/-- `‖A♯‖ ≤ ‖t‖`. -/
theorem As_le : ‖As J t eA‖ ≤ ‖t‖ := by
  have hTp := t_pos F P
  have hDt := (two_balance F P).1
  have hT1 : ‖t‖ < 1 := P.ht
  have h7 : (7⁻¹ : ℝ) ≤ ‖t‖ := by
    rw [← hT]
    calc ‖t‖ ^ 3 = ‖t‖ * ‖t‖ ^ 2 := by ring
      _ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hTp.le hT1.le) hTp.le
      _ = ‖t‖ := mul_one _
  unfold As
  refine nle_add (nle_add (F.α00.trans h7) (nterm F.α10)) (P.eA.trans ?_)
  rw [W2_eq hDt]
  calc ‖t‖ ^ 2 = ‖t‖ * ‖t‖ := by ring
    _ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right hT1.le hTp.le
    _ = ‖t‖ := one_mul _

/-- `‖α₀₀ + e_A‖ ≤ ‖t‖²`. -/
theorem A0_le : ‖J.α00 + eA‖ ≤ ‖t‖ ^ 2 := by
  have hTp := t_pos F P
  have hDt := (two_balance F P).1
  have hT32 : ‖t‖ ^ 3 < ‖t‖ ^ 2 := pow_lt_pow_right_of_lt_one₀ hTp P.ht (by norm_num)
  exact nle_add (F.α00.trans (by rw [← hT]; exact hT32.le)) (P.eA.trans (le_of_eq (W2_eq hDt)))

/-- `‖V♯‖ ≤ ‖t‖²`. -/
theorem Vs_le : ‖Vs J t D eV‖ ≤ ‖t‖ ^ 2 := by
  have hTp := t_pos F P
  have hDt := (two_balance F P).1
  have hT1 : ‖t‖ < 1 := P.ht
  have hT32 : ‖t‖ ^ 3 < ‖t‖ ^ 2 := pow_lt_pow_right_of_lt_one₀ hTp hT1 (by norm_num)
  have hT42 : ‖t‖ ^ 4 < ‖t‖ ^ 2 := pow_lt_pow_right_of_lt_one₀ hTp hT1 (by norm_num)
  unfold Vs
  refine nle_add (nle_add (nle_add (nle_add ?_ ?_) ?_) ?_) ?_
  · exact F.v00.trans (by rw [← hT]; exact hT32.le)
  · refine (nmul_le F.v10 (le_refl ‖t‖) (by norm_num)).trans ?_
    rw [← hT]
    calc ‖t‖ ^ 3 * ‖t‖ = ‖t‖ ^ 4 := by ring
      _ ≤ ‖t‖ ^ 2 := hT42.le
  · exact (nterm F.v20).trans (le_of_eq (norm_pow t 2))
  · exact (nterm F.v01).trans hDt.le
  · exact P.eV.trans (by rw [W3_eq hDt]; exact hT32.le)

/-- `‖V_b‖ < ‖t‖²`. -/
theorem Vb_lt : ‖Vb J t D eV‖ < ‖t‖ ^ 2 := by
  have hTp := t_pos F P
  obtain ⟨hDt, hdev⟩ := two_balance F P
  have hT1 : ‖t‖ < 1 := P.ht
  have hT32 : ‖t‖ ^ 3 < ‖t‖ ^ 2 := pow_lt_pow_right_of_lt_one₀ hTp hT1 (by norm_num)
  have hT42 : ‖t‖ ^ 4 < ‖t‖ ^ 2 := pow_lt_pow_right_of_lt_one₀ hTp hT1 (by norm_num)
  unfold Vb
  refine nlt_add (nlt_add (nlt_add ?_ ?_) ?_) ?_
  · exact lt_of_le_of_lt F.v00 (by rw [← hT]; exact hT32)
  · refine lt_of_le_of_lt (nmul_le F.v10 (le_refl ‖t‖) (by norm_num)) ?_
    rw [← hT]
    calc ‖t‖ ^ 3 * ‖t‖ = ‖t‖ ^ 4 := by ring
      _ < ‖t‖ ^ 2 := hT42
  · exact lt_of_le_of_lt (nterm F.v01) hdev
  · exact lt_of_le_of_lt P.eV (by rw [W3_eq hDt]; exact hT32)

/-- `‖2ζtε₁ + ε₁²‖ < ‖t‖²`. -/
theorem cross_lt : ‖2 * zeta J r t * t * eps J r t D + eps J r t D ^ 2‖ < ‖t‖ ^ 2 := by
  have hTp := t_pos F P
  have hz := zeta_norm F P hT hr
  have hε := eps_lt F P hT hr
  refine nlt_add ?_ ?_
  · have e2 : ‖2 * zeta J r t * t * eps J r t D‖ = ‖(2 : C7)‖ * (‖t‖ * ‖eps J r t D‖) := by
      simp only [norm_mul, hz]
      ring
    rw [e2]
    calc ‖(2 : C7)‖ * (‖t‖ * ‖eps J r t D‖) ≤ 1 * (‖t‖ * ‖eps J r t D‖) :=
          mul_le_mul_of_nonneg_right nle2 (mul_nonneg hTp.le (norm_nonneg _))
      _ < 1 * (‖t‖ * ‖t‖) := by
          refine mul_lt_mul_of_pos_left ?_ (by norm_num)
          exact mul_lt_mul_of_pos_left hε hTp
      _ = ‖t‖ ^ 2 := by ring
  · rw [norm_pow]
    exact pow_lt_pow_left₀ hε (norm_nonneg _) (by norm_num)

/-- `‖R₂‖ < ‖t‖²`. -/
theorem R2_lt : ‖R2 J t D r h e2 eA‖ < ‖t‖ ^ 2 := by
  have hTp := t_pos F P
  obtain ⟨hDt, hdev⟩ := two_balance F P
  have hz := zeta_norm F P hT hr
  have hε := eps_lt F P hT hr
  have hAs := As_le F P hT hr
  have hA0 := A0_le F P hT hr
  have hcr := cross_lt F P hT hr
  have hT1 : ‖t‖ < 1 := P.ht
  have hT32 : ‖t‖ ^ 3 < ‖t‖ ^ 2 := pow_lt_pow_right_of_lt_one₀ hTp hT1 (by norm_num)
  have hT42 : ‖t‖ ^ 4 < ‖t‖ ^ 2 := pow_lt_pow_right_of_lt_one₀ hTp hT1 (by norm_num)
  unfold R2
  refine nlt_add (nlt_add ?_ ?_) ?_
  · refine nlt_add (nlt_add (nlt_add (nlt_add (nlt_add ?_ ?_) ?_) ?_) ?_) ?_
    · rw [F.j00, ← hT]; exact hT32
    · refine lt_of_le_of_lt (nmul_le F.j10 (le_refl ‖t‖) (by norm_num)) ?_
      rw [← hT]
      calc ‖t‖ ^ 3 * ‖t‖ = ‖t‖ ^ 4 := by ring
        _ < ‖t‖ ^ 2 := hT42
    · exact lt_of_le_of_lt (nterm F.j30) (by rw [norm_pow]; exact hT32)
    · exact lt_of_le_of_lt (nterm F.j01) hdev
    · refine lt_of_le_of_lt (nterm F.j11) ?_
      rw [norm_mul, hDt]
      calc ‖t‖ * ‖t‖ ^ 2 = ‖t‖ ^ 3 := by ring
        _ < ‖t‖ ^ 2 := hT32
    · exact lt_of_le_of_lt P.e2 (by rw [W4_eq hDt]; exact hT42)
  · refine nlt_add ?_ ?_
    · have e : ‖zeta J r t * h ^ 2 * t * (J.α00 + eA)‖ = ‖t‖ * ‖J.α00 + eA‖ := by
        simp only [norm_mul, norm_pow, hz, P.hh]
        ring
      rw [e]
      calc ‖t‖ * ‖J.α00 + eA‖ ≤ ‖t‖ * ‖t‖ ^ 2 := mul_le_mul_of_nonneg_left hA0 hTp.le
        _ = ‖t‖ ^ 3 := by ring
        _ < ‖t‖ ^ 2 := hT32
    · have e : ‖eps J r t D * h ^ 2 * As J t eA‖ = ‖eps J r t D‖ * ‖As J t eA‖ := by
        simp only [norm_mul, norm_pow, P.hh]
        ring
      rw [e]
      calc ‖eps J r t D‖ * ‖As J t eA‖ < ‖t‖ * ‖t‖ :=
            lt_mul_le (norm_nonneg _) (norm_nonneg _) hε hAs hTp
        _ = ‖t‖ ^ 2 := by ring
  · rw [ncu n36 P.hh]
    exact hcr

/-- `‖R₃‖ < ‖t‖³`. -/
theorem R3_lt : ‖R3 J t D r h e1 e3 eA eV‖ < ‖t‖ ^ 3 := by
  have hTp := t_pos F P
  obtain ⟨hDt, hdev⟩ := two_balance F P
  have hz := zeta_norm F P hT hr
  have hε := eps_lt F P hT hr
  have hAs := As_le F P hT hr
  have hA0 := A0_le F P hT hr
  have hVs := Vs_le F P hT hr
  have hVb := Vb_lt F P hT hr
  have hcr := cross_lt F P hT hr
  have hT1 : ‖t‖ < 1 := P.ht
  have hT43 : ‖t‖ ^ 4 < ‖t‖ ^ 3 := pow_lt_pow_right_of_lt_one₀ hTp hT1 (by norm_num)
  have hnu : ‖J.ρ01⁻¹‖ = 1 := by rw [norm_inv, F.ρ01, inv_one]
  have hku : ‖J.k01 * J.ρ01⁻¹‖ ≤ 1 := by
    rw [norm_mul, hnu, mul_one]
    exact F.k01
  have htd : ‖t * (D - J.D2 * t ^ 2)‖ < ‖t‖ ^ 3 := by
    rw [norm_mul]
    calc ‖t‖ * ‖D - J.D2 * t ^ 2‖ < ‖t‖ * ‖t‖ ^ 2 := mul_lt_mul_of_pos_left hdev hTp
      _ = ‖t‖ ^ 3 := by ring
  have hW4 : W4 t D < ‖t‖ ^ 3 := by rw [W4_eq hDt]; exact hT43
  unfold R3
  refine nlt_add (nlt_add (nlt_add (nlt_sub (nlt_add ?_ ?_) ?_) ?_) ?_) ?_
  · -- `k₁₀t + K₂t² + k₁₁t(D − D₂t²) + e₃`
    refine nlt_add (nlt_add (nlt_add ?_ ?_) (lt_of_le_of_lt (nterm F.k11) htd))
      (lt_of_le_of_lt P.e3 hW4)
    · refine lt_of_le_of_lt (nmul_le F.k10 (le_refl ‖t‖) (by norm_num)) ?_
      rw [← hT]
      calc ‖t‖ ^ 3 * ‖t‖ = ‖t‖ ^ 4 := by ring
        _ < ‖t‖ ^ 3 := hT43
    · refine lt_of_le_of_lt (nmul_le F.K2 (le_refl ‖t ^ 2‖) (by norm_num)) ?_
      rw [← hT, norm_pow]
      calc ‖t‖ ^ 3 * ‖t‖ ^ 2 < ‖t‖ ^ 3 * 1 :=
            mul_lt_mul_of_pos_left (pow_lt_one₀ hTp.le hT1 (by norm_num)) (pow_pos hTp 3)
        _ = ‖t‖ ^ 3 := mul_one _
  · -- `k₀₁ρ₀₁⁻¹ h³ (ζt(D − D₂t²) + ε₁D)`
    refine lt_of_le_of_lt (nterm hku) ?_
    rw [nhx F P]
    refine nlt_add ?_ ?_
    · have e : ‖zeta J r t * t * (D - J.D2 * t ^ 2)‖ = ‖t * (D - J.D2 * t ^ 2)‖ := by
        rw [mul_assoc, norm_mul, hz, one_mul]
      rw [e]
      exact htd
    · rw [norm_mul, hDt]
      calc ‖eps J r t D‖ * ‖t‖ ^ 2 < ‖t‖ * ‖t‖ ^ 2 := mul_lt_mul_of_pos_right hε (pow_pos hTp 2)
        _ = ‖t‖ ^ 3 := by ring
  · -- `k₀₁ρ₀₁⁻¹ (ρ₁₁t(D − D₂t²) + e₁)`
    exact lt_of_le_of_lt (nterm hku)
      (nlt_add (lt_of_le_of_lt (nterm F.ρ11) htd) (lt_of_le_of_lt P.e1 hW4))
  · -- `ζh²t V_b + ε₁h² V♯`
    refine nlt_add ?_ ?_
    · have e : ‖zeta J r t * h ^ 2 * t * Vb J t D eV‖ = ‖t‖ * ‖Vb J t D eV‖ := by
        simp only [norm_mul, norm_pow, hz, P.hh]
        ring
      rw [e]
      calc ‖t‖ * ‖Vb J t D eV‖ < ‖t‖ * ‖t‖ ^ 2 := mul_lt_mul_of_pos_left hVb hTp
        _ = ‖t‖ ^ 3 := by ring
    · have e : ‖eps J r t D * h ^ 2 * Vs J t D eV‖ = ‖eps J r t D‖ * ‖Vs J t D eV‖ := by
        simp only [norm_mul, norm_pow, P.hh]
        ring
      rw [e]
      calc ‖eps J r t D‖ * ‖Vs J t D eV‖ < ‖t‖ * ‖t‖ ^ 2 :=
            lt_mul_le (norm_nonneg _) (norm_nonneg _) hε hVs (pow_pos hTp 2)
        _ = ‖t‖ ^ 3 := by ring
  · -- `(138/5) h⁴ (ζ²t²(α₀₀ + e_A) + (2ζtε₁ + ε₁²) A♯)`
    rw [ncu n138 P.hh]
    refine nlt_add ?_ ?_
    · have e : ‖zeta J r t ^ 2 * t ^ 2 * (J.α00 + eA)‖ = ‖t‖ ^ 2 * ‖J.α00 + eA‖ := by
        simp only [norm_mul, norm_pow, hz]
        ring
      rw [e]
      calc ‖t‖ ^ 2 * ‖J.α00 + eA‖ ≤ ‖t‖ ^ 2 * ‖t‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hA0 (pow_nonneg hTp.le 2)
        _ = ‖t‖ ^ 4 := by ring
        _ < ‖t‖ ^ 3 := hT43
    · rw [norm_mul]
      calc ‖2 * zeta J r t * t * eps J r t D + eps J r t D ^ 2‖ * ‖As J t eA‖ <
            ‖t‖ ^ 2 * ‖t‖ := lt_mul_le (norm_nonneg _) (norm_nonneg _) hcr hAs hTp
        _ = ‖t‖ ^ 3 := by ring
  · -- `(2652/25) h⁶ (3ζ²t²ε₁ + 3ζtε₁² + ε₁³)`
    rw [ncu n2652 P.hh]
    have hε2 : ‖eps J r t D‖ ^ 2 < ‖t‖ ^ 2 := pow_lt_pow_left₀ hε (norm_nonneg _) (by norm_num)
    refine nlt_add (nlt_add ?_ ?_) ?_
    · have e : ‖3 * zeta J r t ^ 2 * t ^ 2 * eps J r t D‖ =
          ‖(3 : C7)‖ * (‖t‖ ^ 2 * ‖eps J r t D‖) := by
        simp only [norm_mul, norm_pow, hz]
        ring
      rw [e]
      calc ‖(3 : C7)‖ * (‖t‖ ^ 2 * ‖eps J r t D‖) ≤ 1 * (‖t‖ ^ 2 * ‖eps J r t D‖) :=
            mul_le_mul_of_nonneg_right nle3 (mul_nonneg (pow_nonneg hTp.le 2) (norm_nonneg _))
        _ < 1 * (‖t‖ ^ 2 * ‖t‖) := by
            refine mul_lt_mul_of_pos_left ?_ (by norm_num)
            exact mul_lt_mul_of_pos_left hε (pow_pos hTp 2)
        _ = ‖t‖ ^ 3 := by ring
    · have e : ‖3 * zeta J r t * t * eps J r t D ^ 2‖ =
          ‖(3 : C7)‖ * (‖t‖ * ‖eps J r t D‖ ^ 2) := by
        simp only [norm_mul, norm_pow, hz]
        ring
      rw [e]
      calc ‖(3 : C7)‖ * (‖t‖ * ‖eps J r t D‖ ^ 2) ≤ 1 * (‖t‖ * ‖eps J r t D‖ ^ 2) :=
            mul_le_mul_of_nonneg_right nle3 (mul_nonneg hTp.le (pow_nonneg (norm_nonneg _) 2))
        _ < 1 * (‖t‖ * ‖t‖ ^ 2) := by
            refine mul_lt_mul_of_pos_left ?_ (by norm_num)
            exact mul_lt_mul_of_pos_left hε2 hTp
        _ = ‖t‖ ^ 3 := by ring
    · rw [norm_pow]
      exact pow_lt_pow_left₀ hε (norm_nonneg _) (by norm_num)

/-- **`E₂` at the centre** (Proposition 14.8): `‖Q(ζ)‖ < 1`. -/
theorem E2_main : ‖Qv J h (zeta J r t)‖ < 1 := by
  have hTp := t_pos F P
  have hR := R2_lt F P hT hr
  have hE : t ^ 2 * Qv J h (zeta J r t) = -R2 J t D r h e2 eA := by
    have e := P.E2
    rw [E2_split] at e
    linear_combination e
  have hn : ‖t‖ ^ 2 * ‖Qv J h (zeta J r t)‖ = ‖R2 J t D r h e2 eA‖ := by
    rw [← norm_neg (R2 J t D r h e2 eA), ← hE, norm_mul, norm_pow]
  by_contra hc
  push_neg at hc
  have h1 : ‖t‖ ^ 2 * 1 ≤ ‖t‖ ^ 2 * ‖Qv J h (zeta J r t)‖ :=
    mul_le_mul_of_nonneg_left hc (pow_nonneg hTp.le 2)
  rw [mul_one, hn] at h1
  exact absurd hR (not_lt.mpr h1)

/-- **`E₃` at the centre** (Proposition 14.8): `‖k₀₀ r D₂² + ζ c(ζ)‖ < 1`. -/
theorem E3_main : ‖J.k00 * r * J.D2 ^ 2 + zeta J r t * cv J h (zeta J r t)‖ < 1 := by
  have hR := R3_lt F P hT hr
  have hd := E3_decomp F P
  have ez : zeta J r t = r * J.D2 ^ 2 * t ^ 3 := rfl
  have hkey : J.k00 * r * J.D2 ^ 2 + zeta J r t * cv J h (zeta J r t) =
      -(r * J.D2 ^ 2) * R3 J t D r h e1 e3 eA eV := by
    linear_combination (r * J.D2 ^ 2) * hd + cv J h (zeta J r t) * ez
  rw [hkey, norm_mul, norm_neg, norm_mul, norm_pow, hr, nD2 F, one_pow, mul_one]
  calc 7 * ‖R3 J t D r h e1 e3 eA eV‖ < 7 * ‖t‖ ^ 3 := mul_lt_mul_of_pos_left hR (by norm_num)
    _ = 1 := by rw [hT]; norm_num

end Main

/-- **Proposition 14.8.** At a scalar pole (`‖r‖ = 7^m`, `m ≥ 1`) at which `‖t‖³ = 1/7`
(an Eisenstein centre) or `‖t‖² ≤ 1/7` (a non-Eisenstein centre): `τ = 1/3`, `m = 1`, `ζ` is a
unit, `Q(ζ) ≡ 0` and `k₀₀rD₂² + ζc(ζ) ≡ 0`. (No integrality of `τ` is needed.) -/
theorem pole {m : ℕ} (hm : 1 ≤ m) (hr : ‖r‖ = 7 ^ m) (hτ : ‖t‖ ^ 3 = 7⁻¹ ∨ ‖t‖ ^ 2 ≤ 7⁻¹) :
    ‖t‖ ^ 3 = 7⁻¹ ∧ m = 1 ∧ ‖zeta J r t‖ = 1 ∧ ‖Qv J h (zeta J r t)‖ < 1 ∧
      ‖J.k00 * r * J.D2 ^ 2 + zeta J r t * cv J h (zeta J r t)‖ < 1 := by
  have hTp := t_pos F P
  have hT0 : 0 ≤ ‖t‖ := hTp.le
  have hT1 : ‖t‖ < 1 := P.ht
  rcases hτ with hT3 | hT2
  · -- `τ = 1/3`
    have hm1 : m = 1 := by
      by_contra hne
      have hm2 : 2 ≤ m := by omega
      have hN := rD2_lt F P
      rw [norm_rD2 F P, hr] at hN
      have h49 : (7 : ℝ) ^ 2 ≤ 7 ^ m := pow_le_pow_right₀ (by norm_num) hm2
      have hT7 : (7⁻¹ : ℝ) ≤ ‖t‖ := by
        rw [← hT3]
        calc ‖t‖ ^ 3 = ‖t‖ * ‖t‖ ^ 2 := by ring
          _ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hT0 hT1.le) hT0
          _ = ‖t‖ := mul_one _
      have h4 : ‖t‖ ^ 4 = 7⁻¹ * ‖t‖ := by
        rw [← hT3]
        ring
      have h1 : (1 : ℝ) ≤ 7 ^ m * ‖t‖ ^ 4 := by
        rw [h4]
        calc (1 : ℝ) = 7 ^ 2 * (7⁻¹ * 7⁻¹) := by norm_num
          _ ≤ 7 ^ m * (7⁻¹ * ‖t‖) :=
            mul_le_mul h49 (mul_le_mul_of_nonneg_left hT7 (by norm_num)) (by norm_num)
              (by positivity)
      exact absurd hN (not_lt.mpr h1)
    subst hm1
    have hr1 : ‖r‖ = 7 := by rw [hr, pow_one]
    exact ⟨hT3, rfl, zeta_norm F P hT3 hr1, E2_main F P hT3 hr1, E3_main F P hT3 hr1⟩
  · -- `τ ≥ 1/2` is impossible
    exfalso
    rcases lt_or_eq_of_le hT2 with hlt | heq
    · exact pole_deep F P hlt
    · exact pole_half F P hm hr heq

/-! ### An integral scalar -/

/-- For an integral scalar, `‖D − D₂t²‖ ≤ ‖t‖³`. -/
theorem dev_int (hr : ‖r‖ ≤ 1) : ‖D - J.D2 * t ^ 2‖ ≤ ‖t‖ ^ 3 := by
  have hTp := t_pos F P
  have hDt := (two_balance F P).1
  have hT1 : ‖t‖ < 1 := P.ht
  have hT43 : ‖t‖ ^ 4 < ‖t‖ ^ 3 := pow_lt_pow_right_of_lt_one₀ hTp hT1 (by norm_num)
  have hT63 : ‖t‖ ^ 6 < ‖t‖ ^ 3 := pow_lt_pow_right_of_lt_one₀ hTp hT1 (by norm_num)
  refine (dev_le F P).trans (max_le ?_ (max_le le_rfl ?_))
  · rw [norm_rD2 F P, hDt]
    calc ‖r‖ * ‖t‖ ^ 4 * ‖t‖ ^ 2 ≤ 1 * ‖t‖ ^ 4 * ‖t‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (pow_nonneg hTp.le 4))
            (pow_nonneg hTp.le 2)
      _ = ‖t‖ ^ 6 := by ring
      _ ≤ ‖t‖ ^ 3 := hT63.le
  · rw [W4_eq hDt]
    exact hT43.le

/-- For an integral scalar, `‖D − D₂t² − D₃t³‖ ≤ ‖t‖⁴`. -/
theorem del_int (hr : ‖r‖ ≤ 1) : ‖D - J.D2 * t ^ 2 - J.D3 * t ^ 3‖ ≤ ‖t‖ ^ 4 := by
  have hTp := t_pos F P
  have hDt := (two_balance F P).1
  have hT1 : ‖t‖ < 1 := P.ht
  have hT64 : ‖t‖ ^ 6 < ‖t‖ ^ 4 := pow_lt_pow_right_of_lt_one₀ hTp hT1 (by norm_num)
  have hd := dev_int F P hr
  have e := congrArg (fun z : C7 => ‖z‖) (refine_eq F P)
  simp only [norm_mul, F.ρ01, one_mul] at e
  rw [e]
  refine nle_sub (nle_sub ?_ ?_) (P.e1.trans (le_of_eq (W4_eq hDt)))
  · have e2 : ‖r * h ^ 3 * D ^ 3‖ = ‖r‖ * ‖t‖ ^ 6 := by
      simp only [norm_mul, norm_pow, P.hh, hDt]
      ring
    rw [e2]
    calc ‖r‖ * ‖t‖ ^ 6 ≤ 1 * ‖t‖ ^ 6 := mul_le_mul_of_nonneg_right hr (pow_nonneg hTp.le 6)
      _ = ‖t‖ ^ 6 := one_mul _
      _ ≤ ‖t‖ ^ 4 := hT64.le
  · refine (nterm F.ρ11).trans ?_
    rw [norm_mul]
    calc ‖t‖ * ‖D - J.D2 * t ^ 2‖ ≤ ‖t‖ * ‖t‖ ^ 3 := mul_le_mul_of_nonneg_left hd hTp.le
      _ = ‖t‖ ^ 4 := by ring

/-- For an integral scalar, `‖B₂‖ ≤ ‖t‖⁴`. -/
theorem B2_le (hr : ‖r‖ ≤ 1) : ‖B2 J t D r h e2 eA‖ ≤ ‖t‖ ^ 4 := by
  have hTp := t_pos F P
  have hDt := (two_balance F P).1
  have hT0 : 0 ≤ ‖t‖ := hTp.le
  have hT1 : ‖t‖ < 1 := P.ht
  have hd := dev_int F P hr
  have hδ := del_int F P hr
  have hN : ‖r * D ^ 2‖ ≤ ‖t‖ ^ 4 := by
    rw [norm_rD2 F P]
    calc ‖r‖ * ‖t‖ ^ 4 ≤ 1 * ‖t‖ ^ 4 := mul_le_mul_of_nonneg_right hr (pow_nonneg hT0 4)
      _ = ‖t‖ ^ 4 := one_mul _
  have hN1 : ‖r * D ^ 2‖ ≤ 1 := hN.trans (pow_le_one₀ hT0 hT1.le)
  have hAs : ‖As J t eA‖ ≤ 1 := (As_lt F P.ht P.hD P.eA).le
  unfold B2
  refine nle_add (nle_add (nle_add (nle_add ?_ ?_) ?_) ?_) ?_
  · exact (nterm F.j01).trans hδ
  · refine (nterm F.j11).trans ?_
    rw [norm_mul]
    calc ‖t‖ * ‖D - J.D2 * t ^ 2‖ ≤ ‖t‖ * ‖t‖ ^ 3 := mul_le_mul_of_nonneg_left hd hT0
      _ = ‖t‖ ^ 4 := by ring
  · exact P.e2.trans (le_of_eq (W4_eq hDt))
  · rw [nrD2h P.hh]
    calc ‖r * D ^ 2‖ * ‖As J t eA‖ ≤ ‖t‖ ^ 4 * 1 :=
          mul_le_mul hN hAs (norm_nonneg _) (pow_nonneg hT0 4)
      _ = ‖t‖ ^ 4 := mul_one _
  · rw [nr36 P.hh]
    calc ‖r * D ^ 2‖ ^ 2 = ‖r * D ^ 2‖ * ‖r * D ^ 2‖ := sq _
      _ ≤ ‖t‖ ^ 4 * 1 := mul_le_mul hN hN1 (norm_nonneg _) (pow_nonneg hT0 4)
      _ = ‖t‖ ^ 4 := mul_one _

/-- For an integral scalar, `‖B₃‖ ≤ ‖t‖⁴`. -/
theorem B3_le (hr : ‖r‖ ≤ 1) : ‖B3 J t D r h e3 eA eV‖ ≤ ‖t‖ ^ 4 := by
  have hTp := t_pos F P
  have hDt := (two_balance F P).1
  have hT0 : 0 ≤ ‖t‖ := hTp.le
  have hT1 : ‖t‖ < 1 := P.ht
  have hd := dev_int F P hr
  have hδ := del_int F P hr
  have hN : ‖r * D ^ 2‖ ≤ ‖t‖ ^ 4 := by
    rw [norm_rD2 F P]
    calc ‖r‖ * ‖t‖ ^ 4 ≤ 1 * ‖t‖ ^ 4 := mul_le_mul_of_nonneg_right hr (pow_nonneg hT0 4)
      _ = ‖t‖ ^ 4 := one_mul _
  have hN1 : ‖r * D ^ 2‖ ≤ 1 := hN.trans (pow_le_one₀ hT0 hT1.le)
  have hAs : ‖As J t eA‖ ≤ 1 := (As_lt F P.ht P.hD P.eA).le
  have hVs : ‖Vs J t D eV‖ ≤ 1 := (Vs_lt F P.ht P.hD P.eV).le
  unfold B3
  refine nle_add (nle_add (nle_add (nle_add (nle_add ?_ ?_) ?_) ?_) ?_) ?_
  · exact (nterm F.k01).trans hδ
  · refine (nterm F.k11).trans ?_
    rw [norm_mul]
    calc ‖t‖ * ‖D - J.D2 * t ^ 2‖ ≤ ‖t‖ * ‖t‖ ^ 3 := mul_le_mul_of_nonneg_left hd hT0
      _ = ‖t‖ ^ 4 := by ring
  · exact P.e3.trans (le_of_eq (W4_eq hDt))
  · rw [nrD2h P.hh]
    calc ‖r * D ^ 2‖ * ‖Vs J t D eV‖ ≤ ‖t‖ ^ 4 * 1 :=
          mul_le_mul hN hVs (norm_nonneg _) (pow_nonneg hT0 4)
      _ = ‖t‖ ^ 4 := mul_one _
  · rw [nr138 P.hh]
    calc ‖r * D ^ 2‖ ^ 2 * ‖As J t eA‖ ≤ ‖r * D ^ 2‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hAs (pow_nonneg (norm_nonneg _) 2)
      _ = ‖r * D ^ 2‖ * ‖r * D ^ 2‖ := by ring
      _ ≤ ‖t‖ ^ 4 * 1 := mul_le_mul hN hN1 (norm_nonneg _) (pow_nonneg hT0 4)
      _ = ‖t‖ ^ 4 := mul_one _
  · rw [nr2652 P.hh]
    calc ‖r * D ^ 2‖ ^ 3 = ‖r * D ^ 2‖ * ‖r * D ^ 2‖ ^ 2 := by ring
      _ ≤ ‖t‖ ^ 4 * 1 :=
          mul_le_mul hN (pow_le_one₀ (norm_nonneg _) hN1) (pow_nonneg (norm_nonneg _) 2)
            (pow_nonneg hT0 4)
      _ = ‖t‖ ^ 4 := mul_one _

/-- **Proposition 14.7** (in jet form). For an integral scalar (`‖r‖ ≤ 1`) with `‖t‖³ ≤ 1/7`,
and `H₂` integral in the sense that `‖H₂‖ < 1` forces `‖H₂‖ ≤ 1/7`: `τ = 1/3`, `H₂ ≡ 0`, `H₃` and
`T₃` are units, and `A₂T₃ ≡ A₃H₃` (`j₀₀ = 7A₂`, `k₀₀ = 7A₃`). -/
theorem integral (hr : ‖r‖ ≤ 1) (ht3 : ‖t‖ ^ 3 ≤ 7⁻¹) (hH2 : ‖J.H2‖ < 1 → ‖J.H2‖ ≤ 7⁻¹) :
    ‖t‖ ^ 3 = 7⁻¹ ∧ ‖J.H2‖ ≤ 7⁻¹ ∧ ‖J.H3‖ = 1 ∧ ‖J.T3‖ = 1 ∧
      ‖J.j00 * J.T3 - J.k00 * J.H3‖ < 7⁻¹ := by
  have hTp := t_pos F P
  have hT0 : 0 ≤ ‖t‖ := hTp.le
  have hT1 : ‖t‖ < 1 := P.ht
  have hT43 : ‖t‖ ^ 4 < ‖t‖ ^ 3 := pow_lt_pow_right_of_lt_one₀ hTp hT1 (by norm_num)
  have hT32 : ‖t‖ ^ 3 < ‖t‖ ^ 2 := pow_lt_pow_right_of_lt_one₀ hTp hT1 (by norm_num)
  have hT42 : ‖t‖ ^ 4 < ‖t‖ ^ 2 := pow_lt_pow_right_of_lt_one₀ hTp hT1 (by norm_num)
  have hB2 := B2_le F P hr
  have hB3 := B3_le F P hr
  have hE2 := P.E2
  rw [E2_int] at hE2
  have hE3 := P.E3
  rw [E3_int] at hE3
  -- `τ = 1/3`: otherwise `k₀₀` dominates `E₃`
  have hT3 : ‖t‖ ^ 3 = 7⁻¹ := by
    rcases lt_or_eq_of_le ht3 with hlt | heq
    · exfalso
      have hrest : ‖J.k10 * t + J.K2 * t ^ 2 + J.T3 * t ^ 3 + B3 J t D r h e3 eA eV‖ <
          ‖J.k00‖ := by
        rw [F.k00]
        refine nlt_add (nlt_add (nlt_add ?_ ?_) ?_) (lt_of_le_of_lt hB3 (hT43.trans hlt))
        · refine lt_of_le_of_lt (nmul_le F.k10 (le_refl ‖t‖) (by norm_num)) ?_
          calc 7⁻¹ * ‖t‖ < 7⁻¹ * 1 := mul_lt_mul_of_pos_left hT1 (by norm_num)
            _ = 7⁻¹ := mul_one _
        · refine lt_of_le_of_lt (nmul_le F.K2 (le_refl ‖t ^ 2‖) (by norm_num)) ?_
          rw [norm_pow]
          calc 7⁻¹ * ‖t‖ ^ 2 < 7⁻¹ * 1 :=
                mul_lt_mul_of_pos_left (pow_lt_one₀ hT0 hT1 (by norm_num)) (by norm_num)
            _ = 7⁻¹ := mul_one _
        · exact lt_of_le_of_lt (nterm (nT3 F)) (by rw [norm_pow]; exact hlt)
      exact add_ne_zero_of_lt hrest hE3
    · exact heq
  have h7 : (7⁻¹ : ℝ) = ‖t‖ ^ 3 := hT3.symm
  -- `H₂ ≡ 0`: otherwise `H₂t²` dominates `E₂`
  have hH : ‖J.H2‖ ≤ 7⁻¹ := by
    by_cases hlt : ‖J.H2‖ < 1
    · exact hH2 hlt
    · exfalso
      have hH1 : ‖J.H2‖ = 1 := le_antisymm (nH2 F) (not_lt.mp hlt)
      have hsum : J.H2 * t ^ 2 + (J.j00 + J.j10 * t + J.H3 * t ^ 3 + B2 J t D r h e2 eA) = 0 := by
        linear_combination hE2
      have hrest : ‖J.j00 + J.j10 * t + J.H3 * t ^ 3 + B2 J t D r h e2 eA‖ <
          ‖J.H2 * t ^ 2‖ := by
        rw [norm_mul, hH1, one_mul, norm_pow]
        refine nlt_add (nlt_add (nlt_add ?_ ?_) ?_) (lt_of_le_of_lt hB2 hT42)
        · rw [F.j00, h7]; exact hT32
        · refine lt_of_le_of_lt (nmul_le F.j10 (le_refl ‖t‖) (by norm_num)) ?_
          rw [h7]
          calc ‖t‖ ^ 3 * ‖t‖ = ‖t‖ ^ 4 := by ring
            _ < ‖t‖ ^ 2 := hT42
        · exact lt_of_le_of_lt (nterm (nH3 F)) (by rw [norm_pow]; exact hT32)
      exact add_ne_zero_of_lt hrest hsum
  -- `‖j₀₀ + H₃t³‖ < 1/7` and `‖k₀₀ + T₃t³‖ < 1/7`
  have hA : ‖J.j00 + J.H3 * t ^ 3‖ < 7⁻¹ := by
    have e : J.j00 + J.H3 * t ^ 3 = -(J.j10 * t + J.H2 * t ^ 2 + B2 J t D r h e2 eA) := by
      linear_combination hE2
    rw [e, norm_neg, h7]
    refine nlt_add (nlt_add ?_ ?_) (lt_of_le_of_lt hB2 hT43)
    · refine lt_of_le_of_lt (nmul_le F.j10 (le_refl ‖t‖) (by norm_num)) ?_
      rw [h7]
      calc ‖t‖ ^ 3 * ‖t‖ = ‖t‖ ^ 4 := by ring
        _ < ‖t‖ ^ 3 := hT43
    · refine lt_of_le_of_lt (nmul_le hH (le_refl ‖t ^ 2‖) (by norm_num)) ?_
      rw [h7, norm_pow]
      calc ‖t‖ ^ 3 * ‖t‖ ^ 2 < ‖t‖ ^ 3 * 1 :=
            mul_lt_mul_of_pos_left (pow_lt_one₀ hT0 hT1 (by norm_num)) (pow_pos hTp 3)
        _ = ‖t‖ ^ 3 := mul_one _
  have hB : ‖J.k00 + J.T3 * t ^ 3‖ < 7⁻¹ := by
    have e : J.k00 + J.T3 * t ^ 3 = -(J.k10 * t + J.K2 * t ^ 2 + B3 J t D r h e3 eA eV) := by
      linear_combination hE3
    rw [e, norm_neg, h7]
    refine nlt_add (nlt_add ?_ ?_) (lt_of_le_of_lt hB3 hT43)
    · refine lt_of_le_of_lt (nmul_le F.k10 (le_refl ‖t‖) (by norm_num)) ?_
      rw [h7]
      calc ‖t‖ ^ 3 * ‖t‖ = ‖t‖ ^ 4 := by ring
        _ < ‖t‖ ^ 3 := hT43
    · refine lt_of_le_of_lt (nmul_le F.K2 (le_refl ‖t ^ 2‖) (by norm_num)) ?_
      rw [h7, norm_pow]
      calc ‖t‖ ^ 3 * ‖t‖ ^ 2 < ‖t‖ ^ 3 * 1 :=
            mul_lt_mul_of_pos_left (pow_lt_one₀ hT0 hT1 (by norm_num)) (pow_pos hTp 3)
        _ = ‖t‖ ^ 3 := mul_one _
  -- `H₃` and `T₃` are units
  have hH3 : ‖J.H3‖ = 1 := by
    rcases lt_or_eq_of_le (nH3 F) with hlt | heq
    · exfalso
      have hsmall : ‖J.H3 * t ^ 3‖ < ‖J.j00‖ := by
        rw [norm_mul, norm_pow, F.j00, h7]
        calc ‖J.H3‖ * ‖t‖ ^ 3 < 1 * ‖t‖ ^ 3 := mul_lt_mul_of_pos_right hlt (pow_pos hTp 3)
          _ = ‖t‖ ^ 3 := one_mul _
      have e := nadd_of_lt hsmall
      rw [e, F.j00] at hA
      exact lt_irrefl _ hA
    · exact heq
  have hTT : ‖J.T3‖ = 1 := by
    rcases lt_or_eq_of_le (nT3 F) with hlt | heq
    · exfalso
      have hsmall : ‖J.T3 * t ^ 3‖ < ‖J.k00‖ := by
        rw [norm_mul, norm_pow, F.k00, h7]
        calc ‖J.T3‖ * ‖t‖ ^ 3 < 1 * ‖t‖ ^ 3 := mul_lt_mul_of_pos_right hlt (pow_pos hTp 3)
          _ = ‖t‖ ^ 3 := one_mul _
      have e := nadd_of_lt hsmall
      rw [e, F.k00] at hB
      exact lt_irrefl _ hB
    · exact heq
  refine ⟨hT3, hH, hH3, hTT, ?_⟩
  have e : J.j00 * J.T3 - J.k00 * J.H3 =
      J.T3 * (J.j00 + J.H3 * t ^ 3) - J.H3 * (J.k00 + J.T3 * t ^ 3) := by ring
  rw [e]
  exact nlt_sub (lt_of_le_of_lt (nterm (nT3 F)) hA) (lt_of_le_of_lt (nterm (nH3 F)) hB)

end Point

end NahmDR.Val14
