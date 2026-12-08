import NahmDR.LamOne

/-!
# The first coefficient on the nonunit chart (Section 11.15, identity (11.6))

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.15,
proof of Lemma 11.11. On the canonical chart `A = (1, -h; -h, τ)` with the principal branch

  `1 + X = h v U`,  `Y = (1 - v)/v`,  `L = 1 + (τ - 1) v`,  `D₀ = U L - h`,  `D = h D₀`,

put `P = v Ψ₁ / h² = v h D₀³ λ₁`. Then `P` is a polynomial in `v, U, h, L, D₀, B, C` and

  `P = B² · L D₀²/2 + B C · h v D₀² + C² · h v² U D₀²/2 + B · e₁₀/2 + C · h v q_C/2 + e₀₀/24`

with integer polynomials `e₀₀, e₁₀, q_C` (`lamOne_free`). This holds with `L` and `D₀` as free
variables. The first coefficient equation `λ₁ = r` becomes `P - r h v D₀³ = 0` (`first_eq`).

What Lemma 11.11 uses:
* the three shift-quadratic coefficients are exactly as displayed;
* the `C`-linear coefficient carries the factor `h v`;
* `e₁₀` and `e₀₀ + 1` vanish at `(v, U, h, L, D₀, X) = (0, 1, 0, 1, 1, -1)` (`e10_base`,
  `e00_base`), so on the rescaled disc they have small coefficients;
* the polynomials commute with ring homomorphisms (`map_e00`, `map_e10`, `map_qc`).

The decomposition was derived by hand from `lamOneFormula` term by term and checked in sympy
(`tools/lemma11_11/check_free.py`); here it is checked by `field_simp; ring`.
-/

namespace NahmDR.Shift11

section Poly

variable {R : Type*} [CommRing R]

/-- `24 ×` the shift-free part of `P`, in the free variables `v, U, h, L, D₀` and `X = h v U - 1`. -/
def e00 (v U h L D X : R) : R :=
  -3 * X * U * (1 + 2 * X) * L ^ 2 * D + 6 * h * v * X * U * L * D ^ 2 - 2 * v * h * X * D ^ 3
    - 3 * (1 - v) * (2 - v) * U ^ 2 * h * D + 6 * (1 - v) * U * h * D ^ 2
    - 2 * (1 - v) * h * D ^ 3 + 5 * X ^ 2 * U ^ 2 * L ^ 3 + 5 * (1 - v) ^ 2 * h * U ^ 3
    + 6 * X * h * U ^ 2 * L * (1 - v) + 4 * X * h ^ 2 * U * (1 - v) + 3 * X ^ 2 * L * D ^ 2
    + 3 * (1 - v) ^ 2 * U * h * D ^ 2 + 6 * X * (1 - v) * h * D ^ 2 - 6 * X ^ 2 * U * L ^ 2 * D
    - 6 * X * h * U * (1 - v) * L * D - 6 * (1 - v) * X * U * h * D
    - 6 * (1 - v) ^ 2 * U ^ 2 * h * D

/-- `2 ×` the `B`-linear coefficient of `P`. -/
def e10 (v U h L D X : R) : R :=
  X * L * D ^ 2 + (1 - v) * h * D ^ 2 - X * U * L ^ 2 * D - (1 - v) * U * h * D

/-- `2 ×` the `C`-linear coefficient of `P`, divided by `h v`. -/
def qc (v U L D X : R) : R :=
  (1 - v) * U * D ^ 2 + X * D ^ 2 - X * U * L * D - (1 - v) * U ^ 2 * D

theorem e00_base : e00 (0 : R) 1 0 1 1 (-1) = -1 := by
  simp only [e00]
  ring

theorem e10_base : e10 (0 : R) 1 0 1 1 (-1) = 0 := by
  simp only [e10]
  ring

variable {S : Type*} [CommRing S] (f : R →+* S)

theorem map_e00 (v U h L D X : R) :
    f (e00 v U h L D X) = e00 (f v) (f U) (f h) (f L) (f D) (f X) := by
  simp only [e00, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]

theorem map_e10 (v U h L D X : R) :
    f (e10 v U h L D X) = e10 (f v) (f U) (f h) (f L) (f D) (f X) := by
  simp only [e10, map_add, map_sub, map_mul, map_pow, map_one]

theorem map_qc (v U L D X : R) : f (qc v U L D X) = qc (f v) (f U) (f L) (f D) (f X) := by
  simp only [qc, map_add, map_sub, map_mul, map_pow, map_one]

theorem e00_mem {T : Subring R} {v U h L D X : R} (hv : v ∈ T) (hU : U ∈ T) (hh : h ∈ T)
    (hL : L ∈ T) (hD : D ∈ T) (hX : X ∈ T) : e00 v U h L D X ∈ T := by
  have e : e00 v U h L D X =
      T.subtype (e00 (⟨v, hv⟩ : T) ⟨U, hU⟩ ⟨h, hh⟩ ⟨L, hL⟩ ⟨D, hD⟩ ⟨X, hX⟩) :=
    (map_e00 T.subtype ⟨v, hv⟩ ⟨U, hU⟩ ⟨h, hh⟩ ⟨L, hL⟩ ⟨D, hD⟩ ⟨X, hX⟩).symm
  rw [e]
  exact Subtype.prop _

theorem e10_mem {T : Subring R} {v U h L D X : R} (hv : v ∈ T) (hU : U ∈ T) (hh : h ∈ T)
    (hL : L ∈ T) (hD : D ∈ T) (hX : X ∈ T) : e10 v U h L D X ∈ T := by
  have e : e10 v U h L D X =
      T.subtype (e10 (⟨v, hv⟩ : T) ⟨U, hU⟩ ⟨h, hh⟩ ⟨L, hL⟩ ⟨D, hD⟩ ⟨X, hX⟩) :=
    (map_e10 T.subtype ⟨v, hv⟩ ⟨U, hU⟩ ⟨h, hh⟩ ⟨L, hL⟩ ⟨D, hD⟩ ⟨X, hX⟩).symm
  rw [e]
  exact Subtype.prop _

theorem qc_mem {T : Subring R} {v U L D X : R} (hv : v ∈ T) (hU : U ∈ T) (hL : L ∈ T)
    (hD : D ∈ T) (hX : X ∈ T) : qc v U L D X ∈ T := by
  have e : qc v U L D X = T.subtype (qc (⟨v, hv⟩ : T) ⟨U, hU⟩ ⟨L, hL⟩ ⟨D, hD⟩ ⟨X, hX⟩) :=
    (map_qc T.subtype ⟨v, hv⟩ ⟨U, hU⟩ ⟨L, hL⟩ ⟨D, hD⟩ ⟨X, hX⟩).symm
  rw [e]
  exact Subtype.prop _

end Poly

section Field

variable {F : Type*} [Field F] [CharZero F]

/-- `P = v h D₀³ λ₁` of (11.6), in the free variables `v, U, h, L, D₀` (and the shifts). -/
def Pfree (v U h L D B C : F) : F :=
  B ^ 2 * (L * D ^ 2 / 2) + B * C * (h * v * D ^ 2) + C ^ 2 * (h * v ^ 2 * U * D ^ 2 / 2)
    + B * e10 v U h L D (h * v * U - 1) / 2 + C * (h * v * qc v U L D (h * v * U - 1)) / 2
    + e00 v U h L D (h * v * U - 1) / 24

/-- **(11.6), shift decomposition.** With `s₁₁ = L/(v h D₀)`, `s₁₂ = 1/D₀`, `s₂₂ = v U/D₀`,
`X = h v U - 1` and `Y = (1 - v)/v`, `v h D₀³ λ₁ = P`. `L` and `D₀` are free. -/
theorem lamOne_free (v U h L D B C : F) (hv : v ≠ 0) (hh : h ≠ 0) (hD : D ≠ 0) :
    v * h * D ^ 3 *
        lamOneFormula (L / (v * h * D)) (1 / D) (v * U / D) B C (h * v * U - 1) ((1 - v) / v) =
      Pfree v U h L D B C := by
  simp only [lamOneFormula, Pfree, e00, e10, qc]
  field_simp
  ring

omit [CharZero F] in
/-- On the chart, `D = (1 + X)(τ + Y) - h² = h D₀`. -/
theorem hessDet_chart (v U h τ : F) (hv : v ≠ 0) :
    hessDet 1 (-h) τ (h * v * U - 1) ((1 - v) / v) = h * (U * (1 + (τ - 1) * v) - h) := by
  rw [hessDet]
  field_simp
  ring

/-- **The first coefficient equation on the nonunit chart.** If `λ₁ = r` at
`X = h v U - 1`, `Y = (1 - v)/v`, then `P - r h v D₀³ = 0`. -/
theorem first_eq (v U h τ L D B C r : F) (hv : v ≠ 0) (hh : h ≠ 0)
    (hL : L = 1 + (τ - 1) * v) (hDd : D = U * L - h)
    (hdet : hessDet 1 (-h) τ (h * v * U - 1) ((1 - v) / v) ≠ 0)
    (hlam : lam 1 (-h) τ B C (h * v * U - 1) ((1 - v) / v) 1 = r) :
    Pfree v U h L D B C - r * h * v * D ^ 3 = 0 := by
  have hdet' : hessDet 1 (-h) τ (h * v * U - 1) ((1 - v) / v) = h * D := by
    rw [hessDet_chart v U h τ hv, hDd, hL]
  have hD : D ≠ 0 := by
    intro h0
    rw [hdet', h0, mul_zero] at hdet
    exact hdet rfl
  rw [lam_one, hdet'] at hlam
  have e1 : (τ + (1 - v) / v) / (h * D) = L / (v * h * D) := by
    rw [hL]
    field_simp
    ring
  have e2 : -(-h) / (h * D) = 1 / D := by
    rw [neg_neg, div_mul_eq_div_div, div_self hh]
  have e3 : (1 + (h * v * U - 1)) / (h * D) = v * U / D := by
    have : (1 : F) + (h * v * U - 1) = h * (v * U) := by ring
    rw [this, mul_div_mul_left _ _ hh]
  rw [e1, e2, e3] at hlam
  have key := lamOne_free v U h L D B C hv hh hD
  rw [hlam] at key
  linear_combination -key

end Field

end NahmDR.Shift11
