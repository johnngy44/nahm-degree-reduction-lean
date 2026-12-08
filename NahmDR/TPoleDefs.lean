import NahmDR.Shift11

/-!
# The τ-pole first-coefficient equation: the universal polynomial `Fpole` (Section 11.24, (11.4))

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.12 and
11.24. On the canonical chart `A = (1, -h; -h, τ)` with a pole of `τ`, the paper writes the two
linear shifts and the scalar in the inverse variables `J, K_sh, R`:

  `B = J - h K`,  `C = -h J + τ K`,  `r = (J² - 2 h J K + τ K²)/2 + 1/12 - R`.

Substituting these into the first-coefficient polynomial `P - r h v D₀³` of `Shift11.first_eq`
gives a polynomial `Fpole v U h τ J K R` in the free variables `v, U, h, τ, J, K, R`
(with `L = 1 + (τ - 1) v`, `D₀ = U L - h`, `X = h v U - 1`, `Y = (1 - v)/v`). This file defines
`Fpole` and proves that on the nonunit chart with the principal branch, `λ₁ = r` becomes
`Fpole v U h τ J K R = 0` (`first_eq_pole`), the equation (11.4) whose root count over the disc
`v(1 - y) ≥ 7/24` bounds the nonunit places.

`Fpole` is purely the substitution instance of `Shift11.Pfree`; its coefficient structure
(274 monomials, `τ`-degree `3`, `v`-degree `4`, `U`-degree `3`, all `7`-integral, `i ≥ d`) is the
object of the subsequent Gauss analysis (`TPoleGauss`), checked in
`tools/lemma11_11/` and the companion `nonunit_gauss_bounds.py`.
-/

namespace NahmDR.Shift11

section Field

variable {F : Type*} [Field F] [CharZero F]

/-- The inverse scalar: `r = (J² - 2 h J K + τ K²)/2 + 1/12 - R`. -/
def Rscalar (h τ J K R : F) : F := (J ^ 2 - 2 * h * J * K + τ * K ^ 2) / 2 + 1 / 12 - R

/-- The first-coefficient polynomial in the inverse (τ-pole) variables:
`P - r h v D₀³` with `B = J - h K`, `C = -h J + τ K`, `r = Rscalar`, `L = 1 + (τ - 1) v`,
`D₀ = U L - h`. -/
def Fpole (v U h τ J K R : F) : F :=
  Pfree v U h (1 + (τ - 1) * v) (U * (1 + (τ - 1) * v) - h) (J - h * K) (-(h * J) + τ * K)
    - Rscalar h τ J K R * h * v * (U * (1 + (τ - 1) * v) - h) ^ 3

/-- **The first-coefficient equation on the τ-pole chart.** On the canonical chart
`A = (1, -h; -h, τ)` with the inverse shifts `(J, K)`, scalar `R`, the principal branch
`1 + X = h v U`, `Y = (1 - v)/v`: if `λ₁ = r = Rscalar`, then `Fpole v U h τ J K R = 0`. -/
theorem first_eq_pole (v U h τ J K R : F) (hv : v ≠ 0) (hh : h ≠ 0)
    (hdet : hessDet 1 (-h) τ (h * v * U - 1) ((1 - v) / v) ≠ 0)
    (hlam : lam 1 (-h) τ (J - h * K) (-(h * J) + τ * K) (h * v * U - 1) ((1 - v) / v) 1 =
      Rscalar h τ J K R) :
    Fpole v U h τ J K R = 0 := by
  have := first_eq v U h τ (1 + (τ - 1) * v) (U * (1 + (τ - 1) * v) - h) (J - h * K)
    (-(h * J) + τ * K) (Rscalar h τ J K R) hv hh rfl rfl hdet hlam
  rw [Fpole]
  linear_combination this

end Field

end NahmDR.Shift11
