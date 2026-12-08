import NahmDR.EntryCanU
import NahmDR.EntryCanN
import NahmDR.EntryCanNeg

/-!
# Entry (Sections 19.2 and 19.4): the canonical route

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 19.4: the
complete canonical valuation partition. A canonical datum has the matrix `(1, -h; -h, τ)` with

  `h > 0`,  `h ≠ 1`,  `τ ≠ 1`,  `τ ≠ h²`     (19.3),

a point `(x, y)` with `0 < x < 1` and `y < 1` at a real embedding, and rational shifts and
scalar. `can_route`: such a datum of degree at most `24` has degree at most `4`. The proof splits
by the `7`-adic valuation of `h = M/N`:

* `7 ∤ M N`: rows `E1b.u.*` and `R3` (`can_U`);
* `7 ∣ M`: rows `E1b.n.*` (`can_N`);
* `7 ∣ N`: rows `E1b.neg->n.*` (`can_Neg`).

The hypothesis `hprod` (if `x + y = 1` then `τ - h² ≠ -1`) holds on every route to a canonical
datum: on the routes from `E₂, …, E₅` the canonical matrix is positive definite, and on the route
from `E₁` the second coordinate is negative.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NahmDR.Entry

/-- **The canonical route** (Section 19.4): a canonical datum of degree at most `24` has degree
at most `4`. -/
theorem can_route {K : Type*} [Field K] [NumberField K] (ρ : K →+* ℝ) {h τ B C r : ℚ}
    {x y : K} (E : EData ρ 1 (-h) τ B C r x y) (hh0 : 0 < h) (hh1 : h ≠ 1) (hτ1 : τ ≠ 1)
    (hτh : τ ≠ h ^ 2) (hρx : 0 < ρ x ∧ ρ x < 1) (hρy : ρ y < 1)
    (hprod : x + y = 1 → τ - h ^ 2 ≠ -1) (hdeg : Module.finrank ℚ K ≤ 24) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨M, N, hM, hN, hcMN, hhN⟩ := rat_pos_data hh0
  obtain ⟨d, n, hd, hcop, hτd⟩ := rat_data τ
  by_cases hM7 : 7 ∣ M
  · exact can_N ρ E hM hN hd hhN hτd hcop hM7 (not_dvd_of_coprime hcMN hM7) hh1 hτ1 hτh hρx hρy
      hdeg
  · by_cases hN7 : 7 ∣ N
    · exact can_Neg ρ E hM hN hd hhN hτd hM7 hN7 hh1 hτ1 hτh hρx hdeg
    · exact can_U ρ E hM hN hd hhN hτd hcop hM7 hN7 hh1 hτ1 hτh hρx hρy hprod hdeg

end NahmDR.Entry
