import NahmDR.FoldX23Data
import NahmDR.Cen23

/-!
# Section 23.9: a fold excludes the determinant-unit places

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.9.
`fold_excl23`: a determinant-unit place in a fold fibre `(a, b, d, 1, 2bρ, ρ)` (`ρ ≠ 0`) is
impossible: by `Cen23.leading_point23` the builder of the fibre would have a point, but it has
none (`FoldX23Data.foldX23_ok`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.QPoly NahmDR.Deriv7 NahmDR.Cen22 NahmDR.Cen23

namespace NahmDR.FoldX23

/-- **No determinant-unit place in a fold fibre.** -/
theorem fold_excl23 {a b d B C X Y θ r : C7} {β : ℝ} {a0 b0 d0 rho : ℕ}
    (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7) (hm : inM a0 b0 d0 = true)
    (hr1 : 1 ≤ rho) (hr7 : rho < 7)
    (ha : ‖a - (a0 : C7)‖ < 1) (hb : ‖b - (b0 : C7)‖ < 1) (hd : ‖d - (d0 : C7)‖ < 1)
    (hu : ‖θ * B - 1‖ < 1) (hv : ‖θ * C - (((2 * b0 * rho) % 7 : ℕ) : C7)‖ < 1)
    (hρ : ‖θ ^ 2 * r - (rho : C7)‖ < 1)
    (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1) (hY1 : ‖1 + Y‖ = 1)
    (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β)
    (hC : ‖C‖ ≤ β) (h1 : lam a b d B C X Y 1 = r) (h2 : lam a b d B C X Y 2 = 0)
    (h3 : lam a b d B C X Y 3 = 0) : False := by
  have hchk := foldX23_ok
  unfold foldX23All at hchk
  have hmem : (a0, b0, d0) ∈ M23 := by
    unfold inM at hm
    exact of_decide_eq_true hm
  have hrow := List.all_eq_true.mp hchk (a0, b0, d0) hmem
  have hrm : rho ∈ ([1, 2, 3, 4, 5, 6] : List ℕ) := by
    interval_cases rho <;> simp
  have hrho := List.all_eq_true.mp hrow rho hrm
  rw [Bool.and_eq_true] at hrho
  have hnc : isCurve23 ⟨a0, b0, d0, 1, (2 * b0 * rho) % 7, rho⟩ = false := by
    simpa using hrho.1
  have hnone : (buildW23 cp0 ⟨a0, b0, d0, 1, (2 * b0 * rho) % 7, rho⟩).pt.isNone = true :=
    hrho.2
  have huv : ((1 : ℕ), (2 * b0 * rho) % 7) ∈ dirs := by
    obtain ⟨v, hv⟩ : ∃ v : ℕ, v = (2 * b0 * rho) % 7 := ⟨_, rfl⟩
    have h7 : v < 7 := by
      rw [hv]
      exact Nat.mod_lt _ (by norm_num)
    rw [← hv]
    interval_cases v <;> simp [dirs]
  have hu' : ‖θ * B - ((1 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_one]
    exact hu
  obtain ⟨xy, hpt, -, -⟩ := leading_point23 ha0 hb0 hd0 huv hr7 hm hnc ha hb hd hu' hv hρ hX
    hX1 hY hY1 hD hβ hθ hB hC h1 h2 h3
  rw [hpt] at hnone
  simp at hnone

end NahmDR.FoldX23
