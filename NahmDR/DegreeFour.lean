import NahmDR.StatementInitialProp
import NahmDR.StatementCheck

/-!
# Theorem 2.1 from Theorems 4.1 and 2.2

`degree_four_of_initial`: Theorem 4.1 (`InitialBoundStatement`) and the proved Theorem 2.2
(`degree_reduction_holds`, with the frozen statement `DegreeReductionStatement`) give Theorem 2.1
(`DegreeFourStatement`). This is the deduction made in the paper: Theorem 4.1 shows that `K` is a
number field of degree at most `24`, and Theorem 2.2, whose hypotheses `λ₁ ∈ ℚ`,
`λ₂ = ⋯ = λ₅ = 0` contain those of Theorem 4.1, lowers the bound to `4`.

Once Theorem 4.1 is proved, `DegreeFourStatement` follows from this theorem with no further
argument.
-/

namespace NahmDR

/-- Theorem 2.1 follows from Theorem 4.1 and Theorem 2.2. -/
theorem degree_four_of_initial (h41 : InitialBoundStatement) : DegreeFourStatement := by
  have h22 : DegreeReductionStatement := degree_reduction_holds
  unfold InitialBoundStatement at h41
  unfold DegreeReductionStatement at h22
  intro a b d B C ha hΔ x y hx hy hN₁ hN₂ hlam₁ hlam
  have hlam' : ∀ j ∈ ({2, 3, 4} : Finset ℕ), lamAt a b d B C x y j = 0 := by
    intro j hj
    apply hlam j
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢
    rcases hj with h | h | h <;> simp [h]
  obtain ⟨hfin, h24⟩ := h41 a b d B C ha hΔ x y hx hy hN₁ hN₂ hlam₁ hlam'
  exact ⟨hfin, h22 a b d B C ha hΔ x y hx hy hN₁ hN₂ hfin h24 hlam₁ hlam⟩

end NahmDR

#print axioms NahmDR.degree_four_of_initial
