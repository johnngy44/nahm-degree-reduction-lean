import NahmDR.Univ5Defs

/-!
# The universal calculator through order five: the checks

One run of compiled code (`native_decide`) computes the universal exponential `EU5` and the
universal `Ψ₁, …, Ψ₅` (`Psi5s`) and checks the Gaussian degree condition, the `7`-integrality of
`Ψ₂, Ψ₃, Ψ₄`, and the denominator audit of `Ψ₅` (Section 22.5 of the paper). `tools/univ5/` has
the python-flint version.
-/

namespace NahmDR

namespace Univ5

theorem univ5Checks_ok : univ5Checks = true := by
  native_decide

theorem univ5_split :
    degChk5 EU5 = true ∧ intChk5 Psi5s = true ∧ denChk5 Psi5s = true ∧
      den7Occurs Psi5s = true := by
  have h := univ5Checks_ok
  rw [Psi5s]
  simp only [univ5Checks, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

end Univ5

end NahmDR
