import NahmDR.UnivDefs

/-!
# The universal calculator and the flat chart: the checks

One run of compiled code (`native_decide`) computes the universal exponential `EU`, the universal
`Ψ₁, …, Ψ₄` (`PsiUs`) and the flat chart polynomials, and checks:

* `degChk`: the Gaussian degree condition of the Wick sums;
* `intChk`: `Ψ₂, Ψ₃, Ψ₄` are `7`-integral, of shift degree `≤ j + 1`;
* `subsChk`: the flat chart substitutions only involve the chart variables;
* `flatChk`: on the flat chart, `e^{j+1}Ψⱼ - Lflat j` (`j = 2, 3, 4`) consists of remainder terms.

The literals `Lflat` come from `tools/uflat/` (python-flint); a mistake there can only make a
check fail.
-/

namespace NahmDR

namespace Univ

theorem allChecks_ok : allChecks = true := by
  native_decide

theorem checks_split :
    degChk EU = true ∧ intChk PsiUs = true ∧ subsChk = true ∧ flatChk PsiUs = true := by
  have h := allChecks_ok
  rw [PsiUs]
  simp only [allChecks, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

end Univ

end NahmDR
