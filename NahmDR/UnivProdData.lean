import NahmDR.UnivProdDefs

/-!
# The product chart: the check

One run of compiled code (`native_decide`) recomputes the universal `Ψ₂, Ψ₃, Ψ₄` and checks the
product chart (`prodSubsChk`, `prodChk` of `UnivProdDefs.lean`). The linear part is the one of
the flat chart, so no new literal enters; `tools/uprod/` has the python-flint version.
-/

namespace NahmDR

namespace Univ

theorem prodChecks_ok : prodChecks = true := by
  native_decide

theorem prodChecks_split : prodSubsChk = true ∧ prodChk PsiUs = true := by
  have h := prodChecks_ok
  rw [PsiUs]
  rw [prodChecks, Bool.and_eq_true] at h
  exact h

end Univ

end NahmDR
