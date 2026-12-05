import NahmDR.RecipDefs

/-!
# The canonical reciprocity: the check

One run of compiled code (`native_decide`) recomputes the universal `Ψ₁, …, Ψ₄` and checks the
reciprocity identities of `RecipDefs.lean`. `tools/urecip/` has the python-flint version.
-/

namespace NahmDR

namespace Univ

theorem recipChecks_ok : recipChecks = true := by
  native_decide

theorem recipChecks_split :
    subsOK origSubs = true ∧ subsOK starSubs = true ∧ recipChk PsiUs = true := by
  have h := recipChecks_ok
  rw [PsiUs]
  rw [recipChecks, Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

end Univ

end NahmDR
