import NahmDR.Deep22Defs

/-!
# Lemma 22.2 (deep nonsoft places): the checks

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.3. The
Boolean checks of `Deep22Defs.lean` on the scaled weighted forms, evaluated by compiled code
(`native_decide`). All the polynomials have two or three variables and at most a few dozen
terms.
-/

namespace NahmDR

namespace Deep22

/-- The forms are weighted homogeneous. -/
theorem tabChk_ok : tabChk = true := by native_decide

/-- `T` dominates. -/
theorem chkT_ok : chkT = true := by native_decide

/-- `W` dominates. -/
theorem chkW_ok : chkW = true := by native_decide

/-- `L` dominates: the ideal. -/
theorem chkI_ok : chkI = true := by native_decide

/-- `L` dominates: the linear system at the origin. -/
theorem chkL_ok : chkL = true := by native_decide

/-- The ramified boundary in `ℓ, Z`. -/
theorem chkZ_ok : chkZ = true := by native_decide

/-- The Newton polygon of `Fr 3`. -/
theorem chkR3_ok : chkR3 = true := by native_decide

/-- The Newton polygon of `Fr 4`. -/
theorem chkR4_ok : chkR4 = true := by native_decide

end Deep22

end NahmDR
