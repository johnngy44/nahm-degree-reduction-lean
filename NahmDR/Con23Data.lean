import NahmDR.Con23Defs

/-!
# Lemma 23.6: the conic form of the weighted identities (the computation)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.6,
(23.14)–(23.15). One run of compiled code (`native_decide`) computes, for `j = 1, 2, 3`, the
error `Eⱼ` of the weighted identity of `Wt22Defs.lean` in the variables `U, S = bU - hV`, and
checks the conic structure (`Con23Defs.conChk`). `tools/con23/conic.py` is the python-flint
version (every term of `Eⱼ` has `deg_U ≤ deg_D`; for `j = 1` the only exception is `h² D U²/2`).
-/

namespace NahmDR

namespace Con23

/-- The conic checks for `Ψ₁, Ψ₂, Ψ₃`. -/
theorem conChk_all : ([1, 2, 3].all conChk) = true := by native_decide

theorem conChk_ok {j : ℕ} (hj : j ∈ [1, 2, 3]) : conChk j = true :=
  List.all_eq_true.mp conChk_all j hj

end Con23

end NahmDR
