import NahmDR.BPPsi
import NahmDR.Wt22Defs

/-!
# The universal `Ψⱼ` as data: the check

One compiled run (`native_decide`, about eighty minutes, dominated by recomputing
`Wt22.psi4s`) checks that the parsed strings of `BPPsi` are the universal `Ψ₁, …, Ψ₄`.
-/

namespace NahmDR

namespace BP

open Calc QPoly Univ

/-- The parsed universal `Ψⱼ` agree with `Wt22.psi4s` for `j = 1, …, 4`. -/
theorem psiLit_ok :
    ([1, 2, 3, 4].all fun j => (normalize (sub (psiLit j) (get Wt22.psi4s j))).isEmpty) =
      true := by
  native_decide

end BP

end NahmDR
