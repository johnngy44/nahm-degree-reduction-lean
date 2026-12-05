import NahmDR.T1Lit5
import NahmDR.Univ5Defs

/-!
# The universal `Ψ₅` as data: the check

One compiled run (`native_decide`) recomputes the universal `Ψ₅` (`Univ5.Psi5s`, the
calculator of `Univ5Defs.lean`) and checks that the five parsed parts of `T1Lit5.lean` add up
to it.
-/

namespace NahmDR

namespace T1

open Calc QPoly Univ

/-- The five parts of `T1Lit5.lean` are the universal `Ψ₅`. -/
theorem psi5Parts_ok :
    (normalize (sub (normalize (psi5Part 1 ++ psi5Part 2 ++ psi5Part 3 ++ psi5Part 4 ++
      psi5Part 5)) (get Univ5.Psi5s 5))).isEmpty = true := by
  native_decide

end T1

end NahmDR
