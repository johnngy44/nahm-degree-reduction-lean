import NahmDR.T1Defs
import NahmDR.T1Lit5

/-!
# Transport under `T₁`: the check for `Ψ₅`, part 4 of 5

One compiled run (`native_decide`) of `t1Chk 5` on the part 4 of the universal `Ψ₅`
(`T1Lit5.lean`). Python mirror: `tools/t1/t1ref.py`.
-/

namespace NahmDR

namespace T1

/-- The `T₁` identity for part 4 of the universal `Ψ₅`. -/
theorem t1Chk5_4 : t1Chk 5 (psi5Part 4) = true := by
  native_decide

end T1

end NahmDR
