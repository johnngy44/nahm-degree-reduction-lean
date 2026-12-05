import NahmDR.T1Defs
import NahmDR.BPPsi

/-!
# Transport under `T₁`: the checks for `Ψ₁, …, Ψ₄`

One compiled run (`native_decide`) of the checks of `T1Defs.lean` on the universal
`Ψ₁, …, Ψ₄` (the parsed literals `BP.psiLit` of `BPPsi.lean`). Python mirror:
`tools/t1/t1ref.py`.
-/

namespace NahmDR

namespace T1

/-- The `T₁` identities for `Ψ₁, Ψ₂, Ψ₃, Ψ₄`. -/
theorem t1Chk_le4 :
    (t1Chk1 (BP.psiLit 1) && t1Chk 2 (BP.psiLit 2) && t1Chk 3 (BP.psiLit 3) &&
      t1Chk 4 (BP.psiLit 4)) = true := by
  native_decide

end T1

end NahmDR
