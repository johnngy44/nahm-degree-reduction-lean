import NahmDR.StatementProp
import NahmDR.Statement

/-!
# Theorem 2.2: the proved theorem is the stated proposition

`StatementProp.lean` states Theorem 2.2 as the proposition `NahmDR.DegreeReductionStatement`, in a
file that imports no proof. `Statement.lean` proves `NahmDR.degree_reduction`, in a file that
imports the whole proof. The theorem below derives the first from the second. Lean accepts it only
if every hypothesis and the conclusion of `degree_reduction`, as they were elaborated after the
proof files, agree with those of `DegreeReductionStatement`, as they were elaborated without them.

The last line prints the axioms on which the result depends. The expected list is `propext`,
`Classical.choice`, `Quot.sound` (the three standard axioms) and `Lean.ofReduceBool`,
`Lean.trustCompiler` (the finite computations are run by `native_decide` as compiled code and are
not re-checked by the kernel; `docs/native_decide.md` lists them), and no `sorryAx`.
-/

namespace NahmDR

/-- **Theorem 2.2** holds, in the form stated in `StatementProp.lean`. -/
theorem degree_reduction_holds : DegreeReductionStatement := by
  intro a b d B C ha hΔ x y hx hy hN₁ hN₂ hfin h24 hlam₁ hlam
  exact degree_reduction a b d B C ha hΔ x y hx hy hN₁ hN₂ hfin h24 hlam₁ hlam

end NahmDR

#print axioms NahmDR.degree_reduction_holds
