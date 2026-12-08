import NahmDR.DegreeFour
import NahmDR.D24EndB

/-!
# Theorems 4.1 and 2.1: the proved theorems are the stated propositions

`StatementInitialProp.lean` states Theorem 4.1 (the initial symmetric degree bound, degree at most
`24`) and Theorem 2.1 (the degree-four bound) as the propositions `NahmDR.InitialBoundStatement`
and `NahmDR.DegreeFourStatement`, in a file that imports no proof.

* `initial_bound_holds`: Theorem 4.1, proved in `NahmDR.D24EndB` (`NahmDR.D24.initial_bound`);
* `degree_four_holds`: Theorem 2.1, from Theorem 4.1 and the proved Theorem 2.2
  (`degree_four_of_initial`).

Lean accepts the two theorems below only if the statements proved after all the proof files agree
with the propositions elaborated without them.

The last lines print the axioms on which the results depend. The expected list is `propext`,
`Classical.choice`, `Quot.sound` (the three standard axioms) and `Lean.ofReduceBool`,
`Lean.trustCompiler` (the finite computations and the polynomial certificates are run by
`native_decide` as compiled code and are not re-checked by the kernel), and no `sorryAx`.
-/

namespace NahmDR

/-- **Theorem 4.1** holds, in the form stated in `StatementInitialProp.lean`. -/
theorem initial_bound_holds : InitialBoundStatement := D24.initial_bound

/-- **Theorem 2.1** holds, in the form stated in `StatementInitialProp.lean`. -/
theorem degree_four_holds : DegreeFourStatement := degree_four_of_initial D24.initial_bound

end NahmDR

#print axioms NahmDR.initial_bound_holds
#print axioms NahmDR.degree_four_holds
