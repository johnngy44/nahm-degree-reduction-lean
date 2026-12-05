import NahmDR.Statement

/-!
# Axiom audit of Theorem 2.2

`#print axioms` for Theorem 2.2 (`degree_reduction`, `degree_reduction_proved`) and for the three
routes of the entry argument. The expected output lists `propext`, `Classical.choice`,
`Quot.sound`, and `Lean.ofReduceBool`, `Lean.trustCompiler` (the finite censuses are checked by
`native_decide`), and no `sorryAx`.
-/

#print axioms NahmDR.degree_reduction
#print axioms NahmDR.degree_reduction_proved
#print axioms NahmDR.Entry.main_abs
#print axioms NahmDR.Entry.exc_route
#print axioms NahmDR.Entry.can_route
#print axioms NahmDR.Entry.gen_all
