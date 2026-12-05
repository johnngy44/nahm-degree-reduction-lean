import NahmDR.Q4Defs

/-!
# The canonical five-point fibres: the census, entries 3 and 4 (Section 11.4)

`q4Fib` at the entries `(d₀, C₀) = (5, 3), (5, 4)` (`native_decide`): the norm forms, the lift
modulo `49`, the verdict on the second digits of `F₀ = Ψ₁ − rD³` and `Ψ₂`, and the leaves of the
fibre.
-/

namespace NahmDR.Q4

theorem q4_ok3 : q4Fib qE3 = true := by native_decide
theorem q4_ok4 : q4Fib qE4 = true := by native_decide

end NahmDR.Q4
