import NahmDR.Q4Defs

/-!
# The canonical five-point fibres: the census, entries 1 and 2 (Section 11.4)

`q4Fib` at the entries `(d₀, C₀) = (4, 3), (4, 4)` (`native_decide`): the norm forms, the lift
modulo `49`, the verdict on the second digits of `F₀ = Ψ₁ − rD³` and `Ψ₂`, and the leaves of the
fibre.
-/

namespace NahmDR.Q4

theorem q4_ok1 : q4Fib qE1 = true := by native_decide
theorem q4_ok2 : q4Fib qE2 = true := by native_decide

end NahmDR.Q4
