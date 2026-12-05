import NahmDR.Top5Defs

/-!
# The two leading shift parts of the universal `Ψ₁, …, Ψ₅`: the check

`top5Checks_ok` runs the calculator of `Univ5Defs.lean` once more and checks that the parts of
shift degree `j + 1` and `j` of `Ψⱼ` are the literals `tops`, `subs` of `Top5Defs.lean`
(`j ≤ 5`), that `Ψ₁` is `7`-integral of shift degree at most `2`, and that `7c` is `7`-integral
for every coefficient `c` of `Ψ₅`.

The proof is `native_decide`: besides Lean's kernel it trusts the Lean compiler.
-/

namespace NahmDR

namespace Top5

open Calc QPoly Univ Univ5

/-- All checks, run once. -/
def top5Checks : Bool :=
  let P := psi5From EU5
  partChk P && int1Chk P && den5Chk P

theorem top5Checks_ok : top5Checks = true := by
  native_decide

theorem top5_split :
    partChk Psi5s = true ∧ int1Chk Psi5s = true ∧ den5Chk Psi5s = true := by
  have h := top5Checks_ok
  rw [Psi5s]
  simp only [top5Checks, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

end Top5

end NahmDR
