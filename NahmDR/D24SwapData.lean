import NahmDR.D24ConicData

/-!
# The exchange symmetry: data

The exchange `(a, B, X) ↔ (d, C, Y)` on the compiled polynomials (`swapQ`, by substitutions through
the unused slots `26, 27, 28`), and the compiled checks that `R₁`, `D`, `A_G` and `J₂` are
symmetric.
-/

namespace NahmDR.D24

open QPoly Univ Calc

/-- The exchange of the slots `30 ↔ 32`, `33 ↔ 34`, `35 ↔ 36`. -/
def swapQ (q : QPoly) : QPoly :=
  normalize (substVar 28 (var 37 36) (substVar 36 (var 37 35) (substVar 35 (var 37 28)
    (substVar 27 (var 37 34) (substVar 34 (var 37 33) (substVar 33 (var 37 27)
      (substVar 26 (var 37 32) (substVar 32 (var 37 30) (substVar 30 (var 37 26) q)))))))))

theorem swapR1_ok : eqOK (swapQ Div14.R1) Div14.R1 = true := by native_decide

theorem swapDq_ok : eqOK (swapQ Div14.Dq) Div14.Dq = true := by native_decide

theorem swapAG_ok : eqOK (swapQ Div14.AG) Div14.AG = true := by native_decide

theorem swapJ2_ok : eqOK (swapQ Div14.J2) Div14.J2 = true := by native_decide

end NahmDR.D24
