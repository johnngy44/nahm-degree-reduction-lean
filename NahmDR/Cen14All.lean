import NahmDR.Cen14R1
import NahmDR.Cen14R2
import NahmDR.Cen14R3

/-!
# The rational census, collected (Section 14)

The three `native_decide` parts `Cen14R1`–`Cen14R3` cover the 54 rational entries.
-/

namespace NahmDR.Cen14

theorem ratEnts_split :
    ratEnts = (ratEnts.drop 0).take 18 ++ (ratEnts.drop 18).take 18 ++ (ratEnts.drop 36).take 18 :=
  rfl

/-- **The rational census**: every entry passes all checks. -/
theorem ratEnts_all : ratEnts.all checkEnt = true := by
  rw [ratEnts_split, List.all_append, List.all_append, rat_ok1, rat_ok2, rat_ok3] <;> rfl

theorem ratEnts_ok : ∀ E ∈ ratEnts, checkEnt E = true := fun E hE =>
  List.all_eq_true.mp ratEnts_all E hE

end NahmDR.Cen14
