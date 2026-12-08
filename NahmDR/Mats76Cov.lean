import NahmDR.Mats76

/-!
# The 76 uncovered simple residues: the coverage census for a scalar pole (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 14.8 on
the 76 residues of `Mats76`. At every configuration (shift residue and residue of `7r`) at most
one centre is open (outside the mask of the jet census), and it is rational (`covOK`); no centre
carries a non-Eisenstein flag or a killed shift residue.
-/

namespace NahmDR.U1S

open NahmDR.Res14 NahmDR.Cen14J

/-- **The coverage census.** -/
theorem mats76_cov : mats76.all (fun M => covOK (matRes M)) = true := by native_decide

/-- No flags and no kills. -/
theorem mats76_flags :
    mats76.all (fun M => M.ents.all fun E => decide (E.nonE = false) && decide (E.kill = [])) =
      true := by
  native_decide

theorem mats76_covOK {M : CMat} (hM : M ∈ mats76) : covOK (matRes M) = true :=
  List.all_eq_true.mp mats76_cov M hM

theorem mats76_nonE {M : CMat} (hM : M ∈ mats76) {E : CEnt} (hE : E ∈ M.ents) :
    E.nonE = false := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp mats76_flags M hM) E hE
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem mats76_kill {M : CMat} (hM : M ∈ mats76) {E : CEnt} (hE : E ∈ M.ents) :
    E.kill = [] := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp mats76_flags M hM) E hE
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

end NahmDR.U1S
