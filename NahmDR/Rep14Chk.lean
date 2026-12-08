import NahmDR.Rep14Defs
import NahmDR.Graph7

/-!
# Row U1.repeated.int: the finite checks (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14 and
Appendix B.2: the 22 uncovered residues of the repeated-root stratum are those of `rep22`, the
words of moves take their fibres to fibres of the two representatives (`transOK22`), and at each
of them the centre has cap at most five with five centre places excluded by the norms
(`poleOK22`).
-/

namespace NahmDR.Rep14

theorem transOK22_ok : transOK22 = true := by native_decide

theorem poleOK22_ok : poleOK22 = true := by native_decide

theorem rep22_cover :
    (Graph7.allV.filter fun v => decide (v ∉ Graph7.coveredList ∧ Graph7.repeatedStratum v)).all
      (fun v => decide (v ∈ rep22)) = true := by
  native_decide

theorem mixEnts_lt : ∀ M ∈ Mix14.mixEnts, M.a < 7 ∧ M.b < 7 ∧ M.d < 7 ∧ M.B < 7 ∧ M.C < 7 ∧
    M.h1 = 0 ∧ M.h0 = 340 := by
  decide

end NahmDR.Rep14
