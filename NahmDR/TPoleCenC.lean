import NahmDR.TPoleCenDefs

/-!
# The unit census with bound one at the inverse residue `(1, 0, 0)`

The check `matOKu 1 0 0` of `TPoleCenDefs.lean` (Lemma 11.2 (iii)): outside the 15 curve fibres
and the eight fibres of `normFib`, a fibre `(1, 0, 0, J̄, K̄, R̄)` carries at most one
determinant-unit point.
-/

namespace NahmDR.TPoleCen

theorem matu100 :
    matOKu ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) = true := by
  native_decide

end NahmDR.TPoleCen
