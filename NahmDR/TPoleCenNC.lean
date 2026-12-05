import NahmDR.TPoleCenNDefs

/-!
# The eight fibres with a quadratic unit point at the inverse residue `(1, 0, 0)`

The checks `matOKn` of `TPoleCenNDefs.lean`: at `(1, 0, 0)` the fibres `J̄ ∈ {3, 4}`,
`K̄ ∈ {0, 1}` carry at most two determinant-unit points, whose coordinate `X` is a root of
`X² + 5X + 3` (`R̄ = 2`), respectively of `X² + 4X + 5` (`R̄ = 4`).
-/

namespace NahmDR.TPoleCen

theorem matn100_2 :
    matOKn (nq 5 3) 2 ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) = true := by
  native_decide

theorem matn100_4 :
    matOKn (nq 4 5) 4 ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) = true := by
  native_decide

end NahmDR.TPoleCen
