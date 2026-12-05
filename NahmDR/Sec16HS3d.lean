import NahmDR.Sec16H

/-!
# The flat direction of `(0, 0, 0, 4, 4, 3)` at the second normal order

For the seven lifts `e_r` of the residue of `(r - 1/12)/7`: the base point
`(7, 42, 7, 1/2 + 14, 1/2 + 14, 1/12 + 7 e_r)`, the curve `Y = -X + 7 z X²` with `z ≡ 3 e_r`,
`u = 49`: phase A, and the third row is a product of units (`famAll3`). So there is no place.
-/

namespace NahmDR.Sec16

theorem famAll3_HS3d :
    (List.range 7).all (fun er => famAll3 49 false (famHS3 1 6 1 2 2 er (3 * er % 7))) = true := by
  native_decide

end NahmDR.Sec16
