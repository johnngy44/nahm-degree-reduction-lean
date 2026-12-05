import NahmDR.Seg24Defs

/-!
# Section 24.6: the truncated `P₂`, `P₃` at a deep point are the segment forms

`deepChk_two`, `deepChk_three` (`native_decide`; about `40,000` and `500,000` products of
terms). See `Seg24Defs.lean`.
-/

namespace NahmDR

namespace Seg24

theorem deepChk_two : deepChk 2 = true := by native_decide

theorem deepChk_three : deepChk 3 = true := by native_decide

end Seg24

end NahmDR
