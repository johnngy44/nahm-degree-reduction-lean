import NahmDR.Sec161L1
import NahmDR.Sec16HRep

/-!
# Theorem 16.3: the finite checks at the representatives

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 16.1–16.4.
The residue forms at the zero-matrix representatives are `c X² Y² G` modulo `7` for some `c ≠ 0`
(`chk_onc_*`: `onCurveChk`, `onCurveH`), and the isolated off-curve points of the twelve
first-locus and three second-locus representatives are at most `4 - k` (`chk_iso_*`: `isoChk`).
All by `native_decide`.
-/

namespace NahmDR.Sec16.T163

/-! ## The residue checks of the representatives -/

theorem chk_onc_ZC : ∃ c : ZMod 7, c ≠ 0 ∧ onCurveChk 0 0 0 c gXYXY = true := by native_decide

theorem chk_onc_L3a : ∃ c : ZMod 7, c ≠ 0 ∧ onCurveChk 0 1 0 c gXYXY = true := by native_decide

theorem chk_onc_L3b : ∃ c : ZMod 7, c ≠ 0 ∧ onCurveChk 2 6 6 c gXYXY = true := by native_decide

theorem chk_onc_L3c : ∃ c : ZMod 7, c ≠ 0 ∧ onCurveChk 3 5 4 c gXYXY = true := by native_decide

theorem chk_onc_L4 : ∃ c : ZMod 7, c ≠ 0 ∧ onCurveChk 1 1 0 c gXYXY = true := by native_decide

theorem chk_onc_HS0 : ∃ c : ZMod 7, c ≠ 0 ∧ onCurveH 4 4 0 c (gA ((5 : ℕ) : ZMod 7)) = true := by
  native_decide

theorem chk_onc_HS4 : ∃ c : ZMod 7, c ≠ 0 ∧ onCurveH 4 4 4 c (gA ((3 : ℕ) : ZMod 7)) = true := by
  native_decide

theorem chk_onc_HS3 : ∃ c : ZMod 7, c ≠ 0 ∧ onCurveH 4 4 3 c (gA ((0 : ℕ) : ZMod 7)) = true := by
  native_decide

theorem chk_iso_10 : isoChk 0 1 1 1 0 5 gX1 g01 0 = true := by native_decide
theorem chk_iso_11 : isoChk 0 1 1 1 2 0 gX1 g01 0 = true := by native_decide
theorem chk_iso_12 : isoChk 0 1 1 1 3 6 gX1 g01 0 = true := by native_decide
theorem chk_iso_13 : isoChk 0 1 1 1 4 6 gX1 g01 2 = true := by native_decide
theorem chk_iso_15 : isoChk 0 1 2 1 0 5 gX1 g01 0 = true := by native_decide
theorem chk_iso_16 : isoChk 0 1 2 1 1 0 gX1 g01 0 = true := by native_decide
theorem chk_iso_17 : isoChk 0 1 2 1 3 2 gX1 g01 0 = true := by native_decide
theorem chk_iso_18 : isoChk 0 1 2 1 4 2 gX1 g01 0 = true := by native_decide
theorem chk_iso_20 : isoChk 0 1 3 1 0 5 gX1 g01 0 = true := by native_decide
theorem chk_iso_21 : isoChk 0 1 3 1 1 4 gX1 g01 0 = true := by native_decide
theorem chk_iso_22 : isoChk 0 1 3 1 4 3 gX1 g01 0 = true := by native_decide
theorem chk_iso_23 : isoChk 0 1 3 1 5 1 gX1 g01 0 = true := by native_decide
theorem chk_iso_14 : isoChk 0 1 1 2 4 6 gX1 g01 0 = true := by native_decide
theorem chk_iso_19 : isoChk 0 1 2 2 5 6 gX1 g01 0 = true := by native_decide
theorem chk_iso_24 : isoChk 0 1 3 2 6 4 gX1 g01 0 = true := by native_decide

end NahmDR.Sec16.T163
