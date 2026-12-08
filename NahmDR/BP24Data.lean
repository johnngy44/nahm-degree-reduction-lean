import NahmDR.BP24Lit

/-!
# The boundary pairs: the checks of the computations

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections
24.17–24.18. One compiled run (`native_decide`, about eighty minutes; `BP24Probe` has the
timings) checks:

* `KA j` (`j = 1, …, 4`) has all its terms of weight exactly `2j`, and its flag;
* for `z = 0, −1` and `i = 0, …, 3`: every term of the base contains `t^{2j} u τ`, the base is
  `7`-integral, and its `uτ`-coefficient modulo `7` is `litK z i`;
* the first-order part has its flag, and its coefficients of `Q, εa, εb, εR` modulo `7` are
  `litN, litLa, litLb, litLR`.
-/

namespace NahmDR

namespace BP

open Calc QPoly Univ Univ5 Deriv7 Soft24

/-- The checks for one boundary pair and one equation. -/
def eqChk (z i : ℕ) (K : QPoly × Bool) : Bool :=
  let B := baseE z i
  let L := linE z i K
  baseOK (i + 1) B && intOK B && colK (i + 1) B == litK z i && L.2 &&
    colL 5 L.1 == litN z i && colL 6 L.1 == litLa z i && colL 7 L.1 == litLb z i &&
    colL 8 L.1 == litLR z i

/-- All the checks. -/
def bpChk : Bool :=
  [0, 1, 2, 3].all fun i =>
    let K := KA (i + 1)
    K.2 && ordOK (i + 1) K.1 && eqChk 0 i K && eqChk 1 i K

theorem bpChk_ok : bpChk = true := by
  native_decide

end BP

end NahmDR
