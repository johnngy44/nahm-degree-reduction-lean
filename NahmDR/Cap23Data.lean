import NahmDR.Cap23Defs

/-!
# Section 23.9: the local lengths at the critical points (the computation)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.9. For
the 98 rows of `M23` with `b ≠ 0`: `q_A` splits over `𝔽₇`, every root is excluded or the
critical root, and the first unit coefficient `Pₙ` at the critical point has `n ≤ 5` (counts
`3: 60`, `4: 16`, `5: 6`), with `n = 5` exactly at the six rows (`Cap23Defs.lean`;
`tools/cap23/caps.py` is the python version).
-/

namespace NahmDR

namespace Cap23

theorem capAll_ok : capAll = true := by native_decide

theorem sixChk_ok : sixChk = true := by native_decide

end Cap23

end NahmDR
