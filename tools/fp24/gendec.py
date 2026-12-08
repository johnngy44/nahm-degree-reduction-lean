"""FP24Dec.lean from BP24Dec.lean (the decomposition for a family of places, flat pairs)."""
import sys
repo = sys.argv[1]
src = open(repo + "/NahmDR/BP24Dec.lean", encoding="utf-8").read()
body = src.split("namespace NahmDR.BP\n")[1].split("end NahmDR.BP")[0]
P = body
def rep(a, b, cnt=None):
    global P
    n = P.count(a)
    assert n >= 1 and (cnt is None or n == cnt), (a, n)
    P = P.replace(a, b)
rep("(add (mul (ellL z) (ellL z)) (xL 6))", "(add (mul (ellLF z) (ellLF z)) (xL 6))", 1)
rep("(add (ellL z) (xL 7))", "(add (ellLF z) (xL 7))", 1)
rep("(bpL z)", "(ellLF z)", 1)
rep("(hz : z = 0 ∨ z = 1)", "(hz : z ∈ [1, 2, 3, 4, 5])", 1)
rep("u * τ * (X n ^ (4 * (i + 1)))⁻¹", "τ * (X n ^ (4 * (i + 1)))⁻¹", 2)
rep("kbar (i + 1) (baseE z i)", "kbarF (i + 1) (baseEF z i)", 2)
rep("(linE z i (KA (i + 1))).1", "(linEF z i (KA (i + 1))).1", 1)
rep("val_linK z", "val_linKF z", 1)
rep(") sR * ", ") sRF * ", 2)
rep("(sDel z)", "(sDelF z)", 6)
rep("(e0x z).1", "(e0xF z).1", 1)
rep("val_e0x z", "val_e0xF z", 1)
rep("""  have hrint : intOK (linPre z i (KA (i + 1))) = true := by
    by_cases h0 : i = 0
    · exact (hE0 h0).2
    · unfold linPre; rw [if_neg h0]; exact hLint""",
"""  have hrint : intOK (linPreF z i (KA (i + 1))).1 = true := by
    by_cases h0 : i = 0
    · exact (hE0 h0).2
    · rw [linPre_fst _ h0]; exact hLint""", 1)
rep("set r := linPre z i (KA (i + 1)) with hr", "set r := (linPreF z i (KA (i + 1))).1 with hr", 1)
import re
left = re.findall(r"\b(ellL|bpL|sDel|sR|e0x|linPre|linE|linK|baseE|kbar|val_linK|val_e0x)\b", P)
assert not left, left
HEAD = '''import NahmDR.FP24Loc

/-!
# The five flat pairs: the decomposition for a family of places

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 24.13 and
24.14 (as Section 24.18 for the boundary pairs, `BP24Dec.lean`). The proof of the local
approximation (`Place.local_approx`) writes the error of the first-order approximation at a place
as the error at its base point plus differences of three remainders between the place and its
base point. Here the same identity is proved for a family of places with the same
`t, u, τ, εa, εb, εR` (`decomp`), **with the same three remainders for all the places**. This is
what the uniqueness of the lift needs: two places are then compared through four points.

Generated from `BP24Dec.lean` by `tools/fp24/gendec.py`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.BP

namespace NahmDR.FP
'''
open(sys.argv[2], "w", encoding="utf-8").write(HEAD + P + "end NahmDR.FP\n")
