import re
src = open("/home/claude/nahm_degree_reduction_lean/NahmDR/BP24Pt.lean", encoding="utf-8").read()
body = src.split("/-! ## The data of a place -/")[1].split("end NahmDR.BP")[0]
blocks = body.strip("\n").split("\n\n")
def key(b):
    for l in b.split("\n"):
        if l.startswith(("theorem ", "def ", "structure ", "section ", "end ", "namespace ", "variable ", "include ", "/-!")):
            return l
    return b.split("\n")[0]
custom = {
 "def ell ": "/-- `ℓ = u + z`. -/\ndef ell (z : ℕ) (u : C7) : C7 := u + (z : C7)",
 "def tauB ": "/-- `τB = ℓ = u + z`. -/\ndef tauB (z : ℕ) (u τ : C7) : C7 := u + (z : C7)",
 "def ptA ": None, "def ptL ": None, "def ptZ ": None, "def yP ": None,
 "theorem eval_ellL ": "theorem eval_ellL (w : ℕ → C7) (z : ℕ) : eval w (ellLF z) = ell z (w 2) := by\n  unfold ellLF ell\n  rw [eval_add, eval_xL, eval_cL, map_natCast]",
 "theorem eval_bpL ": "theorem eval_bpL (w : ℕ → C7) (z : ℕ) : eval w (ellLF z) = tauB z (w 2) (w 3) := eval_ellL w z",
 "theorem eval_ellZ ": "theorem eval_ellZ (w : ℕ → C7) (z : ℕ) : eval w (ellF z) = ell z (w 1) := by\n  unfold ellF ell\n  rw [eval_add, eval_xZ, eval_cZ, map_natCast]",
 "theorem eval_bpZ ": "theorem eval_bpZ (w : ℕ → C7) (z : ℕ) : eval w (ellF z) = tauB z (w 1) (w 2) := eval_ellZ w z",
 "theorem eval_sR ": "theorem eval_sR : eval (wL z t u τ X Q ea eb eR) sRF = 1 / 2 + eR := by\n  simp only [sRF, eval_add, eval_xL, eval_cL, wL8]\n  have h1 : algebraMap ℚ C7 (1 / 2) = 1 / 2 := by simp\n  rw [h1]",
 "theorem eval_sRs ": None,
 "theorem hl1 ": "theorem hl1 : ‖ell z u‖ ≤ 1 := nle_add' P.hu1 (FlatExtra.norm_nat_le z)",
 "theorem hB1 ": "theorem hB1 : ‖tauB z u τ‖ ≤ 1 := nle_add' P.hu1 (FlatExtra.norm_nat_le z)",
}
out = []
seen = set()
for b in blocks:
    k = key(b)
    hit = [c for c in custom if k.startswith(c)]
    if hit:
        seen.add(hit[0])
        if custom[hit[0]] is not None: out.append(custom[hit[0]])
        continue
    out.append(b)
assert seen == set(custom), set(custom) - seen
txt = "\n\n".join(out)
reps = [("ChartZ", "ChartF"), ("sDel z", "sDelF z"), ("[sDel,", "[sDelF,"),
        ("huτ : ‖u * τ‖ ≤ s", "hτs : ‖τ‖ ≤ s"), ("huτ := P.huτ", "hτs := P.hτs"),
        ("**A place of a boundary pair**, with the sizes `μ` (of `t, u, τ`) and `s` (of the\nfirst-order variables and of `uτ`).",
         "**A place of a flat pair**, with the sizes `μ` (of `t, u, τ`) and `s` (of the first-order\nvariables and of `τ`)."),
        ]
for a, b in reps:
    assert a in txt, a
    txt = txt.replace(a, b)
assert "rw [eval_bpZ]" in txt
for bad in ["sRs", "split_ifs", "bpZ z", "bpL z", "ellL z", "ellZ z", "huτ"]:
    assert bad not in txt, bad
head = '''import NahmDR.BP24Pt
import NahmDR.FP24Base
import NahmDR.FP24Lin

/-!
# The five flat pairs: the points of a place

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections
24.13–24.14. This is `BP24Pt.lean` for the family `ℓ = τB = u + z` (`z = 1, …, 5`): a place of a
flat pair has `X` and `X − ℓ` units (the second because the point is not soft), `t, u, τ` of
size at most `μ < 1`, and `Q, εa, εb, εR` and `τ` of size at most `s ≤ μ`. Its three points are
the point `vA` of `KA`, the point `wL` of the first-order computation and the point `wB` of
the base; `ptA`, `ptL`, `ptZ`, `yP` and the norm lemmas are those of `BP24Pt.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.BP

namespace NahmDR.FP

/-! ## The data of a place -/

'''
open("FP24Pt.lean", "w", encoding="utf-8").write(head + txt + "\n\nend NahmDR.FP\n")
L = (head + txt).split("\n"); print(len(L), max(len(l) for l in L))
