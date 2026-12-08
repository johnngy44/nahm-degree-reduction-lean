"""FP24Tay.lean from BP24Tay.lean (the Taylor expansion of the reduced rows, flat pairs)."""
import sys, re
repo = sys.argv[1]
src = open(repo + "/NahmDR/BP24Tay.lean", encoding="utf-8").read()
a = src.index("/-! ## The Jacobian of the shifted rows -/")
b = src.index("end JacSh") + len("end JacSh\n")
c = src.index("/-! ## The reduced rows over `C7` -/")
d = src.index("end NahmDR.BP")
P = src[a:b] + "\n" + src[c:d]
def rep(x, y, cnt=None):
    global P
    n = P.count(x)
    assert n >= 1 and (cnt is None or n == cnt), (x, n)
    P = P.replace(x, y)
rep("(hz : z = 0 ∨ z = 1)", "(hz : z ∈ [1, 2, 3, 4, 5])", 4)
# fev_shN0_ne, jac_sh
rep("""{x : R} (hx0 : x ≠ 0) (hx1 : 1 + x ≠ 0)
    (e : ℕ) : fev (List.replicate e 0 ++ toF (shiftZ z) (litN z 0)) x ≠ 0 := by""", """{x : R} (hx0 : x ≠ 0)
    (hxz : x - (z : R) ≠ 0) (e : ℕ) :
    fev (List.replicate e 0 ++ toF (shiftZ z) (litN z 0)) x ≠ 0 := by""", 1)
rep("(colN0_ne hz hx0 hx1)", "(colN0_ne hz hx0 hxz)", 1)
rep("""    {x w : R} (hx0 : x ≠ 0) (hx1 : 1 + x ≠ 0)
    (hrow :""", """    {x w : R} (hx0 : x ≠ 0) (hx1 : 1 + x ≠ 0) (hxz : x - (z : R) ≠ 0)
    (hrow :""", 1)
rep("refine jac_zero hz hη hx0 hx1 hrow fun k hk => ?_",
    "refine jac_zero hz hη hx0 hx1 hxz hrow fun k hk => ?_", 1)
rep("shiftZ_ge hz", "shiftF_ge hz", 1)
rep("shiftZ z", "shiftF z")
for o, n in [("litN", "fN"), ("litK", "fK"), ("litLa", "fLa"), ("litLb", "fLb"), ("litLR", "fLR")]:
    rep(o + " z", n + " z")
rep("colN z", "colNF z")
rep("rowL z", "rowLF z")
rep("kbar (i + 1) (baseE z i)", "kbarF (i + 1) (baseEF z i)")
rep("(linE z i (KA (i + 1))).1", "(linEF z i (KA (i + 1))).1")
rep("u * τ * (X ^ (4 * (i + 1)))⁻¹", "τ * (X ^ (4 * (i + 1)))⁻¹", 2)
rep("Csm z i η0 η1 η2 η3 c (u * τ) ea eb eR X", "Csm z i η0 η1 η2 η3 c τ ea eb eR X", 1)
rep("linear_combination (-(p * HN)) * h2 + (u * τ * p * HK) * h1",
    "linear_combination (-(p * HN)) * h2 + (τ * p * HK) * h1", 1)
left = re.findall(r"(\bshiftZ\b|\blit\w+|\bcolN\b|\browL\b|\bkbar\b|\bbaseE\b|\blinE\b|u \* τ)", P)
assert not left, left
HEAD = '''import NahmDR.BP24Tay
import NahmDR.FP24Res
import NahmDR.FP24Der

/-!
# The five flat pairs: the Taylor expansion of the reduced rows

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 24.13 and
24.14 (as `BP24Tay.lean` for the boundary pairs): the analytic half of the uniqueness of the
lift. The general tools (`dval`, `norm_taylor`, `bsm_bound`, `csm_bound`, `tred_bound`, `elim_dq`,
`elim_jac`, `horner_O7'`) are those of `BP24Tay.lean`.

* `mainE_split`: at a place, with `p = (εa, εb, εR, τ) ≈ c · η`, the main part of the equation
  `Eᵢ` is `c · Tred + Bsm + Csm`, where
  `Tred = X^{e₀}(η_ρ P_K + (Q/c) P_N + η_a P_a + η_b P_b + η_R P_R)` is the reduced row and
  `Bsm`, `Csm` collect the terms divisible by `7` and the errors of the direction.
* `tred_taylor`: the first-order expansion of `Tred` in `(X, Q/c)`.
* `jac_sh`: the Jacobian relations for the rows multiplied by `X^{e₀}` are contradictory
  (`jac_zero` after removing the unit `X^{e₀}`).

Generated from `BP24Tay.lean` by `tools/fp24/gentay.py`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.BP

namespace NahmDR.FP

'''
open(sys.argv[2], "w", encoding="utf-8").write(HEAD + P + "end NahmDR.FP\n")
