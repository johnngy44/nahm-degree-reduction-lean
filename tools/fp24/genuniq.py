"""FP24Uniq.lean from BP24Uniq.lean (uniqueness of the lift, flat pairs)."""
import sys, re
repo = sys.argv[1]
src = open(repo + "/NahmDR/BP24Uniq.lean", encoding="utf-8").read()
a = src.index("section Uniq")
d = src.index("end NahmDR.BP")
P = src[a:d]
def rep(x, y, cnt=None):
    global P
    n = P.count(x)
    assert n >= 1 and (cnt is None or n == cnt), (x, n)
    P = P.replace(x, y)
rep("(hz : z = 0 ∨ z = 1)", "(hz : z ∈ [1, 2, 3, 4, 5])", 3)
rep("bsm_bound hs hrh P.huτ (le_of_eq hA')", "bsm_bound hs hrh P.hτs (le_of_eq hA')", 1)
rep("(hρ : ‖u * τ - c * (η3 : C7)‖ < s)", "(hρ : ‖τ - c * (η3 : C7)‖ < s)", 2)
rep("litN z", "fN z")
rep("colN z i", "colNF z i", 1)
rep("rowL z i", "rowLF z i", 1)
rep("shiftZ z", "shiftF z", 1)
rep("""    have hx1 : 1 + res (oc X hX1) ≠ 0 := one_add_res_ne (XO := oc X hX1) rfl h1X
""", """    have hx1 : 1 + res (oc X hX1) ≠ 0 := one_add_res_ne (XO := oc X hX1) rfl h1X
    have hxz : res (oc X hX1) - (z : k7) ≠ 0 := res_sub_ne P (XO := oc X hX1) rfl
""", 1)
rep("exact fev_shN0_ne hz hx0 hx1 _", "exact fev_shN0_ne hz hx0 hxz _", 1)
rep("refine jac_sh hz hη hx0 hx1 hrow (shiftF z - 50) fun k hk => ?_",
    "refine jac_sh hz hη hx0 hx1 hxz hrow (shiftF z - 50) fun k hk => ?_", 1)
rep("/-- **Uniqueness of the lift** (Lemma 24.7).", "/-- **Uniqueness of the lift** (as Lemma 24.7).", 1)
left = re.findall(r"(\bshiftZ\b|\blit\w+|\bcolN\b|\browL\b|\bkbar\b|\bbaseE\b|\blinE\b|u \* τ|huτ)", P)
assert not left, left
HEAD = '''import NahmDR.BP24Uniq
import NahmDR.FP24Tay
import NahmDR.FP24Two

/-!
# The five flat pairs: uniqueness of the lift

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 24.13 and
24.14 (as Lemma 24.7 for the boundary pairs, `BP24Uniq.lean`): "At each common root, a unit
normal derivative and the squarefree wedge gcd give a nonzero two-equation Jacobian in `(h, w)`.
Hensel lifting gives at most one point over the unramified extension of the residue degree."

Two places of a flat pair with the same parameters `(t, u, τ, εa, εb, εR)`, where the four
normalized equations vanish, and whose coordinates `X`, `X'` have the same residue, coincide
(`lift_unique`). The proof compares the two places:

* `two_point` (the second-order remainders at two places) and `mainE_split` give
  `‖Tred(X', Q'/c) − Tred(X, Q/c)‖ < r̂` for the reduced rows, `r̂ = max(‖X' − X‖, ‖Q' − Q‖ / s)`;
* the Taylor expansion (`tred_taylor`) turns this into `‖Δq · Nᵢ + ΔX · Jᵢ‖ < r̂` (`lin_two`);
* the normal derivative `N₀` is a unit (`X̄ ≠ 0, c`), so `‖Δq‖ ≤ ‖ΔX‖`, and then all the
  Jacobians `N₀ Jₖ − Nₖ J₀` are in the open disc, which contradicts `jac_sh` (a root of a
  support is simple).

Generated from `BP24Uniq.lean` by `tools/fp24/genuniq.py`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.BP

namespace NahmDR.FP

'''
open(sys.argv[2], "w", encoding="utf-8").write(HEAD + P + "end NahmDR.FP\n")
