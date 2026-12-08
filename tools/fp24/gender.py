"""FP24Der.lean from BP24Der.lean (the derivative of the census, flat pairs)."""
import sys, re
repo = sys.argv[1]
src = open(repo + "/NahmDR/BP24Der.lean", encoding="utf-8").read()
a = src.index("/-- **A root of a support is simple.** -/")
b = src.index("end Jac")
P = src[a:b]
def rep(x, y, cnt=None):
    global P
    n = P.count(x)
    assert n >= 1 and (cnt is None or n == cnt), (x, n)
    P = P.replace(x, y)
rep("(hz : z = 0 ∨ z = 1)", "(hz : z ∈ [1, 2, 3, 4, 5])", 3)
rep("(suppOf z η).1.2.2", "(suppOfF z η).1.2.2.2")
rep("""  have h := List.all_eq_true.mp (List.all_eq_true.mp simpleChk_ok z
    (by rcases hz with rfl | rfl <;> simp)) η hη""",
"""  have h := List.all_eq_true.mp (List.all_eq_true.mp simpleChkF_ok z hz) η hη""", 1)
rep("rcases h with (⟨e, h0⟩ | ⟨e, h1⟩) | ⟨⟨e, hd⟩, -⟩", "rcases h with (⟨e, h0⟩ | ⟨e, h1⟩) | ⟨e, hd⟩", 1)
# census_deriv
rep("""    (hx0 : x ≠ 0) (hx1 : 1 + x ≠ 0) (hW : ∀ W ∈ wedges z η, fev W x = 0 ∧ fdev W x = 0) :
    fdev (suppOfF z η).1.2.2.2 x = 0 := by""",
"""    (hx0 : x ≠ 0) (hx1 : 1 + x ≠ 0) (hxz : x - (z : R) ≠ 0)
    (hW : ∀ W ∈ wedgesF z η, fev W x = 0 ∧ fdev W x = 0) :
    fdev (suppOfF z η).1.2.2.2 x = 0 := by""", 1)
rep("""  have hc := censusChk_ok
  unfold censusChk at hc
  simp only [Bool.and_eq_true] at hc
  have hz' := List.all_eq_true.mp hc.2 z (by rcases hz with rfl | rfl <;> simp)""",
"""  have hc := censusChkF_ok
  unfold censusChkF at hc
  have hz' := List.all_eq_true.mp hc z hz""", 1)
rep("unfold suppOf at hok ⊢", "unfold suppOfF at hok ⊢", 1)
rep("simp only [fev_fnorm, fev_fmul, fev_xpow, fev_fpowX1] at f1 f3",
    "simp only [fev_fnorm, fev_fmul, fev_xpow, fev_fpowX1, fev_fpowXc] at f1 f3", 1)
rep("""  have hS := (mul_eq_zero.mp ((mul_eq_zero.mp f3).resolve_left
    fun h => hx0 (pow_eq_zero_iff'.mp h).1)).resolve_left fun h => hx1 (pow_eq_zero_iff'.mp h).1""",
"""  have hS := (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp f3).resolve_left
    fun h => hx0 (pow_eq_zero_iff'.mp h).1)).resolve_left
    fun h => hx1 (pow_eq_zero_iff'.mp h).1)).resolve_left fun h => hxz (pow_eq_zero_iff'.mp h).1""", 1)
rep("simp only [fdev_fnorm, fdev_fmul, fev_fmul, fev_xpow, fev_fpowX1] at e1 e3",
    "simp only [fdev_fnorm, fdev_fmul, fev_fmul, fev_xpow, fev_fpowX1, fev_fpowXc] at e1 e3", 1)
rep("""  rcases mul_eq_zero.mp e3 with h | h
  · exact absurd (pow_eq_zero_iff'.mp h).1 hx0
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd (pow_eq_zero_iff'.mp h').1 hx1
    · exact h'""",
"""  rcases mul_eq_zero.mp e3 with h | h
  · exact absurd (pow_eq_zero_iff'.mp h).1 hx0
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd (pow_eq_zero_iff'.mp h').1 hx1
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd (pow_eq_zero_iff'.mp h'').1 hxz
      · exact h''""", 1)
# jac_zero
rep("""`n̄₀ jₖ = n̄ₖ j₀`, `jᵢ = w n̄ᵢ' + L̄ᵢ'`, are contradictory at `x ≠ 0, −1`: they would make all the
wedges vanish to second order at `x`, a simple root of the support. -/""",
    """`n̄₀ jₖ = n̄ₖ j₀`, `jᵢ = w n̄ᵢ' + L̄ᵢ'`, are contradictory at `x ≠ 0, −1, c`: they would make all
the wedges vanish to second order at `x`, a simple root of the support. -/""", 1)
rep("""  show fdev (fsub (fmul (colN z ij.1) (rowL z ij.2 η)) (fmul (colN z ij.2) (rowL z ij.1 η))) x = 0""",
    """  show fdev (fsub (fmul (colN z ij.1) (rowL z ij.2 η))
    (fmul (colN z ij.2) (rowL z ij.1 η))) x = 0""", 1)
rep("""    (hx0 : x ≠ 0) (hx1 : 1 + x ≠ 0)
    (hrow :""", """    (hx0 : x ≠ 0) (hx1 : 1 + x ≠ 0) (hxz : x - (z : R) ≠ 0)
    (hrow :""", 1)
rep("colN z", "colNF z")
rep("rowL z", "rowLF z")
rep("colN0_ne hz hx0 hx1", "colN0_ne hz hx0 hxz", 1)
rep("census_root hz hη hx0 hx1 hWz", "census_root hz hη hx0 hx1 hxz hWz", 1)
rep("census_deriv hz hη hx0 hx1 fun", "census_deriv hz hη hx0 hx1 hxz fun", 1)
rep("unfold wedges at hW", "unfold wedgesF at hW", 1)
left = re.findall(r"(\bsuppOf\b|\bwedges z|\bcolN\b|\browL\b|\bcensusChk\b|\bcensusChk_ok\b|\bsimpleChk_ok\b)", P)
assert not left, left
HEAD = '''import NahmDR.BP24Der
import NahmDR.FP24Red

/-!
# The five flat pairs: the derivative of the census

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 24.13 and
24.14 (as `BP24Der.lean` for the boundary pairs): "at each common root, a unit normal derivative
and the squarefree wedge gcd give a nonzero two-equation Jacobian". This file is the algebra over
a domain of characteristic `7`, with no analysis:

* `simpleChkF_ok` (compiled, one evaluation of the census): every support `S_η` is a nonzero
  constant, linear, or quadratic with nonzero discriminant;
* `simple_root`: a root of `S_η` is simple;
* `census_deriv`: where all the wedges and their derivatives vanish at `x ≠ 0, −1, c`, `S_η'`
  vanishes;
* `jac_zero`: the reduced rows and the vanishing of the `2 × 2` Jacobians `n̄₀ jₖ − n̄ₖ j₀` are
  contradictory.

The second part is generated from `BP24Der.lean` by `tools/fp24/gender.py`.
-/

namespace NahmDR

namespace FP

open BP

/-- Every support is a nonzero constant, linear, or quadratic with nonzero discriminant. -/
def simpleChkF : Bool :=
  [1, 2, 3, 4, 5].all fun c => dirsB.all fun η =>
    let S := (suppOfF c η).1.2.2.2
    (S == [S.getD 0 0] && S.getD 0 0 % 7 != 0) ||
      (S == [S.getD 0 0, S.getD 1 0] && S.getD 1 0 % 7 != 0) ||
      (S == [S.getD 0 0, S.getD 1 0, S.getD 2 0] &&
        (S.getD 1 0 * S.getD 1 0 + 3 * (S.getD 0 0 * S.getD 2 0)) % 7 != 0)

theorem simpleChkF_ok : simpleChkF = true := by
  native_decide

end FP

end NahmDR

noncomputable section

namespace NahmDR.FP

open NahmDR.BP

section Fdev

variable {R : Type*} [CommRing R] [CharP R 7]

theorem fdev_rowL (z i η0 η1 η2 η3 : ℕ) (x : R) :
    fdev (rowLF z i [η0, η1, η2, η3]) x =
      (η0 : R) * fdev (toF (shiftF z) (fLa z i)) x +
        (η1 : R) * fdev (toF (shiftF z) (fLb z i)) x +
        ((η2 : R) * fdev (toF (shiftF z) (fLR z i)) x +
          (η3 : R) * fdev (toF (shiftF z) (fK z i)) x) := by
  show fdev (fadd (fadd (fscale η0 (toF (shiftF z) (fLa z i)))
      (fscale η1 (toF (shiftF z) (fLb z i))))
    (fadd (fscale η2 (toF (shiftF z) (fLR z i))) (fscale η3 (toF (shiftF z) (fK z i))))) x = _
  rw [fdev_fadd, fdev_fadd, fdev_fadd, fdev_fscale, fdev_fscale, fdev_fscale, fdev_fscale]

end Fdev

/-! ## Simple roots, and the Jacobian -/

section Jac

variable {R : Type*} [CommRing R] [IsDomain R] [CharP R 7]

'''
open(sys.argv[2], "w", encoding="utf-8").write(HEAD + P + "end Jac\n\nend NahmDR.FP\n")
