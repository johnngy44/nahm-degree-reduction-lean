import NahmDR.Wt22Defs

/-!
# The weighted forms of Section 22.2: the computation

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.2. One
run of compiled code (`native_decide`) computes, for `j = 1, 2, 3, 4`, the universal `Ψⱼ`, its
chart `h^{3j} Ψⱼ(U/D, V/D)` at a determinant-nonunit place, the normal forms of the chart and of
`Cⱼ(L, T, W)`, and checks that their difference `Eⱼ` is `7`-integral with only terms of weight at
least `2j + 1`, each containing `D` and of degree at most `j + 1` in `U, V` (`Wt22Defs.wtChk`).
`Wt22.lean` turns the checks into the identity `h^{3j} Ψⱼ = Cⱼ(L, T, W) + Eⱼ` and the bound for
`Eⱼ`. `tools/wt22/` has the python-flint version.
-/

namespace NahmDR

namespace Wt22

/-- The substitution of the chart replaces the right variables, by `7`-integral polynomials. -/
theorem baseW_ok : baseW = true := by native_decide

/-- The weighted identities for `Ψ₁, …, Ψ₄`. -/
theorem wtChk_all : ([1, 2, 3, 4].all wtChk) = true := by native_decide

theorem wtChk_ok {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) : wtChk j = true :=
  List.all_eq_true.mp wtChk_all j hj

end Wt22

end NahmDR
