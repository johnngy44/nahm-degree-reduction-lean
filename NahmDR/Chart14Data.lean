import NahmDR.Chart14Defs
import NahmDR.Div14bStr

/-!
# The chart at a centre: the compiled checks

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.4.

* `chartR_ok`, …: the charts of `R₁ = Ψ₁` (degree `3` in `Y`), `J₂` (`4`), `A_G` (`2`), `V_G` (`4`),
  `J₃` (`6`) are integral (`Chart14a.chartOK`).
* `rho00_chk`, `rho10_chk`: the jets `J_{0,0}`, `J_{1,0}` of `h³R` are `(5/24) q(H)²` and
  `(5/12) q(H) q'(H)` (on `D = 0`, `h³R(h - a, b²/h - d) = (5/24) q(h)²`).
-/

namespace NahmDR.Chart14

open QPoly Calc Univ

theorem chartR_ok : chartOK 3 Div14.R1 = true := by native_decide

theorem chartJ2_ok : chartOK 4 Div14.J2 = true := by native_decide

theorem chartAG_ok : chartOK 2 Div14.AG = true := by native_decide

theorem chartVG_ok : chartOK 4 Div14b.VG = true := by native_decide

theorem chartJ3_ok : chartOK 6 Div14b.J3 = true := by native_decide

/-- `J_{0,0}(h³R) = (5/24) q(H)²`. -/
theorem rho00_chk :
    (normalize (Div14.padM 40 (sub (jet 3 0 0 Div14.R1) (smul (5 / 24) (mul qP qP))))).isEmpty =
      true := by
  native_decide

/-- `J_{1,0}(h³R) = (5/12) q(H) q'(H)`. -/
theorem rho10_chk :
    (normalize (Div14.padM 40 (sub (jet 3 0 1 Div14.R1) (smul (5 / 12) (mul qP dqP))))).isEmpty =
      true := by
  native_decide

end NahmDR.Chart14
