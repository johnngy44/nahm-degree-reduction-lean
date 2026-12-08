import NahmDR.Cen14JDefs
import NahmDR.Chart14Defs
import NahmDR.Div14bStr

/-!
# The jet census data: the checks for `J₃` (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
The split data of `Cen14JStr` represent the chart jets `k₂₀, k₃₀, k₀₁, k₁₁` of `h⁶J₃`, the
quotient `M₃ = (k₀₀ - q G₃)/7` and `G₃` (Lemma 14.3: `k₀₀ ≡ q G₃` modulo `7`), and
`(k₁₀ - q' G₃ - q ∂G₃/∂H)/7` is integral (`chkJ3_ok`; the charts are computed once).
-/

namespace NahmDR.Cen14J

open NahmDR.QPoly NahmDR.Univ NahmDR.Res14 NahmDR.Chart14

def chkJ3 : Bool :=
  let P0 := chartP 6 0 Div14b.J3
  let P1 := chartP 6 1 Div14b.J3
  splitChk (groupAt 38 2 P0) gK20 && splitChk (groupAt 38 3 P0) gK30 &&
    splitChk (groupAt 38 0 P1) gK01 && splitChk (groupAt 38 1 P1) gK11 &&
    splitChk (smul (1 / 7) (sub (groupAt 38 0 P0) (mul qP G3P))) gM3 && splitChk G3P gG3 &&
    intB (smul (1 / 7) (sub (sub (groupAt 38 1 P0) (mul dqP G3P)) (mul qP G3HP)))

theorem chkJ3_ok : chkJ3 = true := by native_decide

end NahmDR.Cen14J
