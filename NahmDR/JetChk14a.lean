import NahmDR.Cen14JDefs
import NahmDR.Chart14Defs
import NahmDR.Div14bStr

/-!
# The jet census data: the checks for `R₁`, `J₂`, `A_G`, `V_G` (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
The split data of `Cen14JStr` represent the chart jets (`Chart14a.jet`) of `h³R₁`, `h⁴J₂`, `h²A_G`,
`h⁴V_G`, and the jets of Lemma 14.3 that vanish modulo `7` are divisible by `7`:

* `chkR_ok`: `ρ₂₀, ρ₃₀, ρ₀₁, ρ₁₁`;
* `chkJ2_ok`: `j₂₀, j₃₀, j₀₁, j₁₁`, `M₂ = j₀₀/7` (split), `j₁₀/7` integral;
* `chkAG_ok`: `α₁₀`, `α₀₀/7` integral;
* `chkVG_ok`: `v₂₀, v₀₁`, `v₀₀/7`, `v₁₀/7` integral.

Each check computes the two charts `chartP j 0 F`, `chartP j 1 F` once.
-/

namespace NahmDR.Cen14J

open NahmDR.QPoly NahmDR.Univ NahmDR.Res14 NahmDR.Chart14

def chkR : Bool :=
  let P0 := chartP 3 0 Div14.R1
  let P1 := chartP 3 1 Div14.R1
  splitChk (groupAt 38 2 P0) gR20 && splitChk (groupAt 38 3 P0) gR30 &&
    splitChk (groupAt 38 0 P1) gR01 && splitChk (groupAt 38 1 P1) gR11

def chkJ2 : Bool :=
  let P0 := chartP 4 0 Div14.J2
  let P1 := chartP 4 1 Div14.J2
  splitChk (groupAt 38 2 P0) gJ20 && splitChk (groupAt 38 3 P0) gJ30 &&
    splitChk (groupAt 38 0 P1) gJ01 && splitChk (groupAt 38 1 P1) gJ11 &&
    splitChk (smul (1 / 7) (groupAt 38 0 P0)) gM2 && intB (smul (1 / 7) (groupAt 38 1 P0))

def chkAG : Bool :=
  let P0 := chartP 2 0 Div14.AG
  splitChk (groupAt 38 1 P0) gA10 && intB (smul (1 / 7) (groupAt 38 0 P0))

def chkVG : Bool :=
  let P0 := chartP 4 0 Div14b.VG
  let P1 := chartP 4 1 Div14b.VG
  splitChk (groupAt 38 2 P0) gV20 && splitChk (groupAt 38 0 P1) gV01 &&
    intB (smul (1 / 7) (groupAt 38 0 P0)) && intB (smul (1 / 7) (groupAt 38 1 P0))

theorem chkR_ok : chkR = true := by native_decide

theorem chkJ2_ok : chkJ2 = true := by native_decide

theorem chkAG_ok : chkAG = true := by native_decide

theorem chkVG_ok : chkVG = true := by native_decide

end NahmDR.Cen14J
