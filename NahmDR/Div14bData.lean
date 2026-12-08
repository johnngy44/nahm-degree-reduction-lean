import NahmDR.Div14bC0
import NahmDR.Div14bC1
import NahmDR.Div14bC2
import NahmDR.Div14bC3
import NahmDR.Div14bC4
import NahmDR.Div14bC5
import NahmDR.Div14bC6
import NahmDR.Div14bStr

/-!
# The divided form of `Ψ₃`: the identity

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
The valuation analysis at a centre uses `Ψ₃` in the divided form

  `Ψ₃ = 2652/25 Ψ₁³ + D Ψ₁² U_G + D² Ψ₁ V_G + D³ J₃`,   `U_G = 138/5 A_G`,

with polynomials `V_G` (1068 terms) and `J₃` (28940 terms) in `a, b, d, B, C, X, Y` whose
coefficients are `7`-integral (data). `S3` is `Ψ₃` in the seven variables, the sum of the seven
checked chunks; one compiled run checks the identity (`div3Chk_ok`).
-/

namespace NahmDR.Div14b

open QPoly Calc Univ NahmDR.Div14

/-- The universal `Ψ₃` in the seven variables: the sum of the chunks. -/
def S3 : QPoly :=
  TData.bsum 8 [parsePoly37 k3Str0, parsePoly37 k3Str1, parsePoly37 k3Str2, parsePoly37 k3Str3,
    parsePoly37 k3Str4, parsePoly37 k3Str5, parsePoly37 k3Str6]

def Dq2 : QPoly := mul Dq Dq

def Dq3 : QPoly := mul Dq Dq2

def R1sq : QPoly := mul R1 R1

/-- `2652/25 R₁³ + 138/5 D R₁² A_G + D² R₁ V_G + D³ J₃` (the smaller factor first). -/
def rhs3 : QPoly :=
  add (add (smul (2652 / 25) (mul R1 R1sq)) (smul (138 / 5) (mul Dq (mul AG R1sq))))
    (add (mul Dq2 (mul R1 VG)) (mul Dq3 J3))

/-- **The divided form of `Ψ₃`.** -/
theorem div3Chk_ok : (normalize (padM 37 (sub S3 rhs3))).isEmpty = true := by
  native_decide

/-- The universal `Ψ₃` only involves the variables `0, …, 29`. -/
theorem lenChk3_ok : ((BP.psiLit 3).all fun t => decide (t.1.length ≤ 30)) = true := by
  native_decide

/-- The coefficients of `V_G`, `J₃` are `7`-integral. -/
theorem intChk3_ok : ((VG ++ J3).all fun t => decide (Nat.Coprime 7 t.2.den)) = true := by
  native_decide

end NahmDR.Div14b
