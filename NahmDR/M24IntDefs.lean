import NahmDR.M24Defs

/-!
# The certificate of Lemma 15.9: the definitions

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 15.9. For
integral shifts take `q = 1`, `U = B`, `V = C` in the chart of `M24Defs.lean`. The polynomial
`M4 = N4/t²` is

  `36 z³ (1 + z)² w² q² + Rem3`,

and every term of `Rem3` contains `w³` or one of `t, ε, S`, or has a coefficient divisible by `7`
(`chk3`). `M24IntData.lean` evaluates the check and `M24Int.lean` uses it.
-/

namespace NahmDR

namespace M24

open QPoly Deriv7 Deep22

/-- `36 z³ (1 + z)² w² q²`. -/
def Lead3 : QPoly :=
  smul 36 (prodL [zP, zP, zP, add (c8 1) zP, add (c8 1) zP, wP, wP, qP, qP])

def Rem3 : QPoly := sub M4 Lead3

/-- `w³`, `t`, `ε`, `S`. -/
def specs3 : List (ℕ × ℕ × ℕ × ℕ) := [(1, 3, 0, 0), (2, 1, 0, 0), (3, 1, 0, 0), (4, 1, 0, 0)]

/-- Every term of `p` contains one of the products or has a coefficient divisible by `7`. -/
def allS7 (specs : List (ℕ × ℕ × ℕ × ℕ)) (p : QPoly) : Bool :=
  p.all fun t => okS specs t.1 || small7 t

def chk3 : Bool := intOK Rem3 && allS7 specs3 Rem3

end M24

end NahmDR
