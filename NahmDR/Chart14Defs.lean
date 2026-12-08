import NahmDR.Chart14a

/-!
# The determinant cubic in the chart variables

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.4.
`qP = q(H)` and `dqP = q'(H)` as polynomials in `a, b, d, H` (variables `30, 31, 32, 35`), for the
compiled checks of the jets (`Chart14Data`, `JetChk14a`, `JetChk14b`).
-/

namespace NahmDR.Chart14

open QPoly Calc Univ

/-- `q(H)`, variables `30, 31, 32, 35`. -/
def qP : QPoly :=
  let A := var 40 30
  let Bq := var 40 31
  let Dq := var 40 32
  let Hq := var 40 35
  sub (add (sub (mul (mul Dq (sub Dq (const 40 1))) (pow 40 Hq 3))
    (mul (mul (mul Bq Bq) (sub (add Bq (smul 2 Dq)) (const 40 1))) (pow 40 Hq 2)))
    (mul (mul (pow 40 Bq 3) (sub (add (smul 2 A) Bq) (const 40 1))) Hq))
    (mul (pow 40 Bq 3) (mul A (sub A (const 40 1))))

/-- `q'(H)`. -/
def dqP : QPoly :=
  let A := var 40 30
  let Bq := var 40 31
  let Dq := var 40 32
  let Hq := var 40 35
  add (sub (smul 3 (mul (mul Dq (sub Dq (const 40 1))) (pow 40 Hq 2)))
    (smul 2 (mul (mul (mul Bq Bq) (sub (add Bq (smul 2 Dq)) (const 40 1))) Hq)))
    (mul (pow 40 Bq 3) (sub (add (smul 2 A) Bq) (const 40 1)))

end NahmDR.Chart14
