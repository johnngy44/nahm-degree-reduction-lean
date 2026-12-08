import NahmDR.Div14Data

/-!
# The divided form of `Ψ₃`: the chunks of the universal `Ψ₃`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
The universal `Ψ₃` (`BP.psiLit 3`, 2197 terms) is substituted into the seven variables
`a, b, d, B, C, X, Y` (`Div14.Lsub`) in seven chunks, which are checked in parallel
(`Div14bC0`, …, `Div14bC6`). The chunk of a universal monomial is decided by its exponents of the
shifts `B, C` (universal variables `6, 7`; they are not touched by the substitution, so chunks
with different shift exponents give disjoint results), and for the shift-free part by the
exponent of `D` (universal variable `2`).
-/

namespace NahmDR.Div14b

open QPoly Calc Univ NahmDR.Div14

/-- The chunk of a universal monomial. -/
def key3 (m : Mon) : ℕ :=
  if m.getD 6 0 + m.getD 7 0 = 0 then (if m.getD 2 0 < 4 then 0 else 1)
  else if m.getD 6 0 = 0 ∧ m.getD 7 0 = 1 then 2
  else if m.getD 6 0 = 1 ∧ m.getD 7 0 = 0 then 3
  else if (m.getD 6 0 = 0 ∧ m.getD 7 0 = 2) ∨ (m.getD 6 0 = 2 ∧ m.getD 7 0 = 0) then 4
  else if m.getD 6 0 = 1 ∧ m.getD 7 0 = 1 then 5
  else 6

theorem key3_lt (m : Mon) : key3 m < 7 := by
  unfold key3
  split_ifs <;> norm_num

/-- The terms of the universal `Ψ₃` with key `i`, in their order. -/
def chunk3 (i : ℕ) : QPoly := (BP.psiLit 3).filter fun t => key3 t.1 == i

end NahmDR.Div14b
