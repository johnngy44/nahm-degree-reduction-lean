import NahmDR.UnivDefs

/-!
# The universal calculator through order five: definitions

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 3 and
Section 22.5. The rows `U0.spole` and `R1.pole` of Table 6 use the fifth coefficient `λ₅`.

The universal calculator of `UnivDefs.lean` is run to order five, with every parameter kept as a
variable: the output `Psi5s` is the list `[_, Ψ₁, Ψ₂, Ψ₃, Ψ₄, Ψ₅]` of polynomials in the 28 variables
`𝔇`, `s₁₁ s₁₂ s₂₂`, `B C`, `p_k = P_k(X)`, `q_k = P_k(Y)` (`k ≤ 10`), with `Ψⱼ = D^{3j} λⱼ` for
every matrix once the variables take their values (`Univ5Calc.lean`). In this form `Ψ₅` has 72,822
terms (the fully expanded numerator of the paper has 1,117,720).

Variables: `0, 1` Gaussian; `2` `𝔇`; `3, 4, 5` `s₁₁, s₁₂, s₂₂`; `6, 7` `B, C`; `8 + k` `p_k`;
`19 + k` `q_k` (`k ≤ 10`).

The products are formed by `mulL`, which halves the first factor before multiplying, so that the
partial products are never all in memory at once.

The checks (`univ5Checks`, run in `Univ5Data.lean`):
* `degChk5`: the Gaussian degree condition of the Wick sums, for `j ≤ 5`;
* `intChk5`: `Ψ₂, Ψ₃, Ψ₄` are `7`-integral, of shift degree `≤ j + 1`;
* `denChk5`, `den7Occurs`: the denominator audit of Section 22.5 for `Ψ₅`: its shift degree is at
  most six, its terms of positive shift degree are `7`-integral, the shift-free part has at most
  one power of `7` in its denominators, and that power does occur.
-/

namespace NahmDR

namespace Univ5

open Calc QPoly Univ

/-- The number of variables. -/
abbrev nv5 : ℕ := 30

/-- `U_n` with `P_k(X)`, `P_k(Y)` replaced by the variables `8 + k`, `19 + k`, and `B, C` by the
variables `6, 7`. -/
def UQ5 (n : ℕ) : QPoly :=
  sub
    (neg (sumRange (fun j => smul (ucoef n j)
        (add (mul (var nv5 (8 + (n - j))) (pow nv5 (var nv5 0) (n + 2 - 2 * j)))
          (mul (var nv5 (19 + (n - j))) (pow nv5 (var nv5 1) (n + 2 - 2 * j)))))
      ((n + 2) / 2 + 1)))
    (if n = 1 then add (mul (var nv5 6) (var nv5 0)) (mul (var nv5 7) (var nv5 1)) else [])

/-- The universal exponential `[E₀, …, E₁₀]`. -/
def EU5 : List QPoly := expS nv5 10 (tab 10 fun n => if n = 0 then [] else UQ5 n)

/-- The moments for the covariance numerators `s₁₁ s₁₂ s₂₂` (variables `3, 4, 5`). -/
def mt5 : List (List QPoly) := momTab nv5 (var nv5 3) (var nv5 4) (var nv5 5) 30

/-- The powers `𝔇⁰, …, 𝔇¹⁵` of the variable `2`. -/
def Dp5 : List QPoly := tab 15 (pow nv5 (var nv5 2))

/-- `D^{3j} T_j`, the Wick sum accumulated by `bsum`. -/
def Tfrom5 (E : List QPoly) (j : ℕ) : QPoly :=
  TData.bsum 30 ((get E (2 * j)).map (TData.wterm mt5 Dp5 (3 * j)))

/-- `p · q` as a balanced sum over the terms of `p`; the partial products are formed at the
leaves (`n` is fuel). -/
def mulSplit : ℕ → QPoly → QPoly → QPoly
  | 0, p, q => (p.map fun t => mulTerm t.1 t.2 q).foldr add []
  | n + 1, p, q =>
    if p.length ≤ 4 then (p.map fun t => mulTerm t.1 t.2 q).foldr add [] else
      add (mulSplit n (p.take (p.length / 2)) q) (mulSplit n (p.drop (p.length / 2)) q)

/-- Multiplication (put the polynomial with fewer terms first). -/
def mulL (p q : QPoly) : QPoly := mulSplit 30 p q

/-- `[0, Ψ₁, …, Ψ₅]` from `T₁, …, T₅`: the logarithm. -/
def psi5From (E : List QPoly) : List QPoly :=
  let T1 := Tfrom5 E 1
  let T2 := Tfrom5 E 2
  let T3 := Tfrom5 E 3
  let T4 := Tfrom5 E 4
  let T5 := Tfrom5 E 5
  let T11 := mulL T1 T1
  let T12 := mulL T1 T2
  let T111 := mulL T1 T11
  [[], T1, sub T2 (smul (1 / 2) T11),
    add (sub T3 T12) (smul (1 / 3) T111),
    add (sub (sub T4 (mulL T1 T3)) (smul (1 / 2) (mulL T2 T2)))
      (sub (mulL T11 T2) (smul (1 / 4) (mulL T11 T11))),
    add (add (sub (sub T5 (mulL T1 T4)) (mulL T2 T3)) (add (mulL T11 T3) (mulL T2 T12)))
      (sub (smul (1 / 5) (mulL T11 T111)) (mulL T2 T111))]

/-- The universal `[0, Ψ₁, …, Ψ₅]`. -/
def Psi5s : List QPoly := psi5From EU5

/-! ## The checks -/

/-- The Gaussian degree of `E_{2j}` is at most `6j`, `j ≤ 5`. -/
def degChk5 (E : List QPoly) : Bool :=
  (List.range 6).all fun j => degOK (3 * j) (get E (2 * j))

/-- `Ψⱼ` (`j = 2, 3, 4`) is `7`-integral of shift degree `≤ j + 1`. -/
def intChk5 (P : List QPoly) : Bool :=
  [2, 3, 4].all fun j => (get P j).all fun t =>
    decide (¬ 7 ∣ t.2.den) && decide (t.1.getD 6 0 + t.1.getD 7 0 ≤ j + 1)

/-- The denominator audit of `Ψ₅` (Section 22.5): shift degree at most six; no `49` in a
denominator; a `7` in a denominator only in shift degree zero. -/
def denChk5 (P : List QPoly) : Bool :=
  (get P 5).all fun t =>
    decide (t.1.getD 6 0 + t.1.getD 7 0 ≤ 6) && decide (¬ 49 ∣ t.2.den) &&
      (decide (t.1.getD 6 0 + t.1.getD 7 0 = 0) || decide (¬ 7 ∣ t.2.den))

/-- Some coefficient of `Ψ₅` has a `7` in its denominator. -/
def den7Occurs (P : List QPoly) : Bool := (get P 5).any fun t => decide (7 ∣ t.2.den)

/-- All checks, run once. -/
def univ5Checks : Bool :=
  let E := EU5
  let P := psi5From E
  degChk5 E && intChk5 P && denChk5 P && den7Occurs P

end Univ5

end NahmDR
