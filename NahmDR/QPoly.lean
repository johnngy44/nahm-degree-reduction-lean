import Mathlib

/-!
# Computable sparse polynomials over `ℚ`

The coefficient formulas of Table 6 use the explicit numerators `Ψ₂, …, Ψ₅` for particular
families (for example `Q₂, Q₃, Q₄` of family T, with 313, 1328 and 3618 terms). The definition of
`λⱼ` in `Coefficients.lean` is noncomputable (it uses `MvPolynomial`). This file provides the
computable arithmetic for a verified calculator: a polynomial is a list of terms
`(exponents, coefficient)`, sorted strictly decreasingly in the lexicographic order of the exponent
lists, with no zero coefficients.

Everything is defined by structural recursion (`mergeAux` takes an explicit fuel argument) and
the long loops are tail calls, so that the code also runs as compiled code (`native_decide`). The semantics (`QPoly.eval` and its
compatibility with `add` and `mul`) are proved in `QPolyEval.lean`.
-/

namespace NahmDR

/-- A monomial: the list of exponents of the variables `0, 1, …`. -/
abbrev Mon := List ℕ

/-- Lexicographic comparison of exponent lists. All monomials of one polynomial have the same
length (the number of variables); the comparison only orders terms, and `mergeAux` checks equality
separately, so the semantics never depend on it. -/
def cmpMon : Mon → Mon → Ordering
  | a :: as, b :: bs => if a < b then .lt else if b < a then .gt else cmpMon as bs
  | _, _ => .eq

/-- Product of monomials: entrywise sum of exponents. -/
def mulMon : Mon → Mon → Mon
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: mulMon as bs

/-- A polynomial: terms sorted strictly decreasingly by `cmpMon`, nonzero coefficients. -/
abbrev QPoly := List (Mon × ℚ)

namespace QPoly

/-- Merge two sorted term lists, adding coefficients of equal monomials. The terms already
placed are kept in `acc` in reverse order, so the recursion is a tail call (the lists have tens of
thousands of terms). `fuel` bounds the number of steps (use the sum of the lengths). -/
def mergeAux : ℕ → QPoly → QPoly → QPoly → QPoly
  | 0, acc, p, q => acc.reverseAux (p ++ q)
  | _ + 1, acc, [], q => acc.reverseAux q
  | _ + 1, acc, p, [] => acc.reverseAux p
  | n + 1, acc, (m, c) :: p, (m', c') :: q =>
    match cmpMon m m' with
    | .gt => mergeAux n ((m, c) :: acc) p ((m', c') :: q)
    | .lt => mergeAux n ((m', c') :: acc) ((m, c) :: p) q
    | .eq =>
      if m = m' then
        if c + c' = 0 then mergeAux n acc p q else mergeAux n ((m, c + c') :: acc) p q
      else mergeAux n ((m', c') :: (m, c) :: acc) p q

def add (p q : QPoly) : QPoly := mergeAux (p.length + q.length) [] p q

/-- Multiply every term by `c · xᵐ`. Order is preserved since `cmpMon` is a monomial order. -/
def mulTerm (m : Mon) (c : ℚ) (q : QPoly) : QPoly :=
  q.map fun t => (mulMon m t.1, c * t.2)

def mul (p q : QPoly) : QPoly :=
  p.foldr (fun t acc => add (mulTerm t.1 t.2 q) acc) []

def smul (c : ℚ) (p : QPoly) : QPoly := if c = 0 then [] else mulTerm [] c p

def neg (p : QPoly) : QPoly := smul (-1) p

def sub (p q : QPoly) : QPoly := add p (neg q)

/-- The constant `c`, in `n` variables. -/
def const (n : ℕ) (c : ℚ) : QPoly := if c = 0 then [] else [(List.replicate n 0, c)]

/-- The variable number `i`, in `n` variables. -/
def var (n i : ℕ) : QPoly := [(List.replicate i 0 ++ 1 :: List.replicate (n - i - 1) 0, 1)]

def pow (n : ℕ) (p : QPoly) : ℕ → QPoly
  | 0 => const n 1
  | k + 1 => mul (pow n p k) p

end QPoly

end NahmDR
