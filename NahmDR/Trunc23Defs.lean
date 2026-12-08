import NahmDR.Trunc22

/-!
# Substitution to first order with two further small parameters: the computation

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.8: the
mixed chart. The definitions of `Trunc23.lean`, without the proofs, so that the computations can
be compiled on their own. As in `Trunc22.lean`, a polynomial is carried as a pair (order `0`,
order `1`) in the variables of a list `L` (the normal coordinates and the transverse coordinate).
Two further variables `θ` (index `it`) and `u` (index `iu`) are small but not of first order: the
expansion keeps every power of `θ` alone and every power of `u` alone, and the product `θ u`; it
discards the other products of `θ` and `u`, and all terms of order `1` containing `θ` or `u`.
-/

open NahmDR.Calc NahmDR.QPoly NahmDR.Univ NahmDR.Deriv7 NahmDR.Trunc22

namespace NahmDR.Trunc23

/-! ## The filters -/

/-- A term of order `0` is kept: no `θ`, or no `u`, or exactly `θ u`. -/
def keep0 (it iu : ℕ) (m : Mon) : Bool :=
  m.getD it 0 == 0 || m.getD iu 0 == 0 || (m.getD it 0 == 1 && m.getD iu 0 == 1)

/-- A term of order `1` is kept: neither `θ` nor `u`. -/
def keep1 (it iu : ℕ) (m : Mon) : Bool := m.getD it 0 == 0 && m.getD iu 0 == 0

/-- The kept terms. -/
def filt (k : Mon → Bool) (p : QPoly) : QPoly := p.filter fun t => k t.1

/-- The discarded terms. -/
def dropK (k : Mon → Bool) (p : QPoly) : QPoly := p.filter fun t => !k t.1

/-! ## Horner's rule with the filters -/

/-- Horner's rule on pairs (as `Trunc22.hornerJ`), filtering after every step. The flag says
that every filtered polynomial was `7`-integral and that the part of order `1` had positive
order in `L`. -/
def hornerK (it iu : ℕ) (L : List ℕ) (s0 s1 : QPoly) :
    List (QPoly × QPoly) → (QPoly × QPoly) × Bool
  | [] => (([], []), true)
  | g :: gs =>
    let r := hornerK it iu L s0 s1 gs
    let A := add g.1 (mul s0 r.1.1)
    let B := add g.2 (add (mul s0 r.1.2) (mul s1 r.1.1))
    ((filt (keep0 it iu) A, filt (keep1 it iu) B),
      r.2 && intOK A && intOK B && smallL L B)

/-- Substitute `s₀ + s₁` for the variable `i` in a pair, with the filters. -/
def substVarK (it iu : ℕ) (L : List ℕ) (i : ℕ) (s0 s1 : QPoly) (p : QPoly × QPoly) :
    (QPoly × QPoly) × Bool :=
  hornerK it iu L s0 s1 (groupsJ i p)

/-- The chain of substitutions on pairs, with the filters. The flag collects the flags of the
steps and says that every intermediate pair is `pairOK`. -/
def substAllK (it iu : ℕ) (L : List ℕ) :
    List (ℕ × QPoly) → QPoly × QPoly → (QPoly × QPoly) × Bool
  | [], p => (p, true)
  | (i, s) :: S, p =>
    let q := substVarK it iu L i (partL L 0 s) (partL L 1 s) p
    let r := substAllK it iu L S q.1
    (r.1, q.2 && pairOK L q.1 && r.2)

/-- The first pair: the parts of order `0` and `1` of a polynomial, filtered. -/
def startK (it iu : ℕ) (L : List ℕ) (p : QPoly) : QPoly × QPoly :=
  (filt (keep0 it iu) (partL L 0 p), filt (keep1 it iu) (partL L 1 p))

end NahmDR.Trunc23
