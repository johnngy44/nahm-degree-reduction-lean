import NahmDR.Trunc22

/-!
# The first-order chain with `T W = 1` cancelled: the computation

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 16. The
charts of Section 16 carry `T` (the variable `0`) and `W = 1/T` (the variable `1`) during the
substitutions of `Trunc22.substAllJ`. Without cancelling `T W = 1` the intermediate polynomials
grow to several hundred thousand terms, and the chain of `Trunc22` keeps all intermediate pairs
alive until it returns (its flag is formed after the recursive call).

* `cancelMon01`, `cancel01`: `Tᵃ Wᵇ ↦ T^{a-m} W^{b-m}`, `m = min a b`, in every term, and sort.
* `substAllC L S p ok`: the chain of `Trunc22.substVarJ` along `S`, with `cancel01` applied to
  both components of the pair after every substitution. The flag of the steps already done is an
  argument, so the recursion is a tail call and every intermediate pair is dropped at once.

The semantics (`Trunc16.lean`): at a point with `T W = 1` the cancellation changes no value, and
`approx_substAllC` is `Trunc22.approx_substAllJ` for this chain.
-/

open NahmDR.Calc NahmDR.QPoly NahmDR.Univ NahmDR.Trunc22

namespace NahmDR.Trunc16

/-- Cancel `T W = 1` in a monomial (`T` is the variable `0`, `W` is the variable `1`). -/
def cancelMon01 : Mon → Mon
  | b :: a :: es => (b - min a b) :: (a - min a b) :: es
  | m => m

/-- Cancel `T W = 1` in every term, and sort. -/
def cancel01 (p : QPoly) : QPoly := normalize (p.map fun t => (cancelMon01 t.1, t.2))

/-- **The chain of substitutions on pairs with `T W = 1` cancelled after every step.** The flag
`ok` collects `pairOK` of the cancelled pairs; it is formed before the recursive call. -/
def substAllC (L : List ℕ) : List (ℕ × QPoly) → QPoly × QPoly → Bool → (QPoly × QPoly) × Bool
  | [], p, ok => (p, ok)
  | (i, s) :: S, p, ok =>
    let q := substVarJ i (partL L 0 s) (partL L 1 s) p
    let q' := (cancel01 q.1, cancel01 q.2)
    substAllC L S q' (ok && pairOK L q')

end NahmDR.Trunc16
