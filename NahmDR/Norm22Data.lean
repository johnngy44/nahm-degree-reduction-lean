import NahmDR.Norm22Sum
import NahmDR.Norm22Prod
import NahmDR.Norm22Dual

/-!
# The normal census of Lemma 22.3: the checked data

"Classification of symmetric rank-two modular Nahm sums" (arXiv:2611.12868), Section 22.5.
The three families are checked in `Norm22Sum.lean`, `Norm22Prod.lean` and `Norm22Dual.lean`.
This file adds the checks that do not depend on the family, unfolds `famAll` into the generic
checks of a family and the census of its fibres, and checks that on each curve fibre the first
leading equation is the curve of its family.
-/

namespace NahmDR.Norm22

open Calc QPoly Univ Deriv7 FPoly Top5 Cen22 Trunc22

/-- The universal polynomials have the right variables, and the scaling substitutes the right
variables. -/
theorem baseChk_ok : baseChk = true := by native_decide

/-- Every curve fibre of the leading census lies on one of the three families. -/
theorem famOfChk_ok : famOfChk = true := by native_decide

/-- The first component of `postG` is the equation divided by the scale. The definitions are
unfolded by hand: the unifier must not start evaluating the substitutions. -/
theorem postG_fst (e : QPoly) : (postG e).1 = toG e := by
  unfold postG toG toRpi toRW
  with_reducible rfl

/-- The second component of `postG`: the four checks. -/
theorem postG_snd (e : QPoly) : (postG e).2 =
    (intOK e && varsOK vsRW (toRW e) &&
      decide (normalize (sub (toRpi e) (mul (xC 2) (toG e))) = []) && intOK (toG e)) := by
  unfold postG toG toRpi toRW
  with_reducible rfl

/-- `famAll` is the conjunction of the generic checks and of the census. -/
theorem famAll_eq (dual : Bool) (F : FamData) (fibs : List (ℕ × ℕ)) :
    famAll dual F fibs = (famChk F && censusFam dual F fibs) := rfl

theorem famChk_of_all {dual : Bool} {F : FamData} {fibs : List (ℕ × ℕ)}
    (h : famAll dual F fibs = true) : famChk F = true := by
  rw [famAll_eq, Bool.and_eq_true] at h
  exact h.1

theorem census_of_all {dual : Bool} {F : FamData} {fibs : List (ℕ × ℕ)}
    (h : famAll dual F fibs = true) : censusFam dual F fibs = true := by
  rw [famAll_eq, Bool.and_eq_true] at h
  exact h.2

/-- The generic checks of the three families. -/
theorem famChk_sum : famChk famSum = true := famChk_of_all famAll_sum

theorem famChk_prod : famChk famProd = true := famChk_of_all famAll_prod

theorem famChk_dual : famChk famDual = true := famChk_of_all famAll_dual

/-- **The normal census**: 32 fibres, 400 directions each. -/
theorem census_sum : censusFam false famSum sumFibs = true := census_of_all famAll_sum

theorem census_prod : censusFam false famProd prodFibs = true := census_of_all famAll_prod

theorem census_dual : censusFam true famDual dualFibs = true := census_of_all famAll_dual

/-! ## The curve fibres

On each of the 32 curve fibres the first leading equation `E₀` is, modulo `7`, a nonzero constant
times the curve of its family: `X + Y + 1`, `X Y - 1` or `X Y + X + Y`. So the residue point of
a determinant-unit place of a curve fibre lies on the curve. -/

/-- The curve of a family in the variables `X, Y` of a fibre: `X + Y + 1` (`k = 0`),
`X Y - 1` (`k = 1`), `X Y + X + Y` (otherwise). -/
def curveP (k : ℕ) : QPoly :=
  if k = 0 then add (add Cen22.vX Cen22.vY) Cen22.one
  else if k = 1 then sub (mul Cen22.vX Cen22.vY) Cen22.one
  else add (mul Cen22.vX Cen22.vY) (add Cen22.vX Cen22.vY)

/-- On the fibre `f`, `E₀` is modulo `7` a nonzero constant times the curve `k`. -/
def curveE0 (f : Fib) (k : ℕ) : Bool :=
  let E := specF f cE0
  shOK E && [1, 2, 3, 4, 5, 6].any fun (m : ℕ) =>
    smallOK (normalize (sub (sh E) (smul (m : ℚ) (curveP k))))

/-- The fibre lies on the sum family. The congruences are written without subtraction. -/
def onSum (f : Fib) : Bool :=
  decide ((f.d + f.a) % 7 = (1 + 2 * f.b) % 7) && f.v == 1 && f.rho == 0 &&
    sumFibs.contains (f.a, f.b)

/-- The fibre lies on the product family. -/
def onProd (f : Fib) : Bool :=
  decide (f.b % 7 = (1 + f.a * f.v) % 7) && decide (f.d % 7 = (f.a * f.v * f.v) % 7) &&
    decide ((2 * f.a * f.rho) % 7 = 1) && prodFibs.contains (f.a, f.v)

/-- The fibre lies on the dual-sum family. -/
def onDual (f : Fib) : Bool :=
  decide ((f.b + 1 + f.v) % 7 = (f.v * f.a) % 7) &&
    decide ((f.d + f.v * f.v) % 7 = (1 + f.v * f.v * f.a) % 7) &&
    decide ((2 * f.a * f.rho) % 7 = (1 + 2 * f.rho) % 7) && dualFibs.contains (f.a, f.v)

/-- A curve fibre: the direction is `(1, v)`, the fibre lies on one of the three families, and
`E₀` is the curve of that family. -/
def curveOK (f : Fib) : Bool :=
  f.u == 1 &&
    ((onSum f && curveE0 f 0) || (onProd f && curveE0 f 1) || (onDual f && curveE0 f 2))

/-- All curve fibres of the leading census. -/
def curveChk : Bool :=
  curveFibs.all fun c =>
    curveOK ⟨c.getD 0 0, c.getD 1 0, c.getD 2 0, c.getD 3 0, c.getD 4 0, c.getD 5 0⟩

theorem curveChk_ok : curveChk = true := by native_decide

/-- **Every curve fibre lies on one of the three families, with `E₀` its curve.** -/
theorem curveOK_of_isCurve {f : Fib} (h : isCurve f = true) : curveOK f = true := by
  obtain ⟨a, b, d, u, v, rho⟩ := f
  have hm : [a, b, d, u, v, rho] ∈ curveFibs := of_decide_eq_true h
  have h1 := curveChk_ok
  unfold curveChk at h1
  have h2 := List.all_eq_true.mp h1 _ hm
  first
    | exact h2
    | simpa using h2

end NahmDR.Norm22
