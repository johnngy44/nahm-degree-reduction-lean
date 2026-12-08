import NahmDR.D24ConicData

/-!
# The component of degree `(2, 2)`: data for the endpoint family

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4. In the family `a = 1`, `d = 1 + b²` the polynomial `f_r` is restricted to the pencil of
conics `D = T X` through the two grid points of the determinant conic: with `u = b² - T (b κ + 1)`
and `v = b² κ` (`T` in the slot `28`),

* `endPen_ok`: `∑ⱼ (f_r)ⱼ uʲ v³⁻ʲ = (κ (b κ + 1))² (A₀ + A₁ κ + A₂ κ²)`,

where `(f_r)ⱼ` is the coefficient of `μʲ` and `A₀, A₁, A₂` are polynomials in `b, B, C, r, T`.
-/

namespace NahmDR.D24

open QPoly Univ Calc

/-- `u = b² - T (b κ + 1)` (`T` in the slot `28`). -/
def uK : QPoly :=
  sub (pow 37 (var 37 31) 2) (mul (var 37 28) (add (mul (var 37 31) (var 37 35)) (const 37 1)))

/-- `v = b² κ`. -/
def vK : QPoly := mul (pow 37 (var 37 31) 2) (var 37 35)

/-- `∑ⱼ Pⱼ uʲ vᴺ⁻ʲ` for `P = ∑ⱼ Pⱼ μʲ`. -/
def penK (N : ℕ) (q : QPoly) : QPoly :=
  sumRange (fun i => mul (mul (groupAt 36 (N - i) q) (pow 37 uK (N - i))) (pow 37 vK i)) (N + 1)

/-- `1 + b²`. -/
def dEK : QPoly := add (const 37 1) (pow 37 (var 37 31) 2)

/-- The specialization `a = 1`, `d = 1 + b²`. -/
def specE (q : QPoly) : QPoly :=
  normalize (substVar 32 dEK (normalize (substVar 30 (const 37 1) q)))

/-- `A₀`. -/
def endA0K : QPoly :=
  add (add (add (add (add (add (add (add (add (add (add (add (add (add (
      smul (1 / 2) (mul (mul (pow 37 (var 37 28) 3) (pow 37 (var 37 31) 5)) (pow 37 (var 37 33) 2)))
    (smul (-1 / 24) (mul (pow 37 (var 37 28) 3) (pow 37 (var 37 31) 5))))
    (smul (-1 / 8) (mul (pow 37 (var 37 28) 2) (pow 37 (var 37 31) 9))))
    (smul (-1 / 2) (mul (mul (pow 37 (var 37 28) 2) (pow 37 (var 37 31) 8)) (var 37 33))))
    (smul (-1 / 6) (mul (pow 37 (var 37 28) 2) (pow 37 (var 37 31) 8))))
    (smul (-1 / 2) (mul (mul (pow 37 (var 37 28) 2) (pow 37 (var 37 31) 7)) (pow 37 (var 37 33) 2))))
    (smul (-1 / 2) (mul (mul (pow 37 (var 37 28) 2) (pow 37 (var 37 31) 7)) (var 37 33))))
    (smul (1 / 3) (mul (var 37 28) (pow 37 (var 37 31) 11))))
    (smul (1 / 2) (mul (mul (var 37 28) (pow 37 (var 37 31) 10)) (var 37 33))))
    (smul (7 / 12) (mul (var 37 28) (pow 37 (var 37 31) 10))))
    (smul (1 / 2) (mul (mul (var 37 28) (pow 37 (var 37 31) 9)) (var 37 33))))
    (smul (1 / 4) (mul (var 37 28) (pow 37 (var 37 31) 9))))
    (smul (-5 / 24) (pow 37 (var 37 31) 13)))
    (smul (-5 / 12) (pow 37 (var 37 31) 12)))
    (smul (-5 / 24) (pow 37 (var 37 31) 11))

/-- `A₁`. -/
def endA1K : QPoly :=
  add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (add (
      smul 1 (mul (mul (pow 37 (var 37 28) 3) (var 37 29)) (pow 37 (var 37 31) 6)))
    (smul (1 / 2) (mul (mul (pow 37 (var 37 28) 3) (pow 37 (var 37 31) 6)) (pow 37 (var 37 33) 2))))
    (smul (-1 / 8) (mul (pow 37 (var 37 28) 3) (pow 37 (var 37 31) 6))))
    (smul (-1 / 4) (mul (pow 37 (var 37 28) 2) (pow 37 (var 37 31) 10))))
    (smul (-1 / 2) (mul (mul (pow 37 (var 37 28) 2) (pow 37 (var 37 31) 9)) (var 37 33))))
    (smul (-1 / 6) (mul (pow 37 (var 37 28) 2) (pow 37 (var 37 31) 9))))
    (smul (-1 / 2) (mul (mul (pow 37 (var 37 28) 2) (pow 37 (var 37 31) 8)) (var 37 33))))
    (smul (-1 / 2) (mul (mul (pow 37 (var 37 28) 2) (pow 37 (var 37 31) 8)) (var 37 34))))
    (smul (-1) (mul (mul (mul (pow 37 (var 37 28) 2) (pow 37 (var 37 31) 7)) (var 37 33)) (var 37 34))))
    (smul (2 / 3) (mul (var 37 28) (pow 37 (var 37 31) 12))))
    (smul (1 / 2) (mul (mul (var 37 28) (pow 37 (var 37 31) 11)) (var 37 33))))
    (smul (7 / 12) (mul (var 37 28) (pow 37 (var 37 31) 11))))
    (smul (1 / 2) (mul (mul (var 37 28) (pow 37 (var 37 31) 10)) (var 37 34))))
    (smul (1 / 2) (mul (var 37 28) (pow 37 (var 37 31) 10))))
    (smul (1 / 2) (mul (mul (var 37 28) (pow 37 (var 37 31) 9)) (var 37 33))))
    (smul (1 / 2) (mul (mul (var 37 28) (pow 37 (var 37 31) 9)) (var 37 34))))
    (smul (1 / 6) (mul (var 37 28) (pow 37 (var 37 31) 9))))
    (smul (-5 / 12) (pow 37 (var 37 31) 14)))
    (smul (-5 / 12) (pow 37 (var 37 31) 13)))
    (smul (-5 / 12) (pow 37 (var 37 31) 12)))
    (smul (-5 / 12) (pow 37 (var 37 31) 11))

/-- `A₂`. -/
def endA2K : QPoly :=
  add (add (add (add (add (add (add (add (add (add (add (add (add (
      smul 1 (mul (mul (pow 37 (var 37 28) 3) (var 37 29)) (pow 37 (var 37 31) 7)))
    (smul (-1 / 12) (mul (pow 37 (var 37 28) 3) (pow 37 (var 37 31) 7))))
    (smul (-1 / 8) (mul (pow 37 (var 37 28) 2) (pow 37 (var 37 31) 11))))
    (smul (-1 / 2) (mul (mul (pow 37 (var 37 28) 2) (pow 37 (var 37 31) 9)) (var 37 34))))
    (smul (-1 / 2) (mul (mul (pow 37 (var 37 28) 2) (pow 37 (var 37 31) 7)) (pow 37 (var 37 34) 2))))
    (smul (1 / 24) (mul (pow 37 (var 37 28) 2) (pow 37 (var 37 31) 7))))
    (smul (1 / 3) (mul (var 37 28) (pow 37 (var 37 31) 13))))
    (smul (1 / 2) (mul (mul (var 37 28) (pow 37 (var 37 31) 11)) (var 37 34))))
    (smul (3 / 8) (mul (var 37 28) (pow 37 (var 37 31) 11))))
    (smul (1 / 2) (mul (mul (var 37 28) (pow 37 (var 37 31) 9)) (var 37 34))))
    (smul (1 / 24) (mul (var 37 28) (pow 37 (var 37 31) 9))))
    (smul (-5 / 24) (pow 37 (var 37 31) 15)))
    (smul (-5 / 12) (pow 37 (var 37 31) 13)))
    (smul (-5 / 24) (pow 37 (var 37 31) 11))

/-- `κ (b κ + 1)`. -/
def kbK : QPoly := mul (var 37 35) (add (mul (var 37 31) (var 37 35)) (const 37 1))

/-- `(κ (b κ + 1))² (A₀ + A₁ κ + A₂ κ²)`. -/
def endRhs : QPoly :=
  mul (pow 37 kbK 2) (add (add endA0K (mul endA1K (var 37 35))) (mul endA2K (pow 37 (var 37 35) 2)))

theorem endPen_ok : eqOK (specE (penK 3 (toKM frq))) endRhs = true := by native_decide

theorem endUses0 :
    usesOnly [29, 30, 31, 32, 33, 34, 35, 36] (groupAt 36 0 (toKM frq)) = true := by native_decide

theorem endUses1 :
    usesOnly [29, 30, 31, 32, 33, 34, 35, 36] (groupAt 36 1 (toKM frq)) = true := by native_decide

theorem endUses2 :
    usesOnly [29, 30, 31, 32, 33, 34, 35, 36] (groupAt 36 2 (toKM frq)) = true := by native_decide

theorem endUses3 :
    usesOnly [29, 30, 31, 32, 33, 34, 35, 36] (groupAt 36 3 (toKM frq)) = true := by native_decide

end NahmDR.D24
