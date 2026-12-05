import NahmDR.Univ5Defs

/-!
# Transport of the coefficients under `T₁` (Proposition 19.1): definitions

"Classification of symmetric rank-two modular Nahm sums" (arXiv:2611.12868), Section 19.1,
Proposition 19.1. For `a ≠ 0` the move `T₁` sends the datum `(a, b, d, B, C, X, Y)` to

`a' = (a - 1)/a`, `b' = -b/a`, `d' = (ad - b²)/a`, `B' = 1/2 - B/a`, `C' = C - bB/a`,
`X' = -1 - 1/X`, `Y' = Y`,

and then `D' = -D/(aX)`. The claim is `λⱼ' = λⱼ` for `2 ≤ j ≤ 5` and
`λ₁' = λ₁ - B²/(2a) + 1/24`, that is

`Ψⱼ' = (-1/(aX))^{3j} Ψⱼ` (`j ≥ 2`) and `Ψ₁' = -(aX)⁻³ Ψ₁ + D'³ (1/24 - B²/(2a))`.

The identities are checked on the universal `Ψⱼ` (the 30 variables of `Univ5Defs.lean`) in the
chart

`0 ↦ a` (original side) or `1/a` (transformed side), `1 ↦ X` or `1/X`, `3 ↦ d + Y`, `4 ↦ -b`,
`6 ↦ B`, `7 ↦ C`, `19 + k ↦ P_k(Y)`.

The `Y`-side variables `19, …, 29` are never substituted (`Y' = Y`). Both sides first eliminate
`𝔇 = s₂₂ s₁₁ - s₁₂²` (`dSub`). The original side then substitutes `p_k = P_k(X)` and
`s₂₂ = a + X` (`origT`); the transformed side substitutes `s₁₂ = -b' = b/a`, `B'`, `C'`,
`p_k = P_k(-1 - 1/X)`, `s₂₂ = a' + X' = -(1/a + 1/X)` and `s₁₁ = d' + Y = d + Y - b²/a`
(`starT`). `substAll` substitutes in order, so a later substitution also acts on the variables
brought in by an earlier one; this is used on purpose for `dSub`, and `seqOK` checks that no
replacement in `origT`, `starT` contains a variable that is substituted after it.

The reversal `revT N` sends `aⁱ Xᵏ` to `(1/a)^{N-i} (1/X)^{N-k}`, written in the same variables
`0, 1`: at the transformed point its value is `(aX)^{-N}` times the value at the original point.
So `t1Chk j` says `Ψⱼ' = (-1)ʲ (aX)^{-3j} Ψⱼ`, and `t1Chk1` the formula for `Ψ₁'`.
-/

namespace NahmDR

namespace T1

open Calc QPoly Univ

/-- The number of variables (as in `Univ5Defs`). -/
abbrev nvT : ℕ := 30

/-- The variable `i`. -/
def tv (i : ℕ) : QPoly := var nvT i

/-- `𝔇 ↦ s₂₂ s₁₁ - s₁₂²`, the first substitution on both sides. -/
def dSub : QPoly := sub (mul (tv 5) (tv 3)) (mul (tv 4) (tv 4))

/-- The original datum: `p_k ↦ P_k(X)`, then `s₂₂ ↦ a + X`. -/
def origT : List (ℕ × QPoly) :=
  (List.range 11).map (fun k => (8 + k, evalPQ nvT k (tv 1))) ++ [(5, add (tv 0) (tv 1))]

/-- The transformed datum: `s₁₂ ↦ b/a`, `B ↦ 1/2 - B/a`, `C ↦ C - bB/a`,
`p_k ↦ P_k(-1 - 1/X)`, `s₂₂ ↦ -(1/a + 1/X)`, `s₁₁ ↦ d + Y - b²/a`
(variable `0` is `1/a`, `1` is `1/X`, `4` is `-b`). -/
def starT : List (ℕ × QPoly) :=
  [(4, neg (mul (tv 4) (tv 0))), (6, sub (const nvT (1 / 2)) (mul (tv 6) (tv 0))),
      (7, add (tv 7) (mul (mul (tv 4) (tv 6)) (tv 0)))] ++
    (List.range 11).map (fun k => (8 + k, evalPQ nvT k (sub (const nvT (-1)) (tv 1)))) ++
    [(5, neg (add (tv 0) (tv 1))), (3, sub (tv 3) (mul (mul (tv 4) (tv 4)) (tv 0)))]

/-- No replacement contains a variable that is substituted after it, and the substituted
variables are distinct. -/
def seqOK : List (ℕ × QPoly) → Bool
  | [] => true
  | (i, s) :: L =>
    (L.all fun ks => decide (ks.1 ≠ i) && s.all fun t => decide (t.1.getD ks.1 0 = 0)) && seqOK L

/-- `aⁱ Xᵏ ↦ a^{N-i} X^{N-k}` on the first two exponents. -/
def revMon (N : ℕ) : Mon → Mon
  | m0 :: m1 :: rest => (N - m0) :: (N - m1) :: rest
  | m => m

/-- The first two exponents exist and are at most `N`. -/
def revOKm (N : ℕ) : Mon → Bool
  | m0 :: m1 :: _ => decide (m0 ≤ N) && decide (m1 ≤ N)
  | _ => false

/-- The reversal in the variables `0, 1`, sorted. -/
def revT (N : ℕ) (p : QPoly) : QPoly := normalize (p.map fun t => (revMon N t.1, t.2))

/-- `D'` in the chart of the transformed side: `b²/(aX) - (1/a + 1/X)(d + Y)`. -/
def dStar : QPoly := sub (mul (mul (tv 4) (tv 4)) (mul (tv 0) (tv 1))) (mul (add (tv 0) (tv 1)) (tv 3))

/-- `D'³ (1/24 - B²/(2a))` in the chart of the transformed side. -/
def corr1 : QPoly :=
  mul (pow nvT dStar 3) (sub (const nvT (1 / 24)) (smul (1 / 2) (mul (mul (tv 6) (tv 6)) (tv 0))))

/-- **The check for `Ψⱼ`, `j ≥ 2`** (on a part `P` of the universal `Ψⱼ` that is a union of
classes of equal `Y`-exponents): `Ψⱼ' = (-1)ʲ revT (3j) Ψⱼ`. -/
def t1Chk (j : ℕ) (P : QPoly) : Bool :=
  let R := substVar 2 dSub (normalize P)
  let o := substAll origT R
  let s := substAll starT R
  o.all (fun t => revOKm (3 * j) t.1) &&
    decide (sub s (smul ((-1 : ℚ) ^ j) (revT (3 * j) o)) = [])

/-- **The check for `Ψ₁`**: `Ψ₁' = -revT 3 Ψ₁ + D'³ (1/24 - B²/(2a))`. -/
def t1Chk1 (P : QPoly) : Bool :=
  let R := substVar 2 dSub (normalize P)
  let o := substAll origT R
  let s := substAll starT R
  o.all (fun t => revOKm 3 t.1) && decide (sub s (add (neg (revT 3 o)) corr1) = [])

/-- The two substitution lists are applied in a valid order. -/
theorem seqOK_orig : seqOK origT = true := by native_decide

theorem seqOK_star : seqOK starT = true := by native_decide

end T1

end NahmDR
