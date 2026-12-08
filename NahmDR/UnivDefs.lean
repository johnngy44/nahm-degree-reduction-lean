import NahmDR.TData

/-!
# The universal calculator and the flat chart: definitions

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), the curve class
`(τ, C/B, r/B²) ≡ (0, 1, 0) mod 7` of the unit part (`v₇(h) > 0`).

**The universal calculator.** The calculator of `Calc.lean` is run with every parameter kept as a
variable: the Hessian determinant `𝔇`, the covariance numerators `s₁₁ s₁₂ s₂₂`, the shifts
`B C`, and the values `p_k = P_k(X)`, `q_k = P_k(Y)` (`k ≤ 8`) that enter `U_n`. The output `PsiUs`
is a list `[_, Ψ₁, Ψ₂, Ψ₃, Ψ₄]` of polynomials in these 24 variables, with
`Ψⱼ = D^{3j} λⱼ` for every matrix `A` once the variables take their values (`UnivCalc.lean`).
They are small (`Ψ₄` has 13,991 terms), and `7`-integral of shift degree `≤ j + 1` (`intChk`).

**The flat chart.** For the curve class `(0, 1, 0)` the paper expands around the flat locus
`X + Y + 1 = 0` in the coordinates `δ = τ + 2h`, `e = 1/B`, `σ = C/B - 1 - e/2`. The polynomial
`flatPoly j` is `e^{j+1} Ψⱼ` at `Y = -1 - X`, `τ = δ - 2h`, written in `X h δ e σ`: first
`eHomog` multiplies `Bᵃ Cᶜ` by `e^{j+1-a-c}`, then `substAll` substitutes `B = 1`, `C = C/B` and
the remaining universal variables, one at a time by Horner's rule. The check `flatChk` says that
`flatPoly j - Lflat j` (`j = 2, 3, 4`) has only terms that are `7`-integral, contain `δ`, `σ` or
`eh`, and are either divisible by `7` or of order at least two beyond that.

Variables: `0, 1` Gaussian; `2` `𝔇`; `3, 4, 5` `s₁₁, s₁₂, s₂₂`; `6, 7` `B, C`; `8 + k` `p_k`;
`17 + k` `q_k`; `26` `X`; `27` `h`; `28` `δ`; `29` `e`; `30` `σ`.
-/

namespace NahmDR

namespace Univ

open Calc QPoly

/-- The number of variables. -/
abbrev nvU : ℕ := 31

/-! ## The universal calculator -/

/-- `U_n` with `P_k(X)`, `P_k(Y)` replaced by the variables `8 + k`, `17 + k`, and `B, C` by the
variables `6, 7`. -/
def UQu (n : ℕ) : QPoly :=
  sub
    (neg (sumRange (fun j => smul (ucoef n j)
        (add (mul (var nvU (8 + (n - j))) (pow nvU (var nvU 0) (n + 2 - 2 * j)))
          (mul (var nvU (17 + (n - j))) (pow nvU (var nvU 1) (n + 2 - 2 * j)))))
      ((n + 2) / 2 + 1)))
    (if n = 1 then add (mul (var nvU 6) (var nvU 0)) (mul (var nvU 7) (var nvU 1)) else [])

/-- The Cauchy product with the factors in the other order (the short series first). -/
def cauchyS (N : ℕ) (a b : List QPoly) : List QPoly :=
  tab N fun n => sumRange (fun k => mul (get b (n - k)) (get a k)) (n + 1)

/-- `[L, L·f, L·f², …]` with `cauchyS`. -/
def powsAuxS (N : ℕ) (f : List QPoly) : ℕ → List QPoly → List (List QPoly)
  | 0, _ => []
  | r + 1, L => L :: powsAuxS N f r (cauchyS N L f)

/-- Coefficients `0..N` of `exp f`, as `expL` but with `cauchyS`. -/
def expS (nv N : ℕ) (f : List QPoly) : List QPoly :=
  let P := powsAuxS N f (N + 1) (unitL nv N)
  tab N fun m => sumRange (fun k => smul ((Nat.factorial k : ℚ)⁻¹) (get (getL P k) m)) (m + 1)

/-- The universal exponential `[E₀, …, E₈]`. -/
def EU : List QPoly := expS nvU 8 (tab 8 fun n => if n = 0 then [] else UQu n)

/-- The moments for the covariance numerators `s₁₁ s₁₂ s₂₂` (variables `3, 4, 5`). -/
def mtU : List (List QPoly) := momTab nvU (var nvU 3) (var nvU 4) (var nvU 5) 24

/-- The powers `𝔇⁰, …, 𝔇¹²` of the variable `2`. -/
def DpU : List QPoly := tab 12 (pow nvU (var nvU 2))

/-- `D^{3j} T_j`, the Wick sum accumulated by `bsum`. -/
def TfromE (E : List QPoly) (j : ℕ) : QPoly :=
  TData.bsum 30 ((get E (2 * j)).map (TData.wterm mtU DpU (3 * j)))

/-- Multiplication with a balanced sum of the partial products. -/
def mulB (p q : QPoly) : QPoly := TData.bsum 30 (p.map fun t => mulTerm t.1 t.2 q)

/-- `[0, Ψ₁, Ψ₂, Ψ₃, Ψ₄]` from `T₁, …, T₄`: the logarithm. -/
def psiFrom (E : List QPoly) : List QPoly :=
  let T1 := TfromE E 1
  let T2 := TfromE E 2
  let T3 := TfromE E 3
  let T4 := TfromE E 4
  let T11 := mulB T1 T1
  [[], T1, sub T2 (smul (1 / 2) T11),
    add (sub T3 (mulB T1 T2)) (smul (1 / 3) (mulB T1 T11)),
    add (sub (sub T4 (mulB T1 T3)) (smul (1 / 2) (mulB T2 T2)))
      (sub (mulB T11 T2) (smul (1 / 4) (mulB T11 T11)))]

/-- The universal `[0, Ψ₁, Ψ₂, Ψ₃, Ψ₄]`. -/
def PsiUs : List QPoly := psiFrom EU

/-! ## Substitution -/

/-- Sort a list of terms into normal form (a balanced merge of singletons). -/
def normalize (p : QPoly) : QPoly := TData.bsum 40 (p.map fun t => [t])

/-- The terms with exponent `k` at variable `i`, with that exponent removed. -/
def groupAt (i k : ℕ) (p : QPoly) : QPoly :=
  (p.filter fun t => t.1.getD i 0 == k).map fun t => (t.1.set i 0, t.2)

/-- The largest exponent of the variable `i`. -/
def maxExp (i : ℕ) (p : QPoly) : ℕ := p.foldr (fun t a => max (t.1.getD i 0) a) 0

/-- Substitute the polynomial `s` for the variable `i`, by Horner's rule. -/
def substVar (i : ℕ) (s p : QPoly) : QPoly :=
  TData.hornerL s ((List.range (maxExp i p + 1)).map fun k => groupAt i k p)

/-- Substitute in order. -/
def substAll : List (ℕ × QPoly) → QPoly → QPoly
  | [], p => p
  | (i, s) :: L, p => substAll L (substVar i s p)

/-- The monomial `eᵏ` (variable `29`). -/
def eMon (k : ℕ) : Mon := List.replicate 29 0 ++ [k]

/-- `Bᵃ Cᶜ ↦ Bᵃ Cᶜ e^{j+1-a-c}`: homogenization in `B, C, e`. At `B = 1` (the first substitution
of `flatSubs`) and `C = C/B` this is `e^{j+1}` times the value at `B = 1/e`. -/
def eHomog (j : ℕ) (p : QPoly) : QPoly :=
  normalize (p.map fun t => (mulMon t.1 (eMon (j + 1 - (t.1.getD 6 0 + t.1.getD 7 0))), t.2))

/-! ## The flat chart -/

/-- `X`. -/
def vX : QPoly := var nvU 26

/-- `h`. -/
def vh : QPoly := var nvU 27

/-- `δ`. -/
def vd : QPoly := var nvU 28

/-- `e`. -/
def ve : QPoly := var nvU 29

/-- `σ`. -/
def vs : QPoly := var nvU 30

/-- `1 + X`. -/
def vX1 : QPoly := add (const nvU 1) vX

/-- `Y₀ = -1 - X`. -/
def vY0 : QPoly := sub (const nvU (-1)) vX

/-- `C/B = 1 + e/2 + σ`. -/
def sCf : QPoly := add (const nvU 1) (add (smul (1 / 2) ve) vs)

/-- `τ + Y₀ = δ - 2h - 1 - X`. -/
def s11f : QPoly := add vd (add (smul (-2) vh) vY0)

/-- `D₀ = (1 + X)(τ + Y₀) - h²`. -/
def sDf : QPoly := sub (mul vX1 s11f) (mul vh vh)

/-- The substitutions of the flat chart, in order. -/
def flatSubs : List (ℕ × QPoly) :=
  [(6, const nvU 1), (7, sCf)] ++ (List.range 9).map (fun k => (8 + k, evalPQ nvU k vX)) ++
    (List.range 9).map (fun k => (17 + k, evalPQ nvU k vY0)) ++
    [(4, vh), (5, vX1), (3, s11f), (2, sDf)]

/-- `e^{j+1} Ψⱼ` on the flat chart. -/
def flatPoly (P : List QPoly) (j : ℕ) : QPoly := substAll flatSubs (eHomog j (get P j))

/-- `X - 1`. -/
def vXm : QPoly := sub vX (const nvU 1)

/-- `X² - 4X + 1`. -/
def q41 : QPoly := add (sub (pow nvU vX 2) (smul 4 vX)) (const nvU 1)

/-- The linear part of the flat chart: `δ ℓ_δ(X) + eh ℓ_{eh}(X) + σ ℓ_σ(X)`. -/
def Lflat : ℕ → QPoly
  | 2 => add (add (mul vd (smul (1 / 2) (mul vX (pow nvU vX1 9))))
      (mul (mul ve vh) (smul (-1 / 2) (mul vX (mul vXm (pow nvU vX1 9))))))
      (mul vs (smul (1 / 2) (mul vX (pow nvU vX1 10))))
  | 3 => add (add (mul vd (smul (1 / 24) (mul vX (mul (pow nvU vX1 14)
        (sub (smul 7 vX) (const nvU 4))))))
      (mul (mul ve vh) (smul (-1 / 6) (mul vX (mul (pow nvU vX1 14) q41)))))
      (mul vs (smul (1 / 6) (mul vX (mul vXm (pow nvU vX1 15)))))
  | 4 => add (add (mul vd (smul (1 / 24) (mul vX (mul (pow nvU vX1 19)
        (add (sub (smul 3 (pow nvU vX 2)) (smul 6 vX)) (const nvU 1))))))
      (mul (mul ve vh) (smul (-1 / 24) (mul vX (mul vXm (mul (pow nvU vX1 19)
        (add (sub (pow nvU vX 2) (smul 10 vX)) (const nvU 1))))))))
      (mul vs (smul (1 / 24) (mul vX (mul (pow nvU vX1 20) q41))))
  | _ => []

/-! ## The checks -/

/-- A remainder term of the flat chart: `7`-integral, containing `δ`, `σ` or `eh`, and divisible
by `7` or of order at least two in `h, δ, e, σ` (but not the term `eh` itself). -/
def flatOK (t : Mon × ℚ) : Bool :=
  let H := t.1.getD 27 0
  let Dl := t.1.getD 28 0
  let E := t.1.getD 29 0
  let S := t.1.getD 30 0
  decide (¬ 7 ∣ t.2.den) &&
    (decide (1 ≤ Dl) || decide (1 ≤ S) || (decide (1 ≤ E) && decide (1 ≤ H))) &&
    (decide ((7 : ℤ) ∣ t.2.num) || decide (3 ≤ H + Dl + E + S) ||
      (decide (H + Dl + E + S = 2) && !(decide (E = 1) && decide (H = 1))))

/-- The Gaussian degree condition for `j ≤ 4`. -/
def degChk (E : List QPoly) : Bool := (List.range 5).all fun j => degOK (3 * j) (get E (2 * j))

/-- `Ψⱼ` (`j = 2, 3, 4`) is `7`-integral of shift degree `≤ j + 1`. -/
def intChk (P : List QPoly) : Bool :=
  [2, 3, 4].all fun j => (get P j).all fun t =>
    decide (¬ 7 ∣ t.2.den) && decide (t.1.getD 6 0 + t.1.getD 7 0 ≤ j + 1)

/-- The substituted polynomials only involve the chart variables and are `7`-integral; the
substituted variables are distinct. -/
def subsChk : Bool :=
  (flatSubs.all fun is => decide (is.1 < 26) &&
    is.2.all fun t => (t.1.take 26).all (· == 0) && decide (¬ 7 ∣ t.2.den)) &&
  decide ((flatSubs.map Prod.fst).Nodup)

/-- The flat chart remainders. -/
def flatChk (P : List QPoly) : Bool :=
  [2, 3, 4].all fun j => (sub (flatPoly P j) (Lflat j)).all flatOK

/-- All checks, run once. -/
def allChecks : Bool :=
  let E := EU
  let P := psiFrom E
  degChk E && intChk P && subsChk && flatChk P

end Univ

end NahmDR
