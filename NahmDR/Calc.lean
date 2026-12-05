import NahmDR.QPoly

/-!
# The λⱼ calculator

A computable version of the definitions in `Coefficients.lean`, run on `QPoly`. Variables `0`
and `1` are the Gaussian variables `z₁, z₂`; the parameters (`a, b, d, B, C, X, Y`, or the
parameters of a family) are arbitrary `QPoly`s in the remaining variables.

The calculator follows the frozen definitions step for step, with two changes of bookkeeping:

* coefficient sequences are lists `[f 0, …, f N]`, and all powers `f^k` are built in one pass
  (`powsL`), so nothing is recomputed;
* the covariance is `(d + Y, -b, a + X)/D` with `D = (a + X)(d + Y) - b²`. A Gaussian moment of
  total degree `i + k` scales by `D^{-(i+k)/2}`, so `D^{3j} T_j` is a polynomial:
  `wickQ` multiplies the moment for `(d + Y, -b, a + X)` by `D^{3j - (i+k)/2}`. This needs
  `i + k ≤ 6j` for every term, which `degOK` checks.

The output `PsiL … J` is the list `[Ψ₀, …, Ψ_J]` with `Ψⱼ = D^{3j} λⱼ`. That it agrees with
`Psi` of `Coefficients.lean` is proved in `CalcCorrect.lean`; the polynomial identities the rows
need are then checked by running the calculator (`native_decide`).
-/

namespace NahmDR

namespace Calc

open QPoly

/-! ## The polynomials `P_k`, as coefficient lists -/

def derivAux : ℕ → List ℤ → List ℤ
  | _, [] => []
  | i, c :: cs => (i * c) :: derivAux (i + 1) cs

/-- Coefficients of the derivative. -/
def derivL (l : List ℤ) : List ℤ := derivAux 1 l.tail

def addL : List ℤ → List ℤ → List ℤ
  | [], l => l
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: addL as bs

/-- Multiplication by `u + u²`. -/
def xMul (l : List ℤ) : List ℤ := addL (0 :: l) (0 :: 0 :: l)

/-- Coefficients of `P_k`: `P₀ = u`, `P_{k+1} = u(1 + u) P_k'`. -/
def pnc : ℕ → List ℤ
  | 0 => [0, 1]
  | k + 1 => xMul (derivL (pnc k))

/-- `∑ cᵢ uⁱ` by Horner's rule. -/
def hornerQ (nv : ℕ) (u : QPoly) : List ℤ → QPoly
  | [] => []
  | c :: cs => add (const nv (c : ℚ)) (mul u (hornerQ nv u cs))

/-- `P_k(u)`. -/
def evalPQ (nv k : ℕ) (u : QPoly) : QPoly := hornerQ nv u (pnc k)

/-! ## Sums and sequences -/

/-- `f 0 + ⋯ + f (n - 1)`. -/
def sumRange (f : ℕ → QPoly) : ℕ → QPoly
  | 0 => []
  | n + 1 => add (sumRange f n) (f n)

/-- The list `[f 0, …, f N]`. -/
def tab (N : ℕ) (f : ℕ → QPoly) : List QPoly := (List.range (N + 1)).map f

def get (l : List QPoly) (n : ℕ) : QPoly := l.getD n []

def getL (l : List (List QPoly)) (n : ℕ) : List QPoly := l.getD n []

/-! ## `U_n` -/

/-- `B_j` as literals for `j ≤ 6` (enough for `Ψ₁, …, Ψ₅`), and `bernoulli j` beyond. Lean's kernel
cannot evaluate `bernoulli` (it is defined by well-founded recursion), so the calculator uses this
table; `bernTab_eq` in `CalcCorrect.lean` proves `bernTab j = bernoulli j` for every `j`. -/
def bernTab : ℕ → ℚ
  | 0 => 1
  | 1 => -1 / 2
  | 2 => 1 / 6
  | 3 => 0
  | 4 => -1 / 30
  | 5 => 0
  | 6 => 1 / 42
  | j => bernoulli j

/-- The factor `B_j (-1)^{n+2-2j} / (j! (n+2-2j)!)`. -/
def ucoef (n j : ℕ) : ℚ :=
  bernTab j * (-1) ^ (n + 2 - 2 * j) /
    ((Nat.factorial j : ℚ) * (Nat.factorial (n + 2 - 2 * j) : ℚ))

/-- `U_n(z₁, z₂)`, as in `Coefficients.lean`. -/
def UQ (nv : ℕ) (B C X Y : QPoly) (n : ℕ) : QPoly :=
  sub
    (neg (sumRange (fun j => smul (ucoef n j)
        (add (mul (evalPQ nv (n - j) X) (pow nv (var nv 0) (n + 2 - 2 * j)))
          (mul (evalPQ nv (n - j) Y) (pow nv (var nv 1) (n + 2 - 2 * j)))))
      ((n + 2) / 2 + 1)))
    (if n = 1 then add (mul B (var nv 0)) (mul C (var nv 1)) else [])

/-! ## Powers and the exponential -/

/-- Coefficients `0..N` of the product of two series. -/
def cauchyL (N : ℕ) (a b : List QPoly) : List QPoly :=
  tab N fun n => sumRange (fun k => mul (get a k) (get b (n - k))) (n + 1)

/-- Coefficients `0..N` of the series `1`. -/
def unitL (nv N : ℕ) : List QPoly := tab N fun n => if n = 0 then const nv 1 else []

/-- Coefficients `0..N` of `f^k`. -/
def cpowL (nv N : ℕ) (f : List QPoly) : ℕ → List QPoly
  | 0 => unitL nv N
  | k + 1 => cauchyL N (cpowL nv N f k) f

/-- The list `[L, L·f, L·f², …]` of length `r`. -/
def powsAux (N : ℕ) (f : List QPoly) : ℕ → List QPoly → List (List QPoly)
  | 0, _ => []
  | r + 1, L => L :: powsAux N f r (cauchyL N L f)

/-- `[f⁰, f¹, …, f^N]`, each to `N` coefficients, computed in one pass. -/
def powsL (nv N : ℕ) (f : List QPoly) : List (List QPoly) := powsAux N f (N + 1) (unitL nv N)

/-- Coefficients `0..N` of `exp f` (for `f 0 = 0`), as `expSeq`. -/
def expL (nv N : ℕ) (f : List QPoly) : List QPoly :=
  let P := powsL nv N f
  tab N fun m => sumRange (fun k => smul ((Nat.factorial k : ℚ)⁻¹) (get (getL P k) m)) (m + 1)

/-! ## Gaussian moments and the Wick expectation -/

/-- `moment` of `Coefficients.lean`, for the covariance entries `s11 s12 s22`. -/
def momentQ (nv : ℕ) (s11 s12 s22 : QPoly) (i k : ℕ) : QPoly :=
  sumRange (fun m =>
    if (i - m) % 2 = 0 ∧ (k - m) % 2 = 0 then
      smul ((Nat.factorial i : ℚ) * (Nat.factorial k : ℚ) /
          ((Nat.factorial ((i - m) / 2) : ℚ) * (Nat.factorial ((k - m) / 2) : ℚ) *
            (Nat.factorial m : ℚ) * (2 : ℚ) ^ ((i - m) / 2 + (k - m) / 2)))
        (mul (mul (pow nv s11 ((i - m) / 2)) (pow nv s22 ((k - m) / 2))) (pow nv s12 m))
    else []) (min i k + 1)

/-- The table of moments `i, k ≤ M`. -/
def momTab (nv : ℕ) (s11 s12 s22 : QPoly) (M : ℕ) : List (List QPoly) :=
  (List.range (M + 1)).map fun i => tab M fun k => momentQ nv s11 s12 s22 i k

/-- The monomial with its Gaussian exponents removed. -/
def zeroZ (m : Mon) : Mon := 0 :: 0 :: m.drop 2

/-- `D^N` times the Wick expectation for the covariance `(s11, s12, s22)/D`, from the moment table
`mt` and the powers `Dp = [D⁰, …, D^N]`. Exact when every term has Gaussian degree `≤ 2N`. -/
def wickQ (mt : List (List QPoly)) (Dp : List QPoly) (N : ℕ) (p : QPoly) : QPoly :=
  p.foldr (fun t acc =>
    add (mulTerm (zeroZ t.1) t.2
      (mul (get (getL mt (t.1.getD 0 0)) (t.1.getD 1 0))
        (get Dp (N - (t.1.getD 0 0 + t.1.getD 1 0) / 2)))) acc) []

/-- Every term has Gaussian degree at most `2N`. -/
def degOK (N : ℕ) (p : QPoly) : Bool :=
  p.all fun t => decide (t.1.getD 0 0 + t.1.getD 1 0 ≤ 2 * N)

/-! ## `Ψⱼ` -/

/-- The Hessian determinant `D = (a + X)(d + Y) - b²`. -/
def hessQ (a b d X Y : QPoly) : QPoly := sub (mul (add a X) (add d Y)) (mul b b)

/-- The Gaussian exponential `[E₀, …, E_{2J}]`, `E_m = [sᵐ] exp(∑ Uₙ sⁿ)`. -/
def expU (nv : ℕ) (B C X Y : QPoly) (J : ℕ) : List QPoly :=
  expL nv (2 * J) (tab (2 * J) fun n => if n = 0 then [] else UQ nv B C X Y n)

/-- `[0, D³T₁, …, D^{3J} T_J]`. -/
def TtL (nv : ℕ) (a b d B C X Y : QPoly) (J : ℕ) : List QPoly :=
  let D := hessQ a b d X Y
  let E := expU nv B C X Y J
  let mt := momTab nv (add d Y) (neg b) (add a X) (6 * J)
  let Dp := tab (3 * J) (pow nv D)
  tab J fun j => if j = 0 then [] else wickQ mt Dp (3 * j) (get E (2 * j))

/-- The degree condition of `wickQ`, for `j = 1, …, J`. -/
def degAll (nv : ℕ) (B C X Y : QPoly) (J : ℕ) : Bool :=
  let E := expU nv B C X Y J
  (List.range (J + 1)).all fun j => degOK (3 * j) (get E (2 * j))

/-- `[Ψ₀, …, Ψ_J]` with `Ψⱼ = D^{3j} λⱼ`: the logarithm, as `logSeq`, of `1 + ∑ D^{3j} T_j tʲ`. -/
def PsiL (nv : ℕ) (a b d B C X Y : QPoly) (J : ℕ) : List QPoly :=
  let P := powsL nv J (TtL nv a b d B C X Y J)
  tab J fun j => sumRange (fun k =>
    if k = 0 then [] else smul ((-1 : ℚ) ^ (k + 1) / (k : ℚ)) (get (getL P k) j)) (j + 1)

/-! ## Reading a polynomial from a string -/

/-- One term `"e₀ … e_{nv-1} num den"`. -/
def parseTerm (nv : ℕ) (s : String) : Option (Mon × ℚ) :=
  let ws := (s.splitOn " ").filter (· ≠ "")
  if ws.length = nv + 2 then
    some ((ws.take nv).map String.toNat!,
      ((ws.getD nv "0").toInt! : ℚ) / ((ws.getD (nv + 1) "1").toNat! : ℚ))
  else none

/-- A polynomial written as terms separated by `;`, in any order (the terms are merged with `add`,
so the result is in normal form). Used only to state the polynomials that the calculator is
compared with; a mistake here can only make a comparison fail. -/
def ofString (nv : ℕ) (s : String) : QPoly :=
  ((s.splitOn ";").filterMap (parseTerm nv)).foldr (fun t acc => add [t] acc) []

end Calc

end NahmDR
