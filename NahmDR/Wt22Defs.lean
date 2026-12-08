import NahmDR.Norm22Defs

/-!
# The weighted forms of Section 22.2: the chart at a determinant-nonunit place

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.2. At a
place with `v(D) > 0` the paper writes `h = a + X`, `U = DB`, `V = DC`,

  `L = h(bU - hV)`,  `T = q/6`,  `H = b(h - a)(1 + h - a) q'(h) h / 24`,  `W = HD`,

gives `q, U, V` the weight one and `D` the weight two, and states

  `h^{3j} Ψⱼ(U/D, V/D) = Cⱼ(L, T, W) + Eⱼ`,  every term of `Eⱼ` of weight `≥ 2j + 1`,

with `7`-integral coefficients, for `j = 1, 2, 3, 4` (26 + 21 divisibility identities by powers
of `q`). This file sets up a computation that proves these statements.

**Coordinates.** The generic parameters are `b, h, X, Y₀` with

  `a = h - X`,  `d = b²/h - Y₀`,  `Y = Y₀ + D/h`,  `d + Y = (D + b²)/h`,

so `Y₀` is the value of `Y` on the conic `D = 0`. In these coordinates

  `q = h³ Y₀(1 + Y₀) - b³ X(1 + X)`.

The chart has the variables `h = x₀`, `1/h = x₁` (moved to `x₂₆` to cancel `h · (1/h) = 1`),
`b = x₃₀`, `X = x₃₁`, `Y₀ = x₃₂`, `D = x₃₃`, `U = x₃₄`, `V = x₃₅`; after the substitution of the
universal variables `x₂, …, x₂₉` a new variable `Q = x₂` stands for `q`.

**Steps.**
* `divD`: the shift-degree-`i` part of the universal `Ψⱼ` is divisible by `𝔇ⁱ`; divide it, so
  that `B, C` become `U = DB`, `V = DC` (`divDOK` checks the exponents).
* `chartW j`: substitute (`subsW`, then `Y = Y₀ + D/h`), multiply by `h^{3j}`, cancel `h · (1/h)`.
* `normY`: reduce by `Y₀² = -Y₀ + (Q + b³X(1 + X))/h³`, Horner in `Y₀`; the normal form is
  `r₀ + r₁ Y₀` with `r₀, r₁` free of `Y₀` (`nfOf`).
* `formC j`: `Cⱼ(L, T, W)` with `T = Q/6`.
* `wtChk j`: the difference of the normal forms of `chartW j` and `formC j` has only terms of
  weight `≥ 2j + 1` (`Q, U, V`: one, `D`: two), every one of them contains `D` and has degree
  `≤ j + 1` in `U, V`, and all coefficients are `7`-integral.

`tools/wt22/wt4.py` (python-flint) is a prototype of the same computation; the normal forms of
`chartW 1, …, 4` have `64, 998, 8002, 40545` terms.
-/

namespace NahmDR

namespace Wt22

open Calc QPoly Univ Univ5 Deriv7 FPoly Top5 Cen22 Trunc22

/-! ## Substitution with balanced products -/

/-- `g₀ + u (g₁ + u (g₂ + ⋯))`, the products by `u` as balanced sums. -/
def hornerB (u : QPoly) : List QPoly → QPoly
  | [] => []
  | g :: gs => add g (mulB u (hornerB u gs))

/-- Substitute the polynomial `s` for the variable `i`. -/
def substVarB (i : ℕ) (s p : QPoly) : QPoly :=
  hornerB s ((List.range (maxExp i p + 1)).map fun k => groupAt i k p)

/-- Substitute in order. -/
def substAllB : List (ℕ × QPoly) → QPoly → QPoly
  | [], p => p
  | (i, s) :: L, p => substAllB L (substVarB i s p)

/-! ## The universal `Ψ₁, …, Ψ₄` -/

/-- `[0, Ψ₁, Ψ₂, Ψ₃, Ψ₄]` from `T₁, …, T₄`: the first five entries of `Univ5.psi5From`. -/
def psi4From (E : List QPoly) : List QPoly :=
  let T1 := Tfrom5 E 1
  let T2 := Tfrom5 E 2
  let T3 := Tfrom5 E 3
  let T4 := Tfrom5 E 4
  let T11 := mulL T1 T1
  let T12 := mulL T1 T2
  let T111 := mulL T1 T11
  [[], T1, sub T2 (smul (1 / 2) T11),
    add (sub T3 T12) (smul (1 / 3) T111),
    add (sub (sub T4 (mulL T1 T3)) (smul (1 / 2) (mulL T2 T2)))
      (sub (mulL T11 T2) (smul (1 / 4) (mulL T11 T11)))]

/-- The universal `[0, Ψ₁, Ψ₂, Ψ₃, Ψ₄]`. -/
def psi4s : List QPoly := psi4From EU5

/-! ## Dividing the shift parts by powers of the determinant -/

/-- `𝔇ᵉ Bⁱ Cᵏ ↦ 𝔇^{e - i - k} Bⁱ Cᵏ`. -/
def divMon (m : Mon) : Mon := m.set 2 (m.getD 2 0 - (m.getD 6 0 + m.getD 7 0))

/-- Divide the shift-degree-`i` part by `𝔇ⁱ`. -/
def divD (p : QPoly) : QPoly := p.map fun t => (divMon t.1, t.2)

/-- The exponent of `𝔇` is at least the shift degree, in every term. -/
def divDOK (p : QPoly) : Bool :=
  p.all fun t => decide (t.1.getD 6 0 + t.1.getD 7 0 ≤ t.1.getD 2 0)

/-! ## The chart -/

/-- `h`. -/
def wh : QPoly := xC 0

/-- `1/h` (at `x₁` during the substitution). -/
def whi : QPoly := xC 1

/-- `b`. -/
def wb : QPoly := xC 30

/-- `X`. -/
def wX : QPoly := xC 31

/-- `Y₀`, the value of `Y` on the conic. -/
def wY0 : QPoly := xC 32

/-- `D`. -/
def wD : QPoly := xC 33

/-- `U = DB`. -/
def wU : QPoly := xC 34

/-- `V = DC`. -/
def wV : QPoly := xC 35

/-- `Q`, which stands for `q`. -/
def wQ : QPoly := xC 2

/-- `Y = Y₀ + D/h`. -/
def wY : QPoly := add wY0 (mul wD whi)

/-- `d + Y = (D + b²)/h`. -/
def wS11 : QPoly := mul (add wD (mul wb wb)) whi

/-- `s₁₂ ↦ -b`, `s₂₂ ↦ h`, `𝔇 ↦ D`, `B ↦ U`, `C ↦ V`, `p_k ↦ P_k(X)`, `q_k ↦ P_k(x₃₂)` (where
`x₃₂` still stands for `Y`), `s₁₁ ↦ (D + b²)/h`. -/
def subsW : List (ℕ × QPoly) :=
  [(4, neg wb), (5, wh), (2, wD), (6, wU), (7, wV)] ++
    ((List.range 11).map fun k => (8 + k, evalPQ nvC k wX)) ++
    ((List.range 11).map fun k => (19 + k, evalPQ nvC k (xC 32))) ++ [(3, wS11)]

/-- The universal polynomial `p` (after `divD`) in the chart, with `1/h` at `x₁`. -/
def chart0 (p : QPoly) : QPoly :=
  substVarB 32 wY (substAllB subsW (padC (normalize (divD p))))

/-- Multiply by `h^N`, move `1/h` to `x₂₆` and cancel. -/
def clearH (N : ℕ) (p : QPoly) : QPoly :=
  cancelXW (mul (pow nvC wh N) (substVar 1 (xC 26) p))

/-- `h^{3j} Ψⱼ(U/D, V/D)` in the chart. -/
def chartW (j : ℕ) : QPoly := clearH (3 * j) (chart0 (get psi4s j))

/-! ## The normal form in `Y₀` -/

/-- `(Q + b³ X(1 + X))/h³`, the value of `Y₀² + Y₀` (with `1/h` at `x₂₆`). -/
def cY : QPoly :=
  mul (add wQ (mul (pow nvC wb 3) (mul wX (add (cC 1) wX)))) (pow nvC (xC 26) 3)

/-- One Horner step: `(r₀ + r₁ Y₀) Y₀ + c = (r₁ cY + c) + (r₀ - r₁) Y₀`. -/
def stepY (c : QPoly) (r : QPoly × QPoly) : QPoly × QPoly :=
  (add (cancelXW (mulB cY r.2)) c, sub r.1 r.2)

/-- The normal form `(r₀, r₁)`, which stands for `r₀ + r₁ Y₀`. -/
def normY (p : QPoly) : QPoly × QPoly :=
  ((List.range (maxExp 32 p + 1)).map fun k => groupAt 32 k p).foldr stepY ([], [])

/-- The normal form as one polynomial, of degree at most one in `Y₀`. -/
def nfOf (p : QPoly) : QPoly :=
  let r := normY p
  add r.1 (mul wY0 r.2)

/-! ## The weighted forms -/

/-- `L = h(bU - hV)`. -/
def wL : QPoly := mul wh (sub (mul wb wU) (mul wh wV))

/-- `T = Q/6`. -/
def wT : QPoly := smul (1 / 6) wQ

/-- `d h = b² - h Y₀`. -/
def wdh : QPoly := sub (mul wb wb) (mul wh wY0)

/-- `q'(h)`, the derivative of `q` at fixed `a, b, d`:
`3(dh)(dh - h) - 2b²(bh + 2dh - h) + b³(2(h - X) - 1 + b)`. -/
def wdq : QPoly :=
  add (sub (smul 3 (mul wdh (sub wdh wh)))
      (smul 2 (mul (mul wb wb) (sub (add (mul wb wh) (smul 2 wdh)) wh))))
    (mul (pow nvC wb 3) (add (sub (smul 2 (sub wh wX)) (cC 1)) wb))

/-- `H = b X(1 + X) q'(h) h / 24`. -/
def wH : QPoly := smul (1 / 24) (mul (mul wb (mul wX (add (cC 1) wX))) (mul wdq wh))

/-- `W = HD`. -/
def wW : QPoly := mul wH wD

/-- The coefficients of `Cⱼ`: `(c, i, m, l)` stands for `c Lⁱ Tᵐ Wˡ`. -/
def cTab : ℕ → List (ℚ × ℕ × ℕ × ℕ)
  | 1 => [(1 / 2, 2, 0, 0), (3, 1, 1, 0), (15 / 2, 0, 2, 0), (3, 0, 0, 1)]
  | 2 => [(1, 3, 1, 0), (18, 2, 2, 0), (135, 1, 3, 0), (405, 0, 4, 0), (6, 2, 0, 1),
      (96, 1, 1, 1), (450, 0, 2, 1), (48, 0, 0, 2)]
  | 3 => [(9 / 2, 4, 2, 0), (144, 3, 3, 0), (2025, 2, 4, 0), (14580, 1, 5, 0),
      (89505 / 2, 0, 6, 0), (1, 4, 0, 1), (84, 3, 1, 1), (1962, 2, 2, 1), (19980, 1, 3, 1),
      (79785, 0, 4, 1), (192, 2, 0, 2), (4752, 1, 1, 2), (32040, 0, 2, 2), (1584, 0, 0, 3)]
  | 4 => [(27, 5, 3, 0), (1296, 4, 4, 0), (28350, 3, 5, 0), (349920, 2, 6, 0),
      (2416635, 1, 7, 0), (7413930, 0, 8, 0), (12, 5, 1, 1), (1062, 4, 2, 1), (34344, 3, 3, 1),
      (565380, 2, 4, 1), (4903740, 1, 5, 1), (18159390, 0, 6, 1), (84, 4, 0, 2),
      (7152, 3, 1, 2), (205416, 2, 2, 2), (2622240, 1, 3, 2), (13026420, 0, 4, 2),
      (9504, 2, 0, 3), (313344, 1, 1, 3), (2738880, 0, 2, 3), (78336, 0, 0, 4)]
  | _ => []

/-- `c Lⁱ Tᵐ Wˡ` for polynomials `L, T, W`. -/
def cTerm (L T W : QPoly) (t : ℚ × ℕ × ℕ × ℕ) : QPoly :=
  smul t.1 (mulB (pow nvC L t.2.1) (mulB (pow nvC T t.2.2.1) (pow nvC W t.2.2.2)))

/-- `Cⱼ(L, T, W)` for polynomials `L, T, W`. -/
def formOf (j : ℕ) (L T W : QPoly) : QPoly := TData.bsum 30 ((cTab j).map (cTerm L T W))

/-- `Cⱼ(L, T, W)` in the chart. -/
def formC (j : ℕ) : QPoly := formOf j wL wT wW

/-! ## The checks -/

/-- The weight of a monomial: `Q, U, V` have weight one and `D` has weight two. -/
def wtOf (m : Mon) : ℕ := m.getD 2 0 + m.getD 34 0 + m.getD 35 0 + 2 * m.getD 33 0

/-- Every term has weight at least `n`. -/
def wtGE (n : ℕ) (p : QPoly) : Bool := p.all fun t => decide (n ≤ wtOf t.1)

/-- Every term contains `D`. -/
def hasD (p : QPoly) : Bool := p.all fun t => decide (t.1.getD 33 0 ≠ 0)

/-- Every term has degree at most `n` in `U, V`. -/
def uvLE (n : ℕ) (p : QPoly) : Bool := p.all fun t => decide (t.1.getD 34 0 + t.1.getD 35 0 ≤ n)

/-- The variables of the normal forms: `h, Q, b, X, Y₀, D, U, V`. -/
def varsW : List ℕ := [0, 2, 30, 31, 32, 33, 34, 35]

/-- The normal form of `h^{3j} Ψⱼ(U/D, V/D)`. -/
def chartN (j : ℕ) : QPoly := nfOf (chartW j)

/-- The normal form of `Cⱼ(L, T, W)`. -/
def formN (j : ℕ) : QPoly := nfOf (formC j)

/-- `Eⱼ`: the difference of the normal forms. -/
def errN (j : ℕ) : QPoly := normalize (sub (chartN j) (formN j))

/-- The checks on the substitutions, which do not depend on `j`. -/
def baseW : Bool := Cen22.subsChk 2 30 subsW && Norm22.subsInt subsW

/-- **The weighted identity for `Ψⱼ`**: the universal polynomial has the right shape, the normal
forms are `7`-integral polynomials in the variables of the chart, and `Eⱼ` is `7`-integral with
only terms of weight at least `2j + 1`, each of which contains `D` and has degree at most `j + 1`
in `U, V`. -/
def wtChk (j : ℕ) : Bool :=
  let p := get psi4s j
  let n := nfOf (clearH (3 * j) (chart0 p))
  let c := nfOf (formC j)
  let e := normalize (sub n c)
  midChk p && divDOK p && intOK p && Norm22.varsOK varsW n && Norm22.varsOK varsW c &&
    intOK n && intOK c && intOK e && wtGE (2 * j + 1) e && hasD e && uvLE (j + 1) e

end Wt22

end NahmDR
