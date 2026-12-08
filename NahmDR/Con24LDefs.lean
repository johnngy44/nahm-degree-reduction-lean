import NahmDR.Con24Lit
import NahmDR.Con24UDefs

/-!
# The conic census: the residue polynomials

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 17. At a
conic place, `δ ≡ L(h) = α/h − 2β + γh`, and the leading forms give the residue equations

  `P₁ = H₁(h, L(h)) − ρ h³ L(h)³ ≡ 0`,   `Pⱼ = Hⱼ(h, L(h)) ≡ 0` (`j = 2, 3, 4`)

(`ρ = t r`). The minor of `conic_unique` reduces on the diagonal `h′ = h`, `δ = δ′ = L(h)`,
`t = 0` to the product of the four factors `h ∂ₕG₁`, `∂_δ G₁`, `h ∂ₕG₂`, `∂_δ G₂`.

These eight polynomials (in `h, α, β, γ, B, C, ρ`) are given modulo `7` as nested literals
(`Con24Lit.lean`): `Σₖ hᵏ Σ Bᵉ⁶ Cᵉ⁷ ρᵉ¹⁹ Σ c αᵉ³ βᵉ⁴ γᵉ⁵`. The checks `chkP j` and `chkQ`
compare them with the polynomials computed here: the difference has all coefficients divisible
by `7`. The census (`Con24CDefs.lean`) only reads the literals.
-/

namespace NahmDR

namespace Con24

open Calc QPoly Univ Deriv7 Cen22 Trunc22 Wt22 Cusp24

/-! ## Nested polynomials -/

/-- Terms `c α^{e₃} β^{e₄} γ^{e₅}`, as `(e₃, e₄, e₅, c)`. -/
abbrev NIn := List (ℕ × ℕ × ℕ × ZMod 7)

/-- Terms `B^{e₆} C^{e₇} ρ^{e₁₉} · p`, as `(e₆, e₇, e₁₉, p)`. -/
abbrev NMid := List (ℕ × ℕ × ℕ × NIn)

/-- `Σₖ hᵏ · rowₖ`. -/
abbrev Nest := List NMid

section Ev

variable {R : Type*} [CommRing R]

/-- The value of the inner part. -/
def evIn (a b g : R) : NIn → R
  | [] => 0
  | t :: l => (t.2.2.2.val : R) * (a ^ t.1 * (b ^ t.2.1 * g ^ t.2.2.1)) + evIn a b g l

/-- The value of a row. -/
def evMid (a b g B C r : R) : NMid → R
  | [] => 0
  | t :: l => B ^ t.1 * (C ^ t.2.1 * r ^ t.2.2.1) * evIn a b g t.2.2.2 + evMid a b g B C r l

/-- The value of a nested polynomial (Horner in `h`). -/
def evN (h a b g B C r : R) : Nest → R
  | [] => 0
  | row :: N => evMid a b g B C r row + h * evN h a b g B C r N

end Ev

/-! ## Reading the literals (untrusted) -/

/-- The digit strings of a list of characters. -/
def toksAux : List Char → ℕ → Bool → List ℕ → List ℕ
  | [], n, b, acc => (if b then n :: acc else acc).reverse
  | c :: cs, n, b, acc =>
    if c.isDigit then toksAux cs (10 * n + (c.toNat - 48)) true acc
    else toksAux cs 0 false (if b then n :: acc else acc)

/-- The numbers of a string. -/
def toks (s : String) : List ℕ := toksAux s.toList 0 false []

/-- `k` inner terms. -/
def pIn : ℕ → List ℕ → NIn × List ℕ
  | 0, ts => ([], ts)
  | k + 1, e3 :: e4 :: e5 :: c :: ts =>
    let r := pIn k ts
    ((e3, e4, e5, (c : ZMod 7)) :: r.1, r.2)
  | _ + 1, _ => ([], [])

/-- `k` terms of a row. -/
def pMid : ℕ → List ℕ → NMid × List ℕ
  | 0, ts => ([], ts)
  | k + 1, e6 :: e7 :: e19 :: n :: ts =>
    let a := pIn n ts
    let r := pMid k a.2
    ((e6, e7, e19, a.1) :: r.1, r.2)
  | _ + 1, _ => ([], [])

/-- `k` rows. -/
def pRows : ℕ → List ℕ → Nest × List ℕ
  | 0, ts => ([], ts)
  | k + 1, n :: ts =>
    let a := pMid n ts
    let r := pRows k a.2
    (a.1 :: r.1, r.2)
  | _ + 1, [] => ([], [])

/-- The nested polynomial of a literal. -/
def parseN (s : String) : Nest :=
  match toks s with
  | n :: ts => (pRows n ts).1
  | [] => []

/-- `P₁, …, P₄`. -/
def litP : List Nest := [parseN sP1, parseN sP2, parseN sP3, parseN sP4]

/-- `h ∂ₕG₁`, `∂_δ G₁`, `h ∂ₕG₂`, `∂_δ G₂`. -/
def litQ : List Nest := [parseN sQh1, parseN sQd1, parseN sQh2, parseN sQd2]

/-! ## The nested polynomials as polynomials -/

/-- The inner part, in the variables `3, 4, 5`. -/
def inQ : NIn → QPoly
  | [] => []
  | t :: l => add (mul (cC t.2.2.2.val) (mul (pow nvC za t.1) (mul (pow nvC zbe t.2.1)
      (pow nvC zd t.2.2.1)))) (inQ l)

/-- A row, in the variables `3, 4, 5, 6, 7, 19`. -/
def midQ : NMid → QPoly
  | [] => []
  | t :: l => add (mul (mul (pow nvC zB t.1) (mul (pow nvC zC t.2.1) (pow nvC (xC 19) t.2.2.1)))
      (inQ t.2.2.2)) (midQ l)

/-- `Σₖ hᵏ · rowₖ`, in the variables `0, 3, 4, 5, 6, 7, 19`. -/
def ofNest : Nest → QPoly
  | [] => []
  | r :: N => add (midQ r) (mul zh (ofNest N))

/-! ## The polynomials computed in Lean -/

/-- `L(h) = α · (1/h) − 2β + γh`. -/
def zLp : QPoly := add (sub (mul za zhi) (smul 2 zbe)) (mul zd zh)

/-- `H₁ − ρ h³ δ³` (`ρ = x₁₉`) and `Hⱼ` (`j ≥ 2`), from `H`. -/
def hQof (j : ℕ) (H : QPoly) : QPoly :=
  if j = 1 then sub H (mul (xC 19) (mul (pow nvC zh 3) (pow nvC zdel 3))) else H

/-- `H₁ − ρ h³ δ³`, `Hⱼ`. -/
def hQ (j : ℕ) : QPoly := hQof j (hP j)

/-- `Pⱼ`: `δ = L(h)`, and `h · (1/h) = 1`. -/
def mP (j : ℕ) : QPoly := cancelXW (substVarB 18 zLp (hQ j))

/-- The variables of `Hⱼ`. -/
def vP : List ℕ := [0, 3, 4, 5, 6, 7, 18, 26]

/-- The check for `Pⱼ`, given `H = Hⱼ` (so that `Hⱼ` is computed once): `Hⱼ` has the
variables `vP`, `H₁ − ρh³δ³`, `Hⱼ` are `7`-integral, and `Pⱼ` agrees with the literal `s`
modulo `7`. -/
def chkWith (j : ℕ) (H : QPoly) (s : String) : Bool :=
  Norm22.varsOK vP H && (intOK (hQof j H) &&
    smallOK (normalize (sub (padC (cancelXW (substVarB 18 zLp (hQof j H))))
      (padC (ofNest (parseN s))))))

/-- The check for `Pⱼ`. -/
def chkP (j : ℕ) (s : String) : Bool := chkWith j (hP j) s

/-- The diagonal: `t = 0`, `h′ = h`, `δ′ = L(h)`, `δ = L(h)`. -/
def subD (F : QPoly) : QPoly :=
  substVarB 18 zLp (substVarB 21 zLp (substVarB 20 zh (substVarB 16 (cC 0) F)))

/-- `h^M F` on the diagonal, with `h · (1/h) = 1`. -/
def mF (M : ℕ) (F : QPoly) : QPoly := cancelXW (mul (pow nvC zh M) (subD F))

/-- The check for a factor of the minor: `F` is free of `1/h`, `7`-integral, and `h^M F` on the
diagonal agrees with the literal `s` modulo `7`. -/
def fChkL (M : ℕ) (F : QPoly) (s : String) : Bool :=
  Ent24.freeL [26] F && (intOK F &&
    smallOK (normalize (sub (padC (mF M F)) (padC (ofNest (parseN s))))))

/-- The checks for the four factors, given `G₁`, `G₂`. -/
def chkQWith (g1 g2 : QPoly) : Bool :=
  fChkL 1 (qH g1) sQh1 && (fChkL 0 (qD g1) sQd1 && (fChkL 1 (qH g2) sQh2 &&
    fChkL 0 (qD g2) sQd2))

/-- The checks for the four factors of the minor. -/
def chkQ : Bool := chkQWith gOne gTwo

end Con24

end NahmDR
