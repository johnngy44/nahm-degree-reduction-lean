import NahmDR.Con24Defs
import NahmDR.Ent24JacDefs

/-!
# The conic chart: the exact first two equations and their divided differences

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 17 (the
unique lifts of the conic places). In the chart `a = tα`, `b = 1 + tβ`, `d = tγ`, `D = tδ`,

  `t^{2j} Fⱼ = h^{3j} Ψⱼ`   (`j = 1, 2`)

with `Fⱼ` a `7`-integral polynomial in `h, α, β, γ, B, C, t, δ` (`fEx`): it is
`t^{−2j} Σ_m δ^m t^{m+e_m} S^{e_m} K̃ⱼₘ(tα, tβ, tγ)` over all degrees `m ≤ 3j` in `D, U, V`.
With `ρ = t r`, `G₁ = F₁ − ρ h³ δ³` and `G₂ = F₂` vanish at a conic place with `Ψ₁ = r D³` and
`Ψ₂ = 0`. For a second point `(h′, δ′)` in the variables `x₂₀`, `x₂₁`,

  `Gⱼ(h, δ) − Gⱼ(h′, δ′) = (h − h′) Q^hⱼ + (δ − δ′) Q^δⱼ`

exactly (`ddG`). Variables: `0: h`, `3: α`, `4: β`, `5: γ`, `6: B`, `7: C`, `16: t`, `18: δ`,
`19: ρ`, `20: h′`, `21: δ′`, `26: 1/h` (only before cancelling).
-/

namespace NahmDR

namespace Con24

open Calc QPoly Univ Deriv7 Cen22 Trunc22 Wt22 Cusp24

/-- `a ↦ tα`, `β ↦ tβ`, `d ↦ tγ`. -/
def scaleT (K : QPoly) : QPoly :=
  substVarB 5 (mul zt zd) (substVarB 4 (mul zt zbe) (substVarB 3 (mul zt za) K))

/-- `1 + tβ`. -/
def zbt : QPoly := add (cC 1) (mul zt zbe)

/-- `S = q/t = γ(tγ − 1)h³ − (1 + tβ)²(β + 2γ)h² + (1 + tβ)³(2α + β)h − (1 + tβ)³α(tα − 1)`. -/
def sPt : QPoly :=
  sub (add (sub (mul (mul zd (sub (mul zt zd) (cC 1))) (pow nvC zh 3))
      (mul (mul (mul zbt zbt) (add zbe (smul 2 zd))) (pow nvC zh 2)))
      (mul (mul (pow nvC zbt 3) (add (smul 2 za) zbe)) zh))
    (mul (pow nvC zbt 3) (mul za (sub (mul zt za) (cC 1))))

/-- `δ^m t^{m+e_m} S^{e_m} K̃ⱼₘ(tα, tβ, tγ)`. -/
def fTerm (j m : ℕ) (p : QPoly) : QPoly :=
  mul (pow nvC zdel m) (mul (pow nvC zt (m + qExp j m))
    (mul (pow nvC sPt (qExp j m)) (scaleT (kTil j m p))))

/-- `Σ_{m < M}`. -/
def fSum (j : ℕ) (p : QPoly) : ℕ → QPoly
  | 0 => []
  | M + 1 => add (fSum j p M) (fTerm j M p)

/-- Lower the exponent of `xᵢ` by `n`. -/
def lowerV (i n : ℕ) (p : QPoly) : QPoly := p.map fun t => (t.1.set i (t.1.getD i 0 - n), t.2)

/-- Every term contains `xᵢⁿ`. -/
def hasV (i n : ℕ) (p : QPoly) : Bool :=
  p.all fun t => decide (n ≤ t.1.getD i 0) && decide (i < t.1.length)

/-- The sum before division by `t^{2j}`. -/
def fRaw (j : ℕ) (p : QPoly) : QPoly := cancelXW (fSum j p (3 * j + 1))

/-- `Fⱼ`. -/
def fEx (j : ℕ) (p : QPoly) : QPoly := lowerV 16 (2 * j) (fRaw j p)

/-- `G₁ = F₁ − ρ h³ δ³`. -/
def gOne : QPoly :=
  sub (fEx 1 (chartN 1)) (mul (xC 19) (mul (pow nvC zh 3) (pow nvC zdel 3)))

/-- `G₂ = F₂`. -/
def gTwo : QPoly := fEx 2 (chartN 2)

/-- `G` at `(h′, δ′)`. -/
def gS (g : QPoly) : QPoly := substVarB 18 (xC 21) (substVarB 0 (xC 20) g)

/-- `Q^h`. -/
def qH (g : QPoly) : QPoly := Ent24.ddq 0 20 g

/-- `Q^δ`. -/
def qD (g : QPoly) : QPoly := Ent24.ddq 18 21 (substVarB 0 (xC 20) g)

/-- The minor `Q^h₁ Q^δ₂ − Q^h₂ Q^δ₁`. -/
def jmP : QPoly := sub (mul (qH gOne) (qD gTwo)) (mul (qH gTwo) (qD gOne))

/-- The identity of divided differences and the integrality of `G`, `Q^h`, `Q^δ`. -/
def ddG (g : QPoly) : Bool :=
  Ent24.zeroP (normalize (sub (sub g (gS g))
      (add (mul (sub (xC 0) (xC 20)) (qH g)) (mul (sub (xC 18) (xC 21)) (qD g))))) &&
    (intOK g && (intOK (qH g) && (intOK (qD g) && Ent24.freeL [20, 21, 26] g)))

/-- The checks for `Fⱼ`, given `p = chartN j`: no terms of degree above `3j` in `D, U, V`; the parts
contain `Q^{e_m}`; `K̃ⱼₘ` has the variables `varsH`; `t^{2j}` divides the sum. -/
def fChk (j : ℕ) (p : QPoly) : Bool :=
  decide (restD (3 * j + 1) p = []) &&
    ((List.range (3 * j + 1)).all fun m =>
      preOK j m p && Norm22.varsOK varsH (kTil j m p)) &&
    hasV 16 (2 * j) (fRaw j p)

/-- All checks. -/
def uChk : Bool :=
  fChk 1 (chartN 1) && (fChk 2 (chartN 2) && (ddG gOne && ddG gTwo))

end Con24

end NahmDR
