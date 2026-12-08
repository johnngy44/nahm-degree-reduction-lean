import NahmDR.Trunc23Defs
import NahmDR.Norm22Defs
import NahmDR.T1Lit5

/-!
# The mixed chart of Section 23.8: the computation

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.8. On the
flat curve fibres of the leading census of Section 23 the first-order equations of Section 22.5
vanish in one direction: the fibre lies on an *exact family*, on which `λ₂ = ⋯ = λ₅ = 0` and `λ₁`
is fixed, for every value of `θ = 1/B`. The paper expands the equations around the exact family.

## The chart

The six exact families come in three pairs exchanged by the reflection `J` (`ReflectJ.lean`); the
computation is made for one family of each pair. With `θ = 1/B`, `v = C/B`, the parameters are

| family | curve | `b` | `d` | `v` | `c₁` | `c₁ρ` |
|---|---|---|---|---|---|---|
| `S₁` (sum) | `X = T`, `Y = -1 - T + Ω` | `a + u` | `1 + a + 2u + e₁` | `1 - θ/2 + e₂` | `1` | `θ²/12 + e₃` |
| `P₁` (product) | `X = T`, `Y = W + Ω` | `1 + au + e₁` | `au² + e₂` | `θ + u` | `2a` | `1 + aθ²/12 + e₃` |
| `P₂` (product) | `X = T`, `Y = W + Ω` | `1 - a + au + e₁` | `a(u - 1)² + e₂` | `u - 1` | `2a` | `1 + aθ²/12 + e₃` |

with `W = 1/T`. At `u = e₁ = e₂ = e₃ = Ω = 0` the point lies on the exact family; the base point
`(a, b, d, X, Y)` does not depend on `θ`, which enters only through `v` and `c₁ρ`. The layout is
the one of `Norm22Defs.lean` (`FamData`): `T = x₀`, `W = x₁` (moved to `x₂₆` at the end), the
universal variables at `2, …, 29`, `a = x₃₀`, `u = x₃₁`, `Ω = x₃₂`, `e₁ = x₃₃`, `e₂ = x₃₄`,
`θ = x₃₅`, and `e₃ = x₂₉` after the chain.

## The equations

The equation of order `j` is `Eⱼ = θ^{j+1} Ψⱼ = Σₖ θ^{j+1-k} Φₖ`, where `Φₖ` is the part of shift
degree `k` at the shifts `(1, v)` (`Top5.eval_scaleBC_sPart`); `E₁` is `c₁ θ² Ψ₁ - c₁ρ 𝔇³`. At the
base point `Eⱼ` vanishes for every `θ` (the exact family). So `Eⱼ` is the difference of its value
and its value at the base point, and

* the parts of shift degree `k ≤ j - 1` change by at most `‖θ‖² max(‖u‖, ‖eᵢ‖, ‖Ω‖)`
  (Lipschitz; `‖θ‖ ≤ 1/7`), which is negligible;
* the parts of shift degree `j + 1` (`topⱼ`) and `j` (`subⱼ`) are carried through the chain of
  substitutions with `Trunc23.substAllK`: every power of `u` alone and of `θ` alone and the
  product `θu` are kept, and the terms of first order in `Ω, e₁, e₂` without `θ, u`.

What is computed:

* `exChk F P j`: the exact family. With the universal `Ψⱼ` (`P = psiL j`), the base point
  (`subsB`: the substitutions at `u = Ω = e₁ = e₂ = 0`), and `θ` symbolic, the sum
  `Σₖ θ^{j+1-k} Φₖ` (and `c₁ (⋯) - c₁ρ 𝔇³` for `j = 1`) is `0` once `T W = 1` is used.
* `qOf`: `(topⱼ - topⱼ(base)) + θ (subⱼ - subⱼ(base))` from the two chains and the two base values
  (and `c₁ (⋯) - (c₁ρ 𝔇³ - c₁ρ 𝔇³(base))` for `j = 1`).
* `postM`: move `W` to `x₂₆`, cancel `T W = 1`, keep the terms of order `0` with `θu` (all others
  must have cancelled: `shape0`) and the terms of first order in `Ω, e₁, e₂, e₃` without `θ, u`.
  Then `toGM` writes `θu ↦ ν₄`, `Ω ↦ ω`, `eᵢ ↦ νᵢ` (places `6, 1, 3, 4, 5`): the equation divided
  by the scale, in the layout of `Norm22Defs.lean`.
* `mixAll`: all checks, and the census `Norm22.censusG` of the fibres (residue `0` of `u` at the
  place of `f`).
-/

namespace NahmDR

namespace Mix23

open Calc QPoly Univ Deriv7 FPoly Top5 Cen22 Trunc22 Trunc23 Norm22

/-! ## The chart -/

/-- `u`, the distance from the exact family. -/
def zU : QPoly := xC 31

/-- `θ = 1/B`. -/
def zTh : QPoly := xC 35

/-- `e₃` (only in `c₁ρ`, after the chain). -/
def zE3 : QPoly := xC 29

/-- The exact sum family `S₁`. -/
def mixS1 : FamData :=
  ⟨yT, sub (neg (cC 1)) yT, add yA zU, add (add (add (cC 1) yA) (smul 2 zU)) y1,
    add (sub (cC 1) (smul (1 / 2) zTh)) y2, cC 1, add (smul (1 / 12) (mul zTh zTh)) zE3⟩

/-- The exact product family `P₁`. -/
def mixP1 : FamData :=
  ⟨yT, yW, add (add (cC 1) (mul yA zU)) y1, add (mul yA (mul zU zU)) y2, add zTh zU, smul 2 yA,
    add (add (cC 1) (smul (1 / 12) (mul yA (mul zTh zTh)))) zE3⟩

/-- The exact product family `P₂`. -/
def mixP2 : FamData :=
  ⟨yT, yW, add (add (sub (cC 1) yA) (mul yA zU)) y1,
    add (mul yA (mul (sub zU (cC 1)) (sub zU (cC 1)))) y2, sub zU (cC 1), smul 2 yA,
    add (add (cC 1) (smul (1 / 12) (mul yA (mul zTh zTh)))) zE3⟩

/-! ## The base point -/

/-- The substitutions `u = Ω = e₁ = e₂ = 0`. -/
def zsL : List (ℕ × QPoly) := [(31, cC 0), (32, cC 0), (33, cC 0), (34, cC 0)]

/-- `u = Ω = e₁ = e₂ = 0`. -/
def zs (p : QPoly) : QPoly := substAll zsL p

/-- Also `e₃ = 0`. -/
def zsR (p : QPoly) : QPoly := substVar 29 (cC 0) (zs p)

/-- The substitutions of the chart at the base point. -/
def subsB (F : FamData) : List (ℕ × QPoly) := (subsN F).map fun is => (is.1, zs is.2)

/-! ## The universal `Ψⱼ` -/

/-- The universal `Ψⱼ` (`j ≤ 5`) from the literals of `BPPsi.lean` and `T1Lit5.lean`, sorted. -/
def psiL (j : ℕ) : QPoly :=
  if j = 5 then
    normalize (T1.psi5Part 1 ++ T1.psi5Part 2 ++ T1.psi5Part 3 ++ T1.psi5Part 4 ++ T1.psi5Part 5)
  else normalize (BP.psiLit j)

/-- Every term has shift degree at most `j + 1`. -/
def sdegChk (P : QPoly) (j : ℕ) : Bool := P.all fun t => decide (sdeg t.1 ≤ j + 1)

/-! ## The exact family -/

/-- A part of `Ψⱼ` at the base point of the chart. -/
def exPart (F : FamData) (p : QPoly) : QPoly := substAll (subsB F) (padC p)

/-- `Σₖ θ^{j+1-k} Φₖ` at the base point (`k = 0, …, j + 1`). -/
def exSum (F : FamData) (P : QPoly) (j : ℕ) : QPoly :=
  ((List.range (j + 1 + 1)).map fun k =>
    mul (pow nvC zTh (j + 1 - k)) (exPart F (sPart k P))).foldr add []

/-- The equation of order `j` at the base point. -/
def exEq (F : FamData) (P : QPoly) (j : ℕ) : QPoly :=
  if j = 1 then sub (mul F.c1 (exSum F P 1)) (mul (zsR F.rho) (pow nvC (zs (famD F)) 3))
  else exSum F P j

/-- A polynomial vanishes once `W` is moved to `x₂₆` and `T W = 1` is used. -/
def zeroTW (e : QPoly) : Bool := (cancelXW (substVar 1 (xC 26) e)).isEmpty

/-- **The exact family**: the equation vanishes at the base point once `T W = 1`. -/
def exChk (F : FamData) (P : QPoly) (j : ℕ) : Bool := zeroTW (exEq F P j)

/-! ## The two chains -/

/-- The small variables of first order during the chain: `Ω, e₁, e₂`. -/
def LC : List ℕ := [32, 33, 34]

/-- A part of `Ψⱼ` in the chart, with the filters of `Trunc23` (`θ = x₃₅`, `u = x₃₁`). -/
def rPart (F : FamData) (p : QPoly) : (QPoly × QPoly) × Bool :=
  substAllK 35 31 LC (subsN F) (startK 35 31 LC (padC p))

/-- The starting pair is `7`-integral and its second part is of first order. -/
def startOK (p : QPoly) : Bool := pairOK LC (startK 35 31 LC (padC p))

/-- The difference of the equation and its value at the base point, from the two chains
`rt, rs` and the two base values `eT, eS` of `topⱼ`, `subⱼ`. -/
def qOf (F : FamData) (j : ℕ) (rt rs : QPoly × QPoly) (eT eS : QPoly) : QPoly :=
  let q := add (sub (add rt.1 rt.2) eT) (mul zTh (sub (add rs.1 rs.2) eS))
  if j = 1 then
    sub (mul F.c1 q)
      (sub (mul F.rho (pow nvC (famD F) 3)) (mul (zsR F.rho) (pow nvC (zs (famD F)) 3)))
  else q

/-! ## Dividing by the scale -/

/-- The small variables of first order after the chain: `Ω, e₁, e₂, e₃`. -/
def L2M : List ℕ := [32, 33, 34, 29]

/-- The variables after the chain. -/
def vsM : List ℕ := [0, 26, 29, 30, 31, 32, 33, 34, 35]

/-- Every term of order `0` is a multiple of `θu`. -/
def shape0 (p : QPoly) : Bool := p.all fun t => t.1.getD 35 0 == 1 && t.1.getD 31 0 == 1

/-- The monomials have `36` places. -/
def len36 (p : QPoly) : Bool := p.all fun t => t.1.length == 36

/-- Divide a monomial of first order by the scale: `θu ↦ ν₄`, `Ω ↦ ω`, `eᵢ ↦ νᵢ`. -/
def gmMon (m : Mon) : Mon :=
  if m.getD 35 0 = 1 then ((m.set 35 0).set 31 0).set 6 1
  else if m.getD 32 0 = 1 then (m.set 32 0).set 1 1
  else if m.getD 33 0 = 1 then (m.set 33 0).set 3 1
  else if m.getD 34 0 = 1 then (m.set 34 0).set 4 1
  else (m.set 29 0).set 5 1

/-- The equation divided by the scale. -/
def toGM (p : QPoly) : QPoly := normalize (p.map fun t => (gmMon t.1, t.2))

/-- Move `W`, cancel `T W = 1`, keep the terms `θu` of order `0` and the terms of first order
without `θ, u`; divide by the scale. The flag: `7`-integral, `36` places, the variables of `vsM`,
every kept term of order `0` is a multiple of `θu`, and the result is `7`-integral. -/
def postM (q : QPoly) : QPoly × Bool :=
  let RW := cancelXW (substVar 1 (xC 26) q)
  let FF := startK 35 31 L2M RW
  let G := toGM (FF.1 ++ FF.2)
  (G, intOK RW && len36 RW && varsOK vsM RW && shape0 FF.1 && intOK G)

/-! ## One equation, all checks -/

/-- The equation of order `j` divided by the scale, with the flag of all its checks. -/
def oneJ (F : FamData) (j : ℕ) : QPoly × Bool :=
  let P := psiL j
  let rt := rPart F (get tops j)
  let rs := rPart F (get subs j)
  let eT := exPart F (get tops j)
  let eS := exPart F (get subs j)
  let post := postM (qOf F j rt.1 rs.1 eT eS)
  (post.1, midChk P && sdegChk P j && exChk F P j && midChk (get tops j) &&
    midChk (get subs j) && intOK (padC (get tops j)) && intOK (padC (get subs j)) &&
    startOK (get tops j) && startOK (get subs j) && rt.2 && rs.2 && post.2)

/-- The checks of the substitutions and the multipliers of a family. -/
def baseM (F : FamData) : Bool :=
  baseF F && subsChk 2 30 (subsB F) && intOK (zsR F.rho)

/-- **All checks and the census of a family, in one pass.** -/
def mixAll (dual : Bool) (F : FamData) (fibs : List (ℕ × ℕ)) : Bool :=
  let o1 := oneJ F 1
  let o2 := oneJ F 2
  let o3 := oneJ F 3
  let o4 := oneJ F 4
  let o5 := oneJ F 5
  baseM F && o1.2 && o2.2 && o3.2 && o4.2 && o5.2 &&
    censusG dual ⟨o1.1, o2.1, o3.1, o4.1, o5.1⟩ (famDc F) fibs

/-- The fibres of `S₁`: `(a, b) ≡ (a, a)`, `a = 0, …, 6`; the residue of `u` is `0`. -/
def fibsS1 : List (ℕ × ℕ) := (List.range 7).map fun a => (a, 0)

/-- The fibres of `P₁` (`(a, v) ≡ (a, 0)`) and of `P₂` (`(a, v) ≡ (a, 6)`), `a = 1, …, 6`. -/
def fibsP : List (ℕ × ℕ) := (List.range 6).map fun a => (a + 1, 0)

/-! ## For inspection -/

/-- One equation, for inspection: the numbers of terms along the computation (`Ψⱼ`, the two
chains, the two base values, the base equation before the cancellation, `q`, `q` after the
cancellation, the two kept parts, the result), the individual checks of `oneJ`, and the result
(the first component of `oneJ`). -/
def runJ (F : FamData) (j : ℕ) : List ℕ × List Bool × QPoly :=
  let P := psiL j
  let rt := rPart F (get tops j)
  let rs := rPart F (get subs j)
  let eT := exPart F (get tops j)
  let eS := exPart F (get subs j)
  let q := qOf F j rt.1 rs.1 eT eS
  let RW := cancelXW (substVar 1 (xC 26) q)
  let FF := startK 35 31 L2M RW
  let G := toGM (FF.1 ++ FF.2)
  let ex := exEq F P j
  ([P.length, rt.1.1.length + rt.1.2.length, rs.1.1.length + rs.1.2.length, eT.length,
      eS.length, ex.length, q.length, RW.length, FF.1.length, FF.2.length, G.length],
    [midChk P, sdegChk P j, zeroTW ex, midChk (get tops j), midChk (get subs j),
      intOK (padC (get tops j)), intOK (padC (get subs j)), startOK (get tops j),
      startOK (get subs j), rt.2, rs.2, intOK RW, len36 RW, varsOK vsM RW, shape0 FF.1,
      intOK G],
    G)

end Mix23

end NahmDR
