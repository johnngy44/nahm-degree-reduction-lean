import NahmDR.Con24CDefs
import NahmDR.Con24L2Defs

/-!
# The flat fibres: the first-order census

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 15.3
(Proposition 15.13, Lemma 15.14, Proposition 15.16). The `24` flat fibres of the conic census are,
after the exchange `x ↔ y` and the normalisation `γ = 1` (`t := d`), the residues of four exact loci
`p*` (`Γ` the curve `XY = 1`):

| family | `(α, β)` | `(B, C)` | `R* = t r*` | `Γ = 0` | transverse coordinates |
|---|---|---|---|---|---|
| 1 | `(0, 0)` | `(1, c)` | `t/24 + c²/2` | `δ = h` | `α, β, B − 1, R − R*` |
| 2 | `(0, 0)` | `(2, t − 1/2)` | `t/24 + (t − 1/2)²/2` | `δ = h` | `α, β, B − 2, C − C*, R − R*` |
| 3 | `(1, −1)` | `(−c, c)` | `t/24 + c²/2` | `(h − t)δ = (h − t + 1)²` | `α − 1, β + 1, B + C, R − R*` |
| 4 | `(1, −1)` | `(−1/2, −1/2)` | `t/24 + 1/8` | as 3 | `α − 1, β + 1, B + 1/2, C + 1/2, R − R*` |

At a conic place over a datum `p = p* + 7^ν η` (`η` integral, `η̄ ≠ 0`) the first-order system is
`z̄ νⱼ(h̄) + λⱼ(η̄)(h̄) = 0` (`j = 1, …, 4`), where `νⱼ = ∂_δ H̄ⱼ` and `λⱼ(η̄) = Σ η̄ᵢ ∂ᵢ H̄ⱼ` on the
reduced curve, read off the two-variable literals `sHⱼ` (`H̄₁` is `H₁ − ρh³δ³`). For type `B`
(families 3, 4: `δ̄ = ḡ = (h̄ + 1)²/h̄`) both are multiplied by `h^M`, `M` the `δ`-degree of `sHⱼ`.

The census (`flatOK`), for each family, residue `c̄` and each `η̄ ∈ 𝔽₇ᵐ \ {0}`:
* `nuOK`: `ν₁, …, ν₄` have no common zero `≠ 0, −1` (certificate with `gp` a nonzero constant);
* `entOK`: a gcd of the six `Pᵢⱼ = νᵢλⱼ − νⱼλᵢ` is `hᵃ (h + 1)ᵇ gp`, `gp ≠ 0`, `deg gp ≤ 2`.

The first-order parts are computed with dual numbers (`evInD`, `evMidD`): one evaluation per
direction `i`, then `λⱼ(η̄) = Σ η̄ᵢ λⱼ⁽ⁱ⁾`.
-/

namespace NahmDR

namespace Con24

open FPoly

/-! ## Dual numbers -/

section Dual

variable {R : Type*} [CommRing R]

/-- `(x, x′)(y, y′) = (xy, xy′ + x′y)`. -/
def dmul (x y : R × R) : R × R := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

def dadd (x y : R × R) : R × R := (x.1 + y.1, x.2 + y.2)

def dpow (x : R × R) : ℕ → R × R
  | 0 => (1, 0)
  | n + 1 => dmul (dpow x n) x

/-- The inner part, with first-order inputs. -/
def evInD (a b g : R × R) : NIn → R × R
  | [] => (0, 0)
  | t :: l => dadd (dmul ((t.2.2.2.val : R), 0) (dmul (dpow a t.1) (dmul (dpow b t.2.1)
      (dpow g t.2.2.1)))) (evInD a b g l)

/-- A row, with first-order inputs. -/
def evMidD (a b g B C r : R × R) : NMid → R × R
  | [] => (0, 0)
  | t :: l => dadd (dmul (dmul (dpow B t.1) (dmul (dpow C t.2.1) (dpow r t.2.2.1)))
      (evInD a b g t.2.2.2)) (evMidD a b g B C r l)

end Dual

/-! ## The families -/

/-- The base residue `(α, β, γ, B, C, ρ)` of a family. -/
def famBase (f : ℕ) (c : ZMod 7) : List (ZMod 7) :=
  if f = 1 then [0, 0, 1, 1, c, 4 * c * c]
  else if f = 2 then [0, 0, 1, 2, 3, 1]
  else if f = 3 then [1, 6, 1, -c, c, 4 * c * c]
  else [1, 6, 1, 3, 3, 1]

/-- The transverse coordinates (indices into `α, β, γ, B, C, ρ`). -/
def famTv (f : ℕ) : List ℕ := if f = 1 ∨ f = 3 then [0, 1, 3, 5] else [0, 1, 3, 4, 5]

/-- Type `A` (`δ̄ = h̄`): families 1, 2; type `B` (`h̄ δ̄ = (h̄ + 1)²`): families 3, 4. -/
def famA (f : ℕ) : Bool := f = 1 ∨ f = 2

/-- The first-order input `k` in the direction `i`. -/
def dIn (base : List (ZMod 7)) (i k : ℕ) : ZMod 7 × ZMod 7 :=
  (base.getD k 0, if k = i then 1 else 0)

/-- A row at the base point, with first-order inputs in the direction `i`. -/
def rowD (base : List (ZMod 7)) (i : ℕ) (row : NMid) : ZMod 7 × ZMod 7 :=
  evMidD (dIn base i 0) (dIn base i 1) (dIn base i 2) (dIn base i 3) (dIn base i 4)
    (dIn base i 5) row

/-- The values of the rows (a polynomial in `h`). -/
def rowsV (base : List (ZMod 7)) (N : Nest) : FP := N.map fun row => (rowD base 6 row).1

/-- The first-order parts of the rows in the direction `i`. -/
def rowsD (base : List (ZMod 7)) (i : ℕ) (N : Nest) : FP := N.map fun row => (rowD base i row).2

/-- Type `A` (`g = h`): `(V, D) = (Σₘ hᵐ Nₘ, Σₘ m h^{m−1} Nₘ)` (Horner in `δ`). -/
def nuA (base : List (ZMod 7)) : Nest2 → FP × FP
  | [] => ([], [])
  | N :: M =>
    let r := nuA base M
    (fadd (rowsV base N) (fmul [0, 1] r.1), fadd r.1 (fmul [0, 1] r.2))

/-- Type `A`: `λ⁽ⁱ⁾ = Σₘ hᵐ ∂ᵢNₘ`. -/
def lamA (base : List (ZMod 7)) (i : ℕ) : Nest2 → FP
  | [] => []
  | N :: M => fadd (rowsD base i N) (fmul [0, 1] (lamA base i M))

/-- Type `B` (`g = (h + 1)²/h`): `(hᴷ V, hᴷ D)`. -/
def nuB (base : List (ZMod 7)) : ℕ → Nest2 → FP × FP
  | _, [] => ([], [])
  | K, N :: M =>
    let r := nuB base (K - 1) M
    (fadd (fmul (fpow [0, 1] K) (rowsV base N)) (fmul (fpow [1, 1] 2) r.1),
      fadd (fmul [0, 1] r.1) (fmul (fpow [1, 1] 2) r.2))

/-- Type `B`: `hᴷ λ⁽ⁱ⁾`. -/
def lamB (base : List (ZMod 7)) (i : ℕ) : ℕ → Nest2 → FP
  | _, [] => []
  | K, N :: M => fadd (fmul (fpow [0, 1] K) (rowsD base i N))
      (fmul (fpow [1, 1] 2) (lamB base i (K - 1) M))

/-- `νⱼ` for a literal. -/
def nuOf (f : ℕ) (base : List (ZMod 7)) (M : Nest2) : FP :=
  if famA f then (nuA base M).2 else (nuB base (M.length - 1) M).2

/-- `λⱼ⁽ⁱ⁾` for a literal. -/
def lamOf (f : ℕ) (base : List (ZMod 7)) (i : ℕ) (M : Nest2) : FP :=
  if famA f then lamA base i M else lamB base i (M.length - 1) M

/-- `Σᵢ ηᵢ λ⁽ⁱ⁾` over the transverse coordinates. -/
def lamEta : List ℕ → List (ZMod 7) → List FP → FP
  | i :: is, e :: es, L :: Ls => fadd (fsmul e L) (lamEta is es Ls)
  | _, _, _ => []

/-! ## Certificates -/

/-- A gcd of a list with cofactors (untrusted): `(g, As)` with `Σ Aᵢ Pᵢ = g`. -/
def gcdL : List FP → FP × List FP
  | [] => ([], [])
  | P :: Ps =>
    let r := gcdL Ps
    let x := fxgcd P r.1
    (x.1, x.2.1 :: r.2.map (fmul x.2.2))

/-- The certificate `Σ Aᵢ Pᵢ = g = hᵃ (h + 1)ᵇ gp` (untrusted). -/
def mkCertL (Ps : List FP) : Cert :=
  let r := gcdL Ps
  let sa := stripX0 (r.1.length + 1) r.1
  let sb := fstripX1 (sa.2.length + 1) sa.2
  { As := r.2, g := r.1, a := sa.1, b := sb.1, w := [1], v := [1], c := 0, gp := sb.2 }

/-- `Pᵢⱼ = νᵢλⱼ − νⱼλᵢ` for the six pairs. -/
def pairsP (nu la : List FP) : List FP :=
  let p := fun i j => fsub (fmul (nu.getD i []) (la.getD j [])) (fmul (nu.getD j []) (la.getD i []))
  [p 0 1, p 0 2, p 0 3, p 1 2, p 1 3, p 2 3]

/-- All vectors in `𝔽₇ᵐ`. -/
def allV : ℕ → List (List (ZMod 7))
  | 0 => [[]]
  | m + 1 => (List.range 7).flatMap fun c => (allV m).map fun v => (c : ZMod 7) :: v

/-- The check for one direction `η̄`. -/
def etaOK (tv : List ℕ) (nu : List FP) (lb : List (List FP)) (e : List (ZMod 7)) : Bool :=
  let Ps := pairsP nu (lb.map (lamEta tv e))
  certChk Ps [1] 2 (mkCertL Ps)

/-- The census of one family and one residue `c̄`. -/
def flatFib (f : ℕ) (c : ZMod 7) : Bool :=
  let base := famBase f c
  let tv := famTv f
  let nu := litH.map (nuOf f base)
  let lb := litH.map fun M => tv.map fun i => lamOf f base i M
  (certChk nu [1] 0 (mkCertL nu)) &&
    (allV tv.length).all fun e => (e.all fun x => decide (x = 0)) || etaOK tv nu lb e

/-- **The flat census**: families 1, 3 for all `c̄`, families 2, 4 at `c̄ = 3`. -/
def flatOK : Bool :=
  ((List.range 7).all fun c => flatFib 1 (c : ZMod 7) && flatFib 3 (c : ZMod 7)) &&
    (flatFib 2 3 && flatFib 4 3)

end Con24

end NahmDR
