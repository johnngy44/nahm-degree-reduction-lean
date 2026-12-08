import NahmDR.Con24CDefs
import NahmDR.Con24L2Defs

/-!
# The chart `R1`: the census over `𝔽₄₉`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 15.6(iii)
and Section 17: the non-cusp places with `v(σ) = k` (chart `R1`: `‖XY − 1‖ = ‖t‖`) are excluded.
At such a place the residues `(h̄, δ̄)` satisfy `H̄₂ = H̄₃ = H̄₄ = 0`, the Frobenius condition
`N(h̄) = γh̄⁸ − β(h̄⁷ + h̄) + α = 0` (Lemma 15.3), `h̄ ≠ 0, −1`, `δ̄ ≠ 0` and `h̄δ̄ ≠ hL(h̄)`
(`δ̄ ≠ L(h̄)`).

For each of the `57` directions, `N` splits over `𝔽₄₉ = 𝔽₇[i]` (`i² = −1`): `N = c ∏ (X − e)`.
For each root `e ∉ {0, −1}` and each shift `(B, C)`, the polynomials `qⱼ(δ) = H̄ⱼ(e, δ)`
(`j = 2, 3, 4`, read off the two-variable literals; they do not involve `ρ`) have a common divisor
`g = A₂q₂ + A₃q₃ + A₄q₄` which splits over `𝔽₄₉`, `g = c₀ ∏ (X − d)`, and at each root `d` of `g`
either `d (e d − hL(e)) = 0` or the minor `∂ₕH̄₂ ∂_δH̄₄ − ∂ₕH̄₄ ∂_δH̄₂` does not vanish at `(e, d)`.
So at an `R1` place the minor of `(H₂, H₄)` is a unit and `h̄⁴⁹ = h̄`, `δ̄⁴⁹ = δ̄`.

The factorisations and the cofactors are computed by untrusted code (`splitR`, `gpxgcd`) and
checked by polynomial identities (`gpeq`).
-/

namespace NahmDR

namespace Con24

open FPoly

/-! ## `𝔽₄₉ = 𝔽₇[i]`, `i² = −1` -/

/-- `x₁ + x₂ i`. -/
abbrev F49 := ZMod 7 × ZMod 7

def gadd (x y : F49) : F49 := (x.1 + y.1, x.2 + y.2)

def gsub (x y : F49) : F49 := (x.1 - y.1, x.2 - y.2)

def gmul (x y : F49) : F49 := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- `𝔽₇ ⊂ 𝔽₄₉`. -/
def gof (c : ZMod 7) : F49 := (c, 0)

/-- The inverse (untrusted): `(x₁ − x₂ i)/(x₁² + x₂²)`. -/
def ginv (x : F49) : F49 :=
  let n := finv (x.1 * x.1 + x.2 * x.2)
  (x.1 * n, -(x.2 * n))

/-! ## Polynomials over `𝔽₄₉` -/

/-- A polynomial over `𝔽₄₉`, as the list of its coefficients. -/
abbrev GP := List F49

def gpadd : GP → GP → GP
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => gadd a b :: gpadd p q

def gpsmul (c : F49) : GP → GP
  | [] => []
  | a :: p => gmul c a :: gpsmul c p

def gpsub (p q : GP) : GP := gpadd p (gpsmul (-1, 0) q)

def gpmul : GP → GP → GP
  | [], _ => []
  | a :: p, q => gpadd (gpsmul a q) ((0, 0) :: gpmul p q)

/-- All coefficients vanish. -/
def gpzero : GP → Bool
  | [] => true
  | a :: l => decide (a = (0, 0)) && gpzero l

/-- Equality of the polynomials. -/
def gpeq (p q : GP) : Bool := gpzero (gpsub p q)

/-- The value at `x` (Horner). -/
def gpev : GP → F49 → F49
  | [], _ => (0, 0)
  | a :: l, x => gadd a (gmul x (gpev l x))

/-- The derivative, in Horner form: `(a + X l)′ = l + X l′`. -/
def gpder : GP → GP
  | [] => []
  | _ :: l => gpadd l ((0, 0) :: gpder l)

/-- `∏ (X − d)`. -/
def gprod : List F49 → GP
  | [] => [(1, 0)]
  | d :: ds => gpmul [gsub (0, 0) d, (1, 0)] (gprod ds)

/-! ## Division, gcd and roots (untrusted) -/

def gptrim (p : GP) : GP := (p.reverse.dropWhile fun a => decide (a = (0, 0))).reverse

def gplead (p : GP) : F49 := (gptrim p).getLastD (0, 0)

def gpshift (k : ℕ) (p : GP) : GP := List.replicate k (0, 0) ++ p

def gpdivAux (q : GP) : ℕ → GP → GP → GP × GP
  | 0, acc, p => (acc, p)
  | n + 1, acc, p =>
    let p' := gptrim p
    let q' := gptrim q
    if q'.length = 0 ∨ p'.length < q'.length then (acc, p')
    else
      let k := p'.length - q'.length
      let c := gmul (gplead p') (ginv (gplead q'))
      gpdivAux q n (gpadd acc (gpshift k [c])) (gpsub p' (gpshift k (gpsmul c q')))

/-- `(p div q, p mod q)`. -/
def gpdivmod (p q : GP) : GP × GP := gpdivAux q (p.length + 1) [] p

def gpxgcdAux : ℕ → GP → GP → GP → GP → GP → GP → GP × GP × GP
  | 0, r0, s0, t0, _, _, _ => (r0, s0, t0)
  | n + 1, r0, s0, t0, r1, s1, t1 =>
    if gpzero r1 then (r0, s0, t0)
    else
      let qr := gpdivmod r0 r1
      gpxgcdAux n r1 s1 t1 qr.2 (gpsub s0 (gpmul qr.1 s1)) (gpsub t0 (gpmul qr.1 t1))

/-- `(g, s, t)` with `s a + t b = g`. -/
def gpxgcd (a b : GP) : GP × GP × GP :=
  gpxgcdAux (a.length + b.length + 2) a [(1, 0)] [] b [] [(1, 0)]

/-- The `49` elements of `𝔽₄₉`. -/
def elems49 : List F49 :=
  (List.range 7).flatMap fun a => (List.range 7).map fun b => ((a : ZMod 7), (b : ZMod 7))

/-- Divide off the root `d` (at most `n` times), recording it. -/
def stripRoot (d : F49) : ℕ → GP × List F49 → GP × List F49
  | 0, st => st
  | n + 1, st =>
    if 2 ≤ (gptrim st.1).length ∧ gpev st.1 d = (0, 0) then
      stripRoot d n ((gpdivmod st.1 [gsub (0, 0) d, (1, 0)]).1, d :: st.2)
    else st

/-- The roots in `𝔽₄₉` with multiplicity, and the cofactor (a constant if `p` splits). -/
def splitR (p : GP) : GP × List F49 := elems49.foldl (fun st d => stripRoot d 10 st) (p, [])

/-! ## The census -/

/-- The value at `e ∈ 𝔽₄₉` of a polynomial over `𝔽₇`. -/
def fev49 : FP → F49 → F49
  | [], _ => (0, 0)
  | a :: l, e => gadd (gof a) (gmul e (fev49 l e))

/-- The value at `e` of the derivative (Horner form). -/
def fdv49 : FP → F49 → F49
  | [], _ => (0, 0)
  | _ :: l, e => gadd (fev49 l e) (gmul e (fdv49 l e))

/-- The check at a root `e` of `N` and a shift: `L₂, L₃, L₄` are the coefficients (polynomials
in `h` over `𝔽₇`) of the powers of `δ` in `H̄₂, H̄₃, H̄₄`. -/
def entR (a b g : ZMod 7) (L2 L3 L4 : List FP) (e : F49) : Bool :=
  let q2 := L2.map fun p => fev49 p e
  let q3 := L3.map fun p => fev49 p e
  let q4 := L4.map fun p => fev49 p e
  let mn := gpsub (gpmul (L2.map fun p => fdv49 p e) (gpder q4))
    (gpmul (L4.map fun p => fdv49 p e) (gpder q2))
  let hLe := gadd (gsub (gof a) (gmul (gof (b + b)) e)) (gmul (gof g) (gmul e e))
  let x := gpmul [(0, 0), (1, 0)] [gsub (0, 0) hLe, e]
  let c1 := gpxgcd q2 q3
  let c2 := gpxgcd c1.1 q4
  let A2 := gpmul c2.2.1 c1.2.1
  let A3 := gpmul c2.2.1 c1.2.2
  let sp := splitR c2.1
  let c0 := (gptrim sp.1).headD (0, 0)
  gpeq (gpadd (gpadd (gpmul A2 q2) (gpmul A3 q3)) (gpmul c2.2.2 q4)) c2.1 &&
    (gpeq c2.1 (gpsmul c0 (gprod sp.2)) && (decide (c0 ≠ (0, 0)) &&
      sp.2.all fun d => decide (gpev x d = (0, 0)) || decide (gpev mn d ≠ (0, 0))))

/-- `N = γh⁸ − β(h⁷ + h) + α`. -/
def nbarG (a b g : ZMod 7) : GP :=
  [gof a, gof (-b), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), gof (-b), gof g]

/-- No term involves `ρ`. -/
def rhoFree2 (N : Nest2) : Bool :=
  N.all fun M => M.all fun row => row.all fun t => decide (t.2.2.1 = 0)

/-- The census of one direction. -/
def r1Dir (l2 l3 l4 : Nest2) (d : ℕ × ℕ × ℕ) : Bool :=
  let a : ZMod 7 := d.1
  let b : ZMod 7 := d.2.1
  let g : ZMod 7 := d.2.2
  let C2 := l2.map (dirC a b g)
  let C3 := l3.map (dirC a b g)
  let C4 := l4.map (dirC a b g)
  let N := nbarG a b g
  let sp := splitR N
  let c := (gptrim sp.1).headD (0, 0)
  gpeq N (gpsmul c (gprod sp.2)) && (decide (c ≠ (0, 0)) &&
    sp.2.all fun e => decide (e = (0, 0)) || (decide (e = (-1, 0)) ||
      (List.range 7).all fun B => (List.range 7).all fun C =>
        entR a b g (C2.map (fpC (B : ZMod 7) (C : ZMod 7) 0))
          (C3.map (fpC (B : ZMod 7) (C : ZMod 7) 0)) (C4.map (fpC (B : ZMod 7) (C : ZMod 7) 0)) e))

/-- **The census of the chart `R1`.** -/
def r1OK : Bool :=
  let l2 := parseN2 sH2
  let l3 := parseN2 sH3
  let l4 := parseN2 sH4
  rhoFree2 l2 && (rhoFree2 l3 && (rhoFree2 l4 && Ent24.dirs57.all (r1Dir l2 l3 l4)))

/-- The directions whose census fails (for inspection; it is empty). -/
def r1Bad : List (ℕ × ℕ × ℕ) :=
  Ent24.dirs57.filter fun d => !r1Dir (parseN2 sH2) (parseN2 sH3) (parseN2 sH4) d

end Con24

end NahmDR
