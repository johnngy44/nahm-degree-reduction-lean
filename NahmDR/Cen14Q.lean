import NahmDR.Cen14
import Mathlib.Algebra.QuadraticAlgebra

/-!
# The single-point census at quadratic centres: the computation (Section 14)

"Classification of symmetric rank-two modular Nahm sums" (arXiv:2611.12868), Section 14.
At a quadratic E-dead centre the residue of the centre is a root of an irreducible quadratic
`h = x² + h₁x + h₀` over `𝔽₇`. The base point is a root `θ` of `h` (`Disc14` needs no Hensel lift),
and the census computes in `QT = T[θ]`, `θ² = -h₀ - h₁θ`, over the jet ring `T = J5 (ZMod 343)`
of `Cen14`. The principal units are `z⁴⁸` (`Const14` with `Q = 48`). The parameters are rational,
so the parameter polynomials of the blocks are evaluated in `T` (from power tables, `evalP`) and
embedded.

Besides the checks of `Cen14.checkEnt`, a quadratic point needs the **rationality test**: at a
point with `λ₁ = Ψ₁/D³ = r ∈ ℚ` one has `‖r‖ ≤ 7`, and for the digit `ρ` of `7r` the value of
`7Ψ₁ - ρD³` is `O(σ⁹)`; so the remainder of `7R̂ - ρD̂³` against `Ĝ` has to vanish modulo `343`.
`checkQ` checks the weights of both divisions (`7R̂` and `D̂³` against `Ĝ`) and, for every second
digit vector, that either the `Ψ₂`-remainder is nonzero modulo `343` or, for every `ρ ∈ 𝔽₇`, the
`(7R - ρD³)`-remainder is (`killQ`). The census is Galois-invariant: it covers both roots of `h`.

This file only computes; the semantic side is in later files. `#eval` at the end prints timings.
-/

namespace NahmDR.Cen14Q

open NahmDR.Jet14 NahmDR.Jet14.J5 NahmDR.Mod14 NahmDR.Img14 NahmDR.Cen14

/-- The census ring at a quadratic centre. -/
abbrev QT (n t : T) : Type := QuadraticAlgebra T n t

/-- A census entry at a quadratic centre: matrix residues, shift residues, `h = x² + h₁x + h₀`. -/
structure EntQ where
  a : ℕ
  b : ℕ
  d : ℕ
  B : ℕ
  C : ℕ
  h0 : ℕ
  h1 : ℕ
deriving DecidableEq, Repr

/-- The rational part of an entry (the centre field of `Ent` is unused here). -/
def ratE (E : EntQ) : Ent := ⟨E.a, E.b, E.d, E.B, E.C, 0⟩

/-- `θ² = n + tθ` with `n = -h₀`, `t = -h₁`. -/
def nE (E : EntQ) : T := const (-(E.h0 : B3))
def tE (E : EntQ) : T := const (-(E.h1 : B3))

abbrev QE (E : EntQ) : Type := QT (nE E) (tE E)

/-! ## Arithmetic in `T[θ]` -/

section Ring

variable {n t : T}

/-- The norm form `N(x + yθ) = x² + txy - ny²`. -/
def qnorm (z : QT n t) : T := z.re * z.re + t * z.re * z.im - n * z.im * z.im

/-- The inverse of a unit, `z̄ / N(z)` with `z̄ = (x + ty) - yθ`. -/
def qinv (z : QT n t) : QT n t :=
  ⟨(z.re + t * z.im) * jinv (qnorm z), -(z.im * jinv (qnorm z))⟩

/-- `z⁴⁸` by squaring. -/
def p48 (z : QT n t) : QT n t :=
  let z3 := z * z * z
  let z6 := z3 * z3
  let z12 := z6 * z6
  let z24 := z12 * z12
  z24 * z24

end Ring

/-! ## Parameter polynomials from power tables -/

/-- `xᵉ` for `e < 13`. -/
def ptab (x : T) : List T := (List.range 13).map fun e => x ^ e

/-- Table lookup, with the power itself as a fallback. -/
def pw (L : List T) (x : T) (e : ℕ) : T := if e < 13 then L.getD e 0 else x ^ e

/-- A scalar multiple of a jet. -/
def smulJ (b : B3) (x : T) : T :=
  ⟨b * x.c, b * x.l0, b * x.l1, b * x.l2, b * x.l3, b * x.l4, b * x.q00, b * x.q01, b * x.q02,
    b * x.q03, b * x.q04, b * x.q11, b * x.q12, b * x.q13, b * x.q14, b * x.q22, b * x.q23,
    b * x.q24, b * x.q33, b * x.q34, b * x.q44⟩

/-- A monomial at jets, the variables `30, …, 34` from the tables `tb`. -/
def evalMonP (tb : List (List T)) (v : ℕ → T) : ℕ → Mon → T
  | _, [] => 1
  | i, e :: es => if e = 0 then evalMonP tb v (i + 1) es else
      (if 30 ≤ i ∧ i < 35 then pw (tb.getD (i - 30) []) (v i) e else v i ^ e) *
        evalMonP tb v (i + 1) es

/-- A polynomial at jets (the same value as `Cen14.evalR`). -/
def evalP (tb : List (List T)) (v : ℕ → T) : QPoly → T
  | [] => 0
  | (m, c) :: p => smulJ (qmod 3 c) (evalMonP tb v 0 m) + evalP tb v p

/-- The power tables of the five parameters. -/
def tabsE (E : Ent) : List (List T) :=
  [ptab (pa E), ptab (pb E), ptab (pd E), ptab (pB E), ptab (pC E)]

/-! ## Centre, constants, curve, blocks (level 1) -/

section Census

variable (E : EntQ)

/-- The embedding `T → T[θ]`. -/
def cq (x : T) : QE E := ⟨x, 0⟩

/-- The base point `θ`. -/
def thE : QE E := ⟨0, 1⟩

def X0Q : QE E := thE E - cq E (pa (ratE E))
def Y0Q : QE E := cq E (pb (ratE E) * pb (ratE E)) * qinv (thE E) - cq E (pd (ratE E))
def x0Q : QE E := X0Q E * qinv (1 + X0Q E)
def y0Q : QE E := Y0Q E * qinv (1 + Y0Q E)

def ξxQ : QE E := p48 (x0Q E) - 1
def ξyQ : QE E := p48 (y0Q E) - 1
def ξ1xQ : QE E := p48 (1 - x0Q E) - 1
def ξ1yQ : QE E := p48 (1 - y0Q E) - 1

/-- `(48b)⁻¹` and `48⁻¹`. -/
def Qbi48 : T := jinv (const 48 * pb (ratE E))
def inv48 : T := const (48 : B3)⁻¹

def c1xQ : T := -(pa (ratE E) * Qbi48 E)
def c11xQ : T := Qbi48 E
def c2xQ : T := (pb (ratE E) * pb (ratE E) - pa (ratE E) * pd (ratE E)) * Qbi48 E
def c21xQ : T := pd (ratE E) * Qbi48 E

/-- `C₁ ≡ (1 + c₁ₓξₓ)(1 - ξᵧ/48)(1 + c₁₁ₓξ₁ₓ)` (`Const14.πk_prod3`, `Q = 48`). -/
def C1Q : QE E := (1 + cq E (c1xQ E) * ξxQ E) *
  ((1 + cq E (-inv48) * ξyQ E) * (1 + cq E (c11xQ E) * ξ1xQ E))
def C2Q : QE E := (1 + cq E (c2xQ E) * ξxQ E) *
  ((1 + cq E (-inv48) * ξ1yQ E) * (1 + cq E (c21xQ E) * ξ1xQ E))

def κQ : QE E := -X0Q E

/-- `(1 + κs)^e` to six coefficients, `e` rational. -/
def bsQ (e : T) (κ' : QE E) : List (QE E) := lBs 6 (fun k => cq E (chooseR invT e k)) κ'

def XsQ : List (QE E) := lfrac 6 (lxs 6 (x0Q E)) (qinv (1 - x0Q E))
def YsQ : List (QE E) :=
  lfrac 6 (lys 6 (y0Q E) (C1Q E) (bsQ E (e1 (ratE E)) (κQ E)) (bsQ E (e2 (ratE E)) 1))
    (qinv (1 - y0Q E * C1Q E))
def GsQ : List (QE E) :=
  lGc 6 (Y0Q E) (C1Q E) (C2Q E) (bsQ E (e1 (ratE E)) (κQ E)) (bsQ E (e2 (ratE E)) 1)
    (bsQ E (e3 (ratE E)) (κQ E)) (bsQ E (e4 (ratE E)) 1)

/-- `X^i Y^j` along the curve, `i, j ≤ 4`, the powers computed once. -/
def mkTabQ (Xs Ys : List (QE E)) : List (List (List (QE E))) :=
  let xp := (List.range 5).map fun i => lpow 6 Xs i
  let yp := (List.range 5).map fun j => lpow 6 Ys j
  (List.range 5).map fun i => (List.range 5).map fun j => lmul 6 (xp.getD i []) (yp.getD j [])

/-- A block `Σ P_{ij}(a, b, d, B, C) X^i Y^j` along the curve, the scalars from `ev`. -/
def blockQ (pc : List (List QPoly)) (ev : QPoly → T) (tab : List (List (List (QE E)))) :
    List (QE E) :=
  (List.range 5).foldl (fun acc i => (List.range 5).foldl (fun acc j =>
    ladd 6 acc (lscale 6 (cq E (ev ((pc.getD i []).getD j []))) ((tab.getD i []).getD j []))) acc)
    (lC 6 0)

def DQ (Xs Ys : List (QE E)) : List (QE E) :=
  lsub 6 (lmul 6 (ladd 6 (lC 6 (cq E (pa (ratE E)))) Xs) (ladd 6 (lC 6 (cq E (pd (ratE E)))) Ys))
    (lC 6 (cq E (pb (ratE E) * pb (ratE E))))

end Census

/-! ## Level 2 (generic) -/

section Gen

variable {R : Type} [CommRing R]

/-- The first `n` coefficients of `L`, as a list of length `9`. -/
def tr9g (n : ℕ) (L : List R) : List R := (List.range 9).map fun i => if i < n then lget L i else 0

/-- `c R² + D R A + D² J`. -/
def FLg (c : R) (Rh Dh Ah Jh : List R) : List R :=
  ladd 9 (ladd 9 (lscale 9 c (lmul 9 Rh Rh)) (lmul 9 (lmul 9 Dh Rh) Ah)) (lmul 9 (lmul 9 Dh Dh) Jh)

/-- One Weierstrass round (as `Cen14.wround`). -/
def wroundg (Ui glow : List R) (st : List R × List R × List R) : List R × List R × List R :=
  let H := st.1
  let q := lmul 9 ((List.range 9).map fun i => lget H (i + 3)) Ui
  (lsub 9 (lC 9 0) (lmul 9 q glow), ladd 9 st.2.1 q,
    ladd 9 st.2.2 ((List.range 9).map fun i => if i < 3 then lget H i else 0))

/-- `(Q, c)` with `F = Q G + c + E` (`u3i` the inverse of `G₃`). -/
def wdivg (u3i : R) (F G : List R) : List R × List R :=
  let U := (List.range 9).map fun i => if i < 3 then lget G (i + 3) else 0
  let glow := (List.range 9).map fun i => if i < 3 then lget G i else 0
  let Ui := linv 9 U u3i
  let st := wroundg Ui glow (wroundg Ui glow (wroundg Ui glow (F, lC 9 0, lC 9 0)))
  (st.2.1, st.2.2)

def ELg (F Q G c : List R) : List R := lsub 9 (lsub 9 F (lmul 9 Q G)) c

end Gen

/-! ## The checks -/

section Checks

variable (E : EntQ)

/-- `7ᵏ` divides both coordinates at every second digit vector. -/
def jdvQ (k : ℕ) (z : QE E) : Bool := jdv k z.re && jdv k z.im

/-- A unit at every second digit vector (the norm form is a unit). -/
def unitQ (z : QE E) : Bool := unit7 (qnorm z)

/-- `z · z⁻¹ = 1`. -/
def invOKQ (z : QE E) : Bool := z * qinv z == 1

/-- The norm form `x² - h₁xy + h₀y²` has no nontrivial zero modulo `7` (`h` is irreducible). -/
def nfOK : Bool := (List.range 7).all fun x => (List.range 7).all fun y =>
  (x == 0 && y == 0) ||
    ((x : ZMod 7) * x - (E.h1 : ZMod 7) * x * y + (E.h0 : ZMod 7) * y * y != 0)

/-- The two coordinates at a digit vector. -/
def evq (u0 u1 u2 u3 u4 : B3) (z : QE E) : B3 × B3 := (evF u0 u1 u2 u3 u4 z.re, evF u0 u1 u2 u3 u4 z.im)

/-- Nonzero. -/
def nz2 (p : B3 × B3) : Bool := p.1 != 0 || p.2 != 0

/-- For every `ρ`, some coordinate of the remainder of `7R - ρD³` is nonzero. -/
def trdead (r0 r1 r2 d0 d1 d2 : B3 × B3) : Bool :=
  (List.range 7).all fun ρ =>
    nz2 (r0.1 - (ρ : B3) * d0.1, r0.2 - (ρ : B3) * d0.2) ||
      nz2 (r1.1 - (ρ : B3) * d1.1, r1.2 - (ρ : B3) * d1.2) ||
        nz2 (r2.1 - (ρ : B3) * d2.1, r2.2 - (ρ : B3) * d2.2)

/-- **The verdict.** At every second digit vector, the `Ψ₂`-remainder `c` is nonzero, or for every
`ρ` the remainder `r - ρd` of `7R - ρD³` is. The `Ψ₂`-remainder does not depend on the last two
digits (`indep34`). -/
def killQ (c0 c1 c2 r0 r1 r2 d0 d1 d2 : QE E) : Bool :=
  indep34 c0.re && indep34 c0.im && indep34 c1.re && indep34 c1.im && indep34 c2.re &&
    indep34 c2.im &&
    (List.range 7).all fun u0 => (List.range 7).all fun u1 => (List.range 7).all fun u2 =>
      (nz2 (evq E (u0 : B3) (u1 : B3) (u2 : B3) 0 0 c0) ||
        nz2 (evq E (u0 : B3) (u1 : B3) (u2 : B3) 0 0 c1) ||
          nz2 (evq E (u0 : B3) (u1 : B3) (u2 : B3) 0 0 c2)) ||
      (List.range 7).all fun u3 => (List.range 7).all fun u4 =>
        trdead (evq E u0 u1 u2 u3 u4 r0) (evq E u0 u1 u2 u3 u4 r1) (evq E u0 u1 u2 u3 u4 r2)
          (evq E u0 u1 u2 u3 u4 d0) (evq E u0 u1 u2 u3 u4 d1) (evq E u0 u1 u2 u3 u4 d2)

/-- `E_n` has the weight `7^{min(3, ⌊(11 - n)/3⌋)}`, `n < 9`. -/
def wtOK (L : List (QE E)) : Bool := (List.range 9).all fun n => jdvQ E (min 3 ((11 - n) / 3)) (lget L n)

/-- **All the checks for one entry.** -/
def checkQ : Bool :=
  let E' := ratE E
  let ev := evalP (tabsE E') (parV E')
  let Xs := XsQ E
  let Ys := YsQ E
  let G := GsQ E
  let tab := mkTabQ E Xs Ys
  let R := blockQ E R1p ev tab
  let A := blockQ E AGp ev tab
  let J := blockQ E J2p ev tab
  let D := DQ E Xs Ys
  let R9 := tr9g 6 R
  let D9 := tr9g 5 D
  let A9 := tr9g 4 A
  let J9 := tr9g 5 J
  let G9 := tr9g 6 G
  let g3i := qinv (lget G9 3)
  let F := FLg (cq E (const (qmod 3 (36 / 5)))) R9 D9 A9 J9
  let qc := wdivg g3i F G9
  let E9 := ELg F qc.1 G9 qc.2
  let FR := lscale 9 (cq E (const 7)) R9
  let FD := lmul 9 (lmul 9 D9 D9) D9
  let qr := wdivg g3i FR G9
  let qd := wdivg g3i FD G9
  let ER := ELg FR qr.1 G9 qr.2
  let ED := ELg FD qd.1 G9 qd.2
  -- the centre, units and inverses
  nfOK E && ((48 : B3) * (48 : B3)⁻¹ == 1) &&
  ((List.range 5).all fun j => ((j + 1 : ℕ) : T) * invT (j + 1) == 1) &&
  invOKQ E (thE E) && invOKQ E (1 + X0Q E) && invOKQ E (1 + Y0Q E) &&
  invOK (const 48 * pb E') && invOK (pb E') &&
  invOKQ E (1 - x0Q E) && invOKQ E (1 - y0Q E * C1Q E) && invOKQ E (lget G9 3) &&
  -- principal units
  jdvQ E 1 (ξxQ E) && jdvQ E 1 (ξyQ E) && jdvQ E 1 (ξ1xQ E) && jdvQ E 1 (ξ1yQ E) &&
  -- the blocks and G
  jdvQ E 1 (lget R 0) && jdvQ E 1 (lget R 1) && jdvQ E 1 (lget R 2) &&
  jdvQ E 1 (lget D 0) && jdvQ E 1 (lget D 1) && unitQ E (lget D 2) &&
  jdvQ E 1 (lget A 0) && jdvQ E 1 (lget J 0) && jdvQ E 1 (lget J 1) &&
  jdvQ E 1 (lget G 0) && jdvQ E 1 (lget G 1) && jdvQ E 1 (lget G 2) && unitQ E (lget G 3) &&
  -- the division of `Ψ₂`
  wtOK E E9 &&
  jdvQ E 1 (lget qc.1 0) && jdvQ E 1 (lget qc.1 1) && jdvQ E 1 (lget qc.1 2) &&
  jdvQ E 2 (lget qc.2 0) && jdvQ E 2 (lget qc.2 1) && jdvQ E 2 (lget qc.2 2) &&
  ((List.range 6).all fun n => lget qc.2 (n + 3) == 0) &&
  -- the divisions of `7R` and `D³`
  wtOK E ER && wtOK E ED &&
  jdvQ E 1 (lget qr.1 0) && jdvQ E 1 (lget qr.1 1) && jdvQ E 1 (lget qr.1 2) &&
  jdvQ E 1 (lget qd.1 0) && jdvQ E 1 (lget qd.1 1) && jdvQ E 1 (lget qd.1 2) &&
  jdvQ E 2 (lget qr.2 0) && jdvQ E 2 (lget qr.2 1) && jdvQ E 2 (lget qr.2 2) &&
  jdvQ E 2 (lget qd.2 0) && jdvQ E 2 (lget qd.2 1) && jdvQ E 2 (lget qd.2 2) &&
  ((List.range 6).all fun n => lget qr.2 (n + 3) == 0) &&
  ((List.range 6).all fun n => lget qd.2 (n + 3) == 0) &&
  -- the verdict
  killQ E (lget qc.2 0) (lget qc.2 1) (lget qc.2 2) (lget qr.2 0) (lget qr.2 1) (lget qr.2 2)
    (lget qd.2 0) (lget qd.2 1) (lget qd.2 2)

end Checks

/-- The 234 quadratic entries: for each of the 30 quadratic E-dead centres (regular matrix
residues), every shift residue. -/
def qEnts : List EntQ :=
  [⟨0, 3, 3, 1, 0, 2, 2⟩,
    ⟨0, 3, 3, 1, 6, 2, 2⟩,
    ⟨0, 3, 3, 2, 1, 2, 2⟩,
    ⟨0, 3, 3, 2, 2, 2, 2⟩,
    ⟨0, 3, 3, 5, 3, 2, 2⟩,
    ⟨0, 3, 3, 5, 5, 2, 2⟩,
    ⟨0, 5, 2, 3, 0, 5, 5⟩,
    ⟨0, 5, 2, 3, 2, 5, 5⟩,
    ⟨0, 5, 2, 4, 0, 5, 5⟩,
    ⟨0, 5, 2, 4, 4, 5, 5⟩,
    ⟨0, 5, 2, 5, 2, 5, 5⟩,
    ⟨0, 5, 2, 5, 4, 5, 5⟩,
    ⟨0, 6, 3, 0, 2, 5, 4⟩,
    ⟨0, 6, 3, 0, 6, 5, 4⟩,
    ⟨0, 6, 3, 1, 6, 5, 4⟩,
    ⟨0, 6, 3, 2, 0, 5, 4⟩,
    ⟨0, 6, 3, 2, 1, 5, 4⟩,
    ⟨0, 6, 3, 3, 3, 5, 4⟩,
    ⟨0, 6, 3, 3, 5, 5, 4⟩,
    ⟨0, 6, 3, 4, 2, 5, 4⟩,
    ⟨0, 6, 3, 4, 4, 5, 4⟩,
    ⟨0, 6, 3, 5, 4, 5, 4⟩,
    ⟨0, 6, 3, 5, 5, 5, 4⟩,
    ⟨0, 6, 3, 6, 1, 5, 4⟩,
    ⟨0, 6, 4, 0, 1, 6, 3⟩,
    ⟨0, 6, 4, 0, 5, 6, 3⟩,
    ⟨0, 6, 4, 1, 2, 6, 3⟩,
    ⟨0, 6, 4, 2, 1, 6, 3⟩,
    ⟨0, 6, 4, 2, 2, 6, 3⟩,
    ⟨0, 6, 4, 3, 0, 6, 3⟩,
    ⟨0, 6, 4, 3, 5, 6, 3⟩,
    ⟨0, 6, 4, 4, 0, 6, 3⟩,
    ⟨0, 6, 4, 4, 2, 6, 3⟩,
    ⟨0, 6, 4, 5, 0, 6, 3⟩,
    ⟨0, 6, 4, 5, 1, 6, 3⟩,
    ⟨0, 6, 4, 6, 5, 6, 3⟩,
    ⟨2, 2, 2, 1, 4, 4, 6⟩,
    ⟨2, 2, 2, 1, 5, 4, 6⟩,
    ⟨2, 2, 2, 1, 6, 4, 6⟩,
    ⟨2, 2, 2, 4, 1, 4, 6⟩,
    ⟨2, 2, 2, 4, 5, 4, 6⟩,
    ⟨2, 2, 2, 4, 6, 4, 6⟩,
    ⟨2, 2, 2, 5, 1, 4, 6⟩,
    ⟨2, 2, 2, 5, 4, 4, 6⟩,
    ⟨2, 2, 2, 5, 5, 4, 6⟩,
    ⟨2, 2, 2, 6, 1, 4, 6⟩,
    ⟨2, 2, 2, 6, 4, 4, 6⟩,
    ⟨2, 2, 2, 6, 6, 4, 6⟩,
    ⟨2, 3, 5, 0, 2, 3, 6⟩,
    ⟨2, 3, 5, 0, 4, 3, 6⟩,
    ⟨2, 3, 5, 4, 3, 3, 6⟩,
    ⟨2, 3, 5, 5, 2, 3, 6⟩,
    ⟨2, 3, 5, 5, 5, 3, 6⟩,
    ⟨2, 3, 5, 6, 0, 3, 6⟩,
    ⟨2, 3, 5, 6, 3, 3, 6⟩,
    ⟨2, 4, 5, 1, 2, 1, 3⟩,
    ⟨2, 4, 5, 1, 4, 1, 3⟩,
    ⟨2, 4, 5, 2, 0, 1, 3⟩,
    ⟨2, 4, 5, 2, 3, 1, 3⟩,
    ⟨2, 4, 5, 3, 2, 1, 3⟩,
    ⟨2, 4, 5, 3, 5, 1, 3⟩,
    ⟨2, 4, 5, 4, 1, 1, 3⟩,
    ⟨2, 5, 0, 0, 3, 6, 4⟩,
    ⟨2, 5, 0, 0, 4, 6, 4⟩,
    ⟨2, 5, 0, 2, 3, 6, 4⟩,
    ⟨2, 5, 0, 2, 5, 6, 4⟩,
    ⟨2, 5, 0, 4, 4, 6, 4⟩,
    ⟨2, 5, 0, 4, 5, 6, 4⟩,
    ⟨3, 1, 3, 1, 1, 1, 0⟩,
    ⟨3, 1, 3, 1, 6, 1, 0⟩,
    ⟨3, 1, 3, 2, 5, 1, 0⟩,
    ⟨3, 1, 3, 4, 4, 1, 0⟩,
    ⟨3, 1, 3, 5, 2, 1, 0⟩,
    ⟨3, 1, 3, 6, 1, 1, 0⟩,
    ⟨3, 1, 3, 6, 6, 1, 0⟩,
    ⟨3, 2, 5, 0, 5, 6, 1⟩,
    ⟨3, 2, 5, 1, 2, 6, 1⟩,
    ⟨3, 2, 5, 2, 4, 6, 1⟩,
    ⟨3, 2, 5, 2, 6, 6, 1⟩,
    ⟨3, 2, 5, 5, 5, 6, 1⟩,
    ⟨3, 2, 5, 6, 1, 6, 1⟩,
    ⟨3, 2, 5, 6, 3, 6, 1⟩,
    ⟨3, 3, 0, 0, 1, 2, 2⟩,
    ⟨3, 3, 0, 1, 2, 2, 2⟩,
    ⟨3, 3, 0, 2, 2, 2, 2⟩,
    ⟨3, 3, 0, 3, 5, 2, 2⟩,
    ⟨3, 3, 0, 5, 5, 2, 2⟩,
    ⟨3, 3, 0, 6, 1, 2, 2⟩,
    ⟨3, 3, 3, 0, 4, 2, 5⟩,
    ⟨3, 3, 3, 0, 5, 2, 5⟩,
    ⟨3, 3, 3, 1, 1, 2, 5⟩,
    ⟨3, 3, 3, 1, 2, 2, 5⟩,
    ⟨3, 3, 3, 2, 1, 2, 5⟩,
    ⟨3, 3, 3, 2, 4, 2, 5⟩,
    ⟨3, 3, 3, 3, 6, 2, 5⟩,
    ⟨3, 3, 3, 4, 0, 2, 5⟩,
    ⟨3, 3, 3, 4, 2, 2, 5⟩,
    ⟨3, 3, 3, 5, 0, 2, 5⟩,
    ⟨3, 3, 3, 6, 3, 2, 5⟩,
    ⟨3, 3, 3, 6, 6, 2, 5⟩,
    ⟨3, 3, 6, 0, 3, 4, 1⟩,
    ⟨3, 3, 6, 1, 2, 4, 1⟩,
    ⟨3, 3, 6, 2, 1, 4, 1⟩,
    ⟨3, 3, 6, 2, 3, 4, 1⟩,
    ⟨3, 3, 6, 3, 0, 4, 1⟩,
    ⟨3, 3, 6, 4, 2, 4, 1⟩,
    ⟨3, 3, 6, 6, 1, 4, 1⟩,
    ⟨3, 4, 6, 0, 4, 6, 3⟩,
    ⟨3, 4, 6, 1, 0, 6, 3⟩,
    ⟨3, 4, 6, 1, 5, 6, 3⟩,
    ⟨3, 4, 6, 2, 4, 6, 3⟩,
    ⟨3, 4, 6, 2, 6, 6, 3⟩,
    ⟨3, 4, 6, 4, 5, 6, 3⟩,
    ⟨3, 4, 6, 6, 6, 6, 3⟩,
    ⟨3, 5, 5, 0, 2, 5, 4⟩,
    ⟨3, 5, 5, 1, 5, 5, 4⟩,
    ⟨3, 5, 5, 2, 3, 5, 4⟩,
    ⟨3, 5, 5, 3, 5, 5, 4⟩,
    ⟨3, 5, 5, 5, 2, 5, 4⟩,
    ⟨3, 5, 5, 6, 4, 5, 4⟩,
    ⟨3, 5, 5, 6, 6, 5, 4⟩,
    ⟨3, 5, 6, 1, 5, 6, 6⟩,
    ⟨3, 5, 6, 2, 3, 6, 6⟩,
    ⟨3, 5, 6, 3, 3, 6, 6⟩,
    ⟨3, 5, 6, 4, 0, 6, 6⟩,
    ⟨3, 5, 6, 5, 0, 6, 6⟩,
    ⟨3, 5, 6, 6, 5, 6, 6⟩,
    ⟨3, 6, 0, 0, 2, 3, 5⟩,
    ⟨3, 6, 0, 1, 2, 3, 5⟩,
    ⟨3, 6, 0, 1, 6, 3, 5⟩,
    ⟨3, 6, 0, 2, 0, 3, 5⟩,
    ⟨3, 6, 0, 2, 4, 3, 5⟩,
    ⟨3, 6, 0, 3, 3, 3, 5⟩,
    ⟨3, 6, 0, 4, 4, 3, 5⟩,
    ⟨3, 6, 0, 4, 5, 3, 5⟩,
    ⟨3, 6, 0, 5, 3, 3, 5⟩,
    ⟨3, 6, 0, 5, 5, 3, 5⟩,
    ⟨3, 6, 0, 6, 0, 3, 5⟩,
    ⟨3, 6, 0, 6, 1, 3, 5⟩,
    ⟨3, 6, 3, 1, 1, 1, 3⟩,
    ⟨3, 6, 3, 1, 6, 1, 3⟩,
    ⟨3, 6, 3, 2, 2, 1, 3⟩,
    ⟨3, 6, 3, 3, 4, 1, 3⟩,
    ⟨3, 6, 3, 4, 3, 1, 3⟩,
    ⟨3, 6, 3, 5, 5, 1, 3⟩,
    ⟨3, 6, 3, 6, 1, 1, 3⟩,
    ⟨4, 2, 4, 1, 1, 4, 6⟩,
    ⟨4, 2, 4, 1, 5, 4, 6⟩,
    ⟨4, 2, 4, 2, 4, 4, 6⟩,
    ⟨4, 2, 4, 4, 2, 4, 6⟩,
    ⟨4, 2, 4, 4, 4, 4, 6⟩,
    ⟨4, 2, 4, 5, 1, 4, 6⟩,
    ⟨4, 2, 4, 5, 5, 4, 6⟩,
    ⟨4, 5, 4, 0, 0, 4, 1⟩,
    ⟨4, 5, 4, 0, 2, 4, 1⟩,
    ⟨4, 5, 4, 2, 0, 4, 1⟩,
    ⟨4, 5, 4, 3, 3, 4, 1⟩,
    ⟨4, 5, 4, 3, 6, 4, 1⟩,
    ⟨4, 5, 4, 6, 3, 4, 1⟩,
    ⟨4, 5, 4, 6, 6, 4, 1⟩,
    ⟨4, 6, 0, 0, 3, 6, 4⟩,
    ⟨4, 6, 0, 0, 4, 6, 4⟩,
    ⟨4, 6, 0, 0, 5, 6, 4⟩,
    ⟨4, 6, 0, 1, 0, 6, 4⟩,
    ⟨4, 6, 0, 1, 2, 6, 4⟩,
    ⟨4, 6, 0, 1, 5, 6, 4⟩,
    ⟨4, 6, 0, 2, 1, 6, 4⟩,
    ⟨4, 6, 0, 2, 2, 6, 4⟩,
    ⟨4, 6, 0, 2, 4, 6, 4⟩,
    ⟨4, 6, 0, 5, 0, 6, 4⟩,
    ⟨4, 6, 0, 5, 3, 6, 4⟩,
    ⟨4, 6, 0, 5, 6, 6, 4⟩,
    ⟨5, 1, 5, 0, 1, 1, 4⟩,
    ⟨5, 1, 5, 1, 0, 1, 4⟩,
    ⟨5, 1, 5, 2, 2, 1, 4⟩,
    ⟨5, 1, 5, 3, 3, 1, 4⟩,
    ⟨5, 1, 5, 3, 5, 1, 4⟩,
    ⟨5, 1, 5, 5, 3, 1, 4⟩,
    ⟨5, 1, 5, 6, 6, 1, 4⟩,
    ⟨5, 2, 3, 1, 6, 5, 3⟩,
    ⟨5, 2, 3, 2, 1, 5, 3⟩,
    ⟨5, 2, 3, 3, 6, 5, 3⟩,
    ⟨5, 2, 3, 4, 2, 5, 3⟩,
    ⟨5, 2, 3, 5, 0, 5, 3⟩,
    ⟨5, 2, 3, 5, 5, 5, 3⟩,
    ⟨5, 2, 3, 6, 2, 5, 3⟩,
    ⟨5, 3, 2, 0, 6, 6, 4⟩,
    ⟨5, 3, 2, 2, 0, 6, 4⟩,
    ⟨5, 3, 2, 2, 5, 6, 4⟩,
    ⟨5, 3, 2, 3, 4, 6, 4⟩,
    ⟨5, 3, 2, 3, 6, 6, 4⟩,
    ⟨5, 3, 2, 4, 0, 6, 4⟩,
    ⟨5, 3, 2, 5, 5, 6, 4⟩,
    ⟨5, 4, 2, 0, 2, 4, 6⟩,
    ⟨5, 4, 2, 1, 4, 4, 6⟩,
    ⟨5, 4, 2, 2, 1, 4, 6⟩,
    ⟨5, 4, 2, 2, 3, 4, 6⟩,
    ⟨5, 4, 2, 3, 2, 4, 6⟩,
    ⟨5, 4, 2, 4, 1, 4, 6⟩,
    ⟨5, 4, 2, 5, 3, 4, 6⟩,
    ⟨5, 5, 3, 2, 0, 6, 6⟩,
    ⟨5, 5, 3, 2, 5, 6, 6⟩,
    ⟨5, 5, 3, 3, 2, 6, 6⟩,
    ⟨5, 5, 3, 4, 6, 6, 6⟩,
    ⟨5, 5, 3, 5, 1, 6, 6⟩,
    ⟨5, 5, 3, 5, 3, 6, 6⟩,
    ⟨5, 5, 3, 6, 6, 6, 6⟩,
    ⟨5, 6, 5, 0, 0, 1, 0⟩,
    ⟨5, 6, 5, 2, 6, 1, 0⟩,
    ⟨5, 6, 5, 3, 3, 1, 0⟩,
    ⟨5, 6, 5, 3, 5, 1, 0⟩,
    ⟨5, 6, 5, 5, 3, 1, 0⟩,
    ⟨5, 6, 5, 5, 5, 1, 0⟩,
    ⟨5, 6, 5, 6, 2, 1, 0⟩,
    ⟨6, 3, 3, 0, 3, 1, 4⟩,
    ⟨6, 3, 3, 1, 2, 1, 4⟩,
    ⟨6, 3, 3, 1, 6, 1, 4⟩,
    ⟨6, 3, 3, 2, 1, 1, 4⟩,
    ⟨6, 3, 3, 2, 4, 1, 4⟩,
    ⟨6, 3, 3, 3, 0, 1, 4⟩,
    ⟨6, 3, 3, 3, 2, 1, 4⟩,
    ⟨6, 4, 3, 0, 1, 3, 1⟩,
    ⟨6, 4, 3, 4, 0, 3, 1⟩,
    ⟨6, 4, 3, 4, 2, 3, 1⟩,
    ⟨6, 4, 3, 5, 1, 3, 1⟩,
    ⟨6, 4, 3, 5, 4, 3, 1⟩,
    ⟨6, 4, 3, 6, 2, 3, 1⟩,
    ⟨6, 4, 3, 6, 6, 3, 1⟩,
    ⟨6, 5, 3, 0, 4, 5, 4⟩,
    ⟨6, 5, 3, 0, 5, 5, 4⟩,
    ⟨6, 5, 3, 3, 2, 5, 4⟩,
    ⟨6, 5, 3, 3, 3, 5, 4⟩,
    ⟨6, 5, 3, 5, 1, 5, 4⟩,
    ⟨6, 5, 3, 5, 6, 5, 4⟩]

/-! ## Diagnostics and timing (printed in the build log) -/

/-- The checks of `checkQ`, by group (diagnostics only). -/
def diagQ (E : EntQ) : List (String × Bool) :=
  let E' := ratE E
  let ev := evalP (tabsE E') (parV E')
  let Xs := XsQ E
  let Ys := YsQ E
  let G := GsQ E
  let tab := mkTabQ E Xs Ys
  let R := blockQ E R1p ev tab
  let A := blockQ E AGp ev tab
  let J := blockQ E J2p ev tab
  let D := DQ E Xs Ys
  let R9 := tr9g 6 R
  let D9 := tr9g 5 D
  let G9 := tr9g 6 G
  let g3i := qinv (lget G9 3)
  let F := FLg (cq E (const (qmod 3 (36 / 5)))) R9 D9 (tr9g 4 A) (tr9g 5 J)
  let qc := wdivg g3i F G9
  let E9 := ELg F qc.1 G9 qc.2
  let FR := lscale 9 (cq E (const 7)) R9
  let FD := lmul 9 (lmul 9 D9 D9) D9
  let qr := wdivg g3i FR G9
  let qd := wdivg g3i FD G9
  [("nfOK", nfOK E),
   ("inv", invOKQ E (thE E) && invOKQ E (1 + X0Q E) && invOKQ E (1 + Y0Q E) &&
      invOKQ E (1 - x0Q E) && invOKQ E (1 - y0Q E * C1Q E) && invOKQ E (lget G9 3)),
   ("xi", jdvQ E 1 (ξxQ E) && jdvQ E 1 (ξyQ E) && jdvQ E 1 (ξ1xQ E) && jdvQ E 1 (ξ1yQ E)),
   ("R", jdvQ E 1 (lget R 0) && jdvQ E 1 (lget R 1) && jdvQ E 1 (lget R 2)),
   ("D", jdvQ E 1 (lget D 0) && jdvQ E 1 (lget D 1) && unitQ E (lget D 2)),
   ("A J", jdvQ E 1 (lget A 0) && jdvQ E 1 (lget J 0) && jdvQ E 1 (lget J 1)),
   ("G", jdvQ E 1 (lget G 0) && jdvQ E 1 (lget G 1) && jdvQ E 1 (lget G 2) && unitQ E (lget G 3)),
   ("E", wtOK E E9),
   ("Q c", jdvQ E 1 (lget qc.1 0) && jdvQ E 1 (lget qc.1 1) && jdvQ E 1 (lget qc.1 2) &&
      jdvQ E 2 (lget qc.2 0) && jdvQ E 2 (lget qc.2 1) && jdvQ E 2 (lget qc.2 2)),
   ("ER ED", wtOK E (ELg FR qr.1 G9 qr.2) && wtOK E (ELg FD qd.1 G9 qd.2)),
   ("cR cD", jdvQ E 2 (lget qr.2 0) && jdvQ E 2 (lget qr.2 1) && jdvQ E 2 (lget qr.2 2) &&
      jdvQ E 2 (lget qd.2 0) && jdvQ E 2 (lget qd.2 1) && jdvQ E 2 (lget qd.2 2)),
   ("kill", killQ E (lget qc.2 0) (lget qc.2 1) (lget qc.2 2) (lget qr.2 0) (lget qr.2 1)
      (lget qr.2 2) (lget qd.2 0) (lget qd.2 1) (lget qd.2 2))]

#eval show IO Unit from do
  let t0 ← IO.monoMsNow
  match qEnts.head? with
  | none => IO.println "no entries"
  | some E =>
    let E' := ratE E
    let ev := evalP (tabsE E') (parV E')
    let s := (J2p.map fun row => (row.map fun P => (ev P).c.val).foldl (· + ·) 0).foldl (· + ·) 0
    IO.println s!"J2 pieces (power tables) checksum: {s}"
    let t1 ← IO.monoMsNow
    IO.println s!"J2 pieces ms: {t1 - t0}"
    let s' := (J2p.map fun row => (row.map fun P => (evalR (parV E') P).c.val).foldl (· + ·) 0).foldl
      (· + ·) 0
    IO.println s!"J2 pieces (Cen14.evalR) checksum: {s'}"
    let t2 ← IO.monoMsNow
    IO.println s!"J2 pieces evalR ms: {t2 - t1}"
    let tab := mkTabQ E (XsQ E) (YsQ E)
    let s2 := ((tab.getD 4 []).getD 4 []).foldl (fun acc z => acc + z.re.c.val + z.im.c.val) 0
    IO.println s!"curve + table checksum: {s2}"
    let t3 ← IO.monoMsNow
    IO.println s!"curve + table ms: {t3 - t2}"
    let r := checkQ E
    IO.println s!"checkQ entry 0: {r}"
    let t4 ← IO.monoMsNow
    IO.println s!"checkQ entry 0 ms: {t4 - t3}"
    IO.println s!"diag entry 0: {diagQ E}"
    let t5 ← IO.monoMsNow
    IO.println s!"diag ms: {t5 - t4}"
    match (qEnts.drop 6).head? with
    | none => pure ()
    | some E6 =>
      let r6 := checkQ E6
      IO.println s!"checkQ entry 6: {r6}"
      let t6 ← IO.monoMsNow
      IO.println s!"checkQ entry 6 ms: {t6 - t5}"

end NahmDR.Cen14Q
