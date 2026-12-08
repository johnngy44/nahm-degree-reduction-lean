import NahmDR.Cen14Q
import NahmDR.BPPsi
import NahmDR.Calc
import NahmDR.JetL

/-!
# The mixed repeated-centre fibres: the computation (Proposition 14.15)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.9,
Lemma 14.14 and Proposition 14.15. On the repeated-root residue `(a, b, d) ≡ (4, 6, 4)` (root of
multiplicity three, centre `H ≡ 6`, local Nahm length five) the shift residues
`(B, C) ≡ (1, 1), (2, 2), (6, 6)` (with `r̄ = 1, 4, 6`) have one quadratic determinant-unit point,
and the whole-field norms allow four places at the centre together with the two places over that
point. For each of these entries this file computes:

* the centre (`cenOK`, `cmpJ`): with `Cen14` at the rational centre `H`, the Nahm series `G` and the
  block `J₂` along the curve; `7 ∣ G₄`, `7 ∣ J₀, …, J₃`, `J₄` a unit, and the coefficients of
  index at most four of `D²A_G` and `D⁴` divisible by `49` (so `E₂ = J₂ + rD²A_G + 36/5 r²D⁴`
  agrees with `J₂` there modulo `49` for every integral `r`); and the comparison jet
  `G₁J₄ − G₅J₀`;
* the determinant-unit point (`duOK`, in `L5[θ]`): a lift `(X', Y')` in `ℤ[θ]`, `θ² = −h₀ − h₁θ`, that solves
  the Nahm equations modulo `49` in principal-unit form: `z⁴⁸ − 1` is divisible by `7` for
  `z = x', y', 1 − x', 1 − y'` (`x' = X'/(1 + X')`), and the two linear relations of the
  principal parts hold modulo `49`;
* `Ψ₂, Ψ₃, Ψ₄` at `(a, b, d, B, C, X', Y')` with the second digits of `a, b, d, B, C` as
  first-order jets (`JetL.L5`; `VjL`: the universal `BP.psiLit j` at the universal variables);
* the verdict (`finalOK`): at every second digit vector one of the six coordinates of
  `Ψ₂, Ψ₃, Ψ₄` is nonzero modulo `49`, or `G₁J₄ − G₅J₀` is (Lemma 14.14 forces the digits, and
  then the comparison of Proposition 14.15 fails).

This file only computes; the semantic side is in `Mix14Cen`, `Mix14DU` and `Mix14`.
-/

namespace NahmDR.Mix14

open NahmDR.Jet14 NahmDR.Jet14.J5 NahmDR.Mod14 NahmDR.Img14 NahmDR.Cen14 NahmDR.Cen14Q NahmDR.JetL

/-- An entry: matrix and shift residues, the centre `H`, the quadratic `θ² = −h₀ − h₁θ`, and the
determinant-unit point `X' = Xr + Xi θ`, `Y' = Yr + Yi θ` (modulo `343`). -/
structure MixE where
  a : ℕ
  b : ℕ
  d : ℕ
  B : ℕ
  C : ℕ
  H : ℕ
  h0 : ℕ
  h1 : ℕ
  Xr : ℕ
  Xi : ℕ
  Yr : ℕ
  Yi : ℕ
deriving DecidableEq, Repr

/-- The rational centre entry. -/
def entC (M : MixE) : Ent := ⟨M.a, M.b, M.d, M.B, M.C, M.H⟩

/-- The quadratic entry (for the ring `T[θ]`). -/
def entQ (M : MixE) : EntQ := ⟨M.a, M.b, M.d, M.B, M.C, M.h0, M.h1⟩

/-! ## The centre -/

/-- The lists of the centre: `G`, `J₂`, `D`, `A_G` along the curve. -/
def GLc (E : Ent) : List T := GsL E
def JLc (E : Ent) : List T := blockL J2p (parV E) (mkTab (XsL E) (YsL E))
def ALc (E : Ent) : List T := blockL AGp (parV E) (mkTab (XsL E) (YsL E))
def DLc (E : Ent) : List T := DL E (XsL E) (YsL E)
def DDA (E : Ent) : List T := lmul 6 (lmul 6 (DLc E) (DLc E)) (ALc E)
def D4L (E : Ent) : List T := lmul 6 (lmul 6 (DLc E) (DLc E)) (lmul 6 (DLc E) (DLc E))

/-- The checks at the centre. -/
def cenOK (E : Ent) : Bool :=
  ((E.H : B3) * (E.H : B3)⁻¹ == 1) && ((6 : B3) * (6 : B3)⁻¹ == 1) &&
  ((List.range 5).all fun j => ((j + 1 : ℕ) : T) * invT (j + 1) == 1) &&
  invOK (1 + X0 E) && invOK (1 + Y0 E) && invOK (const 6 * pb E) && invOK (pb E) &&
  invOK (1 - x0 E) && invOK (1 - y0 E * C1 E) &&
  jdv 1 (ξx E) && jdv 1 (ξy E) && jdv 1 (ξ1x E) && jdv 1 (ξ1y E) &&
  jdv 1 (lget (GLc E) 4) &&
  jdv 1 (lget (JLc E) 0) && jdv 1 (lget (JLc E) 1) && jdv 1 (lget (JLc E) 2) &&
  jdv 1 (lget (JLc E) 3) && unit7 (lget (JLc E) 4) &&
  ((List.range 5).all fun n => jdv 2 (lget (DDA E) n) && jdv 2 (lget (D4L E) n))

/-- The comparison jet `G₁J₄ − G₅J₀`. -/
def cmpJ (E : Ent) : T := lget (GLc E) 1 * lget (JLc E) 4 - lget (GLc E) 5 * lget (JLc E) 0

/-! ## The ring `L5[θ]` -/

/-- `L5[θ]`, `θ² = n + tθ`. -/
abbrev QL (n t : L5) : Type := QuadraticAlgebra L5 n t

section QLring

variable {n t : L5}

/-- The embedding `L5 → L5[θ]`. -/
def cqL (x : L5) : QL n t := ⟨x, 0⟩

/-- `θ`. -/
def thL : QL n t := ⟨0, 1⟩

/-- `xᵏ` by repeated multiplication. -/
def qpowL (x : QL n t) : ℕ → QL n t
  | 0 => 1
  | k + 1 => x * qpowL x k

/-- `∑ cᵢ xⁱ` by Horner's rule (integer coefficients reduced modulo `49`). -/
def hornL (x : QL n t) : List ℤ → QL n t
  | [] => 0
  | c :: cs => cqL (L5.const ((c : Z49))) + x * hornL x cs

/-- A monomial at values in `L5[θ]`. -/
def evalMonL (v : ℕ → QL n t) : ℕ → Mon → QL n t
  | _, [] => 1
  | i, e :: es => if e = 0 then evalMonL v (i + 1) es else qpowL (v i) e * evalMonL v (i + 1) es

/-- A polynomial at values in `L5[θ]` (accumulator; coefficients reduced modulo `49`). -/
def evalLA (v : ℕ → QL n t) (acc : QL n t) : QPoly → QL n t
  | [] => acc
  | (m, c) :: p => evalLA v (acc + cqL (L5.const (qmod 2 c)) * evalMonL v 0 m) p

/-- The norm form `x² + txy − ny²`. -/
def qnormL (z : QL n t) : L5 := z.re * z.re + t * z.re * z.im - n * z.im * z.im

/-- The inverse of a unit. -/
def qinvL (z : QL n t) : QL n t :=
  ⟨(z.re + t * z.im) * L5.inv (qnormL z), -(z.im * L5.inv (qnormL z))⟩

/-- `z⁴⁸` by squaring. -/
def p48L (z : QL n t) : QL n t :=
  let z3 := z * z * z
  let z6 := z3 * z3
  let z12 := z6 * z6
  let z24 := z12 * z12
  z24 * z24

/-- `z · z⁻¹ = 1`. -/
def invOKL (z : QL n t) : Bool := z * qinvL z == 1

/-- `7` divides both coordinates (at every digit vector). -/
def dv1L (z : QL n t) : Bool := z.re.c.val % 7 == 0 && z.im.c.val % 7 == 0

/-- Zero at every digit vector. -/
def zeroL (x : L5) : Bool :=
  x.c == 0 && x.l0.val % 7 == 0 && x.l1.val % 7 == 0 && x.l2.val % 7 == 0 &&
    x.l3.val % 7 == 0 && x.l4.val % 7 == 0

/-- `49` divides both coordinates (at every digit vector). -/
def dv2L (z : QL n t) : Bool := zeroL z.re && zeroL z.im

/-- Both coordinates vanish at a digit vector. -/
def sysL (u0 u1 u2 u3 u4 : Z49) (z : QL n t) : Bool :=
  L5.evF u0 u1 u2 u3 u4 z.re == 0 && L5.evF u0 u1 u2 u3 u4 z.im == 0

end QLring

/-! ## The determinant-unit point -/

def nM (M : MixE) : L5 := L5.const (-(M.h0 : Z49))
def tM (M : MixE) : L5 := L5.const (-(M.h1 : Z49))

/-- The census ring of an entry. -/
abbrev QM (M : MixE) : Type := QL (nM M) (tM M)

/-- The parameters as jets. -/
def paL (M : MixE) : L5 := L5.const (M.a : Z49) + L5.eps 0
def pbL (M : MixE) : L5 := L5.const (M.b : Z49) + L5.eps 1
def pdL (M : MixE) : L5 := L5.const (M.d : Z49) + L5.eps 2
def pBL (M : MixE) : L5 := L5.const (M.B : Z49) + L5.eps 3
def pCL (M : MixE) : L5 := L5.const (M.C : Z49) + L5.eps 4

/-- `X' = Xr + Xi θ`. -/
def XpL (M : MixE) : QM M := cqL (L5.const (M.Xr : Z49)) + cqL (L5.const (M.Xi : Z49)) * thL

/-- `Y' = Yr + Yi θ`. -/
def YpL (M : MixE) : QM M := cqL (L5.const (M.Yr : Z49)) + cqL (L5.const (M.Yi : Z49)) * thL

/-- The values of the universal variables at `(a, b, d, B, C, X', Y')` (`Top5.uval5`). -/
def uvL (M : MixE) (i : ℕ) : QM M :=
  if i = 2 then (cqL (paL M) + XpL M) * (cqL (pdL M) + YpL M) - cqL (pbL M * pbL M)
  else if i = 3 then cqL (pdL M) + YpL M
  else if i = 4 then -cqL (pbL M)
  else if i = 5 then cqL (paL M) + XpL M
  else if i = 6 then cqL (pBL M)
  else if i = 7 then cqL (pCL M)
  else if 8 ≤ i ∧ i ≤ 18 then hornL (XpL M) (Calc.pnc (i - 8))
  else if 19 ≤ i ∧ i ≤ 29 then hornL (YpL M) (Calc.pnc (i - 19))
  else 0

/-- The table of the thirty values. -/
def vtabL (M : MixE) : List (QM M) := (List.range 30).map (uvL M)

/-- `Ψⱼ` at the determinant-unit point, the second digits as jets. -/
def VjL (M : MixE) (j : ℕ) : QM M :=
  let tb := vtabL M
  evalLA (fun i => tb.getD i 0) 0 (BP.psiLit j)

/-- `x' = X'/(1 + X')`, `y' = Y'/(1 + Y')`. -/
def xpL (M : MixE) : QM M := XpL M * qinvL (1 + XpL M)
def ypL (M : MixE) : QM M := YpL M * qinvL (1 + YpL M)

/-- The principal parts `z⁴⁸ − 1` of `x', y', 1 − x', 1 − y'`. -/
def uxL (M : MixE) : QM M := p48L (xpL M) - 1
def uyL (M : MixE) : QM M := p48L (ypL M) - 1
def u1xL (M : MixE) : QM M := p48L (1 - xpL M) - 1
def u1yL (M : MixE) : QM M := p48L (1 - ypL M) - 1

/-- The checks at the determinant-unit point: the lift solves the Nahm equations modulo `49`. -/
def duOK (M : MixE) : Bool :=
  nfOK (entQ M) && invOKL (1 + XpL M) && invOKL (1 + YpL M) &&
  dv1L (uxL M) && dv1L (uyL M) && dv1L (u1xL M) && dv1L (u1yL M) &&
  dv2L (u1xL M - cqL (L5.const (M.a : Z49)) * uxL M - cqL (L5.const (M.b : Z49)) * uyL M) &&
  dv2L (u1yL M - cqL (L5.const (M.b : Z49)) * uxL M - cqL (L5.const (M.d : Z49)) * uyL M)

/-! ## The verdict -/

/-- At every second digit vector, `Ψ₂, Ψ₃, Ψ₄` or the comparison is nonzero modulo `49`. -/
def finalAux {n t : L5} (V2 V3 V4 : QL n t) (cm : T) : Bool :=
  (List.range 7).all fun u0 => (List.range 7).all fun u1 => (List.range 7).all fun u2 =>
    (List.range 7).all fun u3 => (List.range 7).all fun u4 =>
      !(sysL (u0 : Z49) (u1 : Z49) (u2 : Z49) (u3 : Z49) (u4 : Z49) V2 &&
          sysL (u0 : Z49) (u1 : Z49) (u2 : Z49) (u3 : Z49) (u4 : Z49) V3 &&
          sysL (u0 : Z49) (u1 : Z49) (u2 : Z49) (u3 : Z49) (u4 : Z49) V4) ||
        !dv 2 (evF (u0 : B3) (u1 : B3) (u2 : B3) (u3 : B3) (u4 : B3) cm)

def finalOK (M : MixE) : Bool := finalAux (VjL M 2) (VjL M 3) (VjL M 4) (cmpJ (entC M))

/-- **All the checks for one entry.** -/
def checkMix (M : MixE) : Bool := cenOK (entC M) && duOK M && finalOK M

/-- The three entries at `(a, b, d) ≡ (4, 6, 4)`, `H = 6`, `θ² = 3` (`h₀ = 340`). -/
def mixE1 : MixE := ⟨4, 6, 4, 1, 1, 6, 340, 0, 0, 281, 0, 62⟩
def mixE2 : MixE := ⟨4, 6, 4, 2, 2, 6, 340, 0, 46, 304, 46, 39⟩
def mixE3 : MixE := ⟨4, 6, 4, 6, 6, 6, 340, 0, 244, 44, 244, 299⟩

def mixEnts : List MixE := [mixE1, mixE2, mixE3]

end NahmDR.Mix14
