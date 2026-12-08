import NahmDR.Flat24Defs

/-!
# The flat fibres: the Jacobian census

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 15.15. At a
root `h̄` of the census polynomial `gp` of a direction `η̄` (`Flat24Defs.etaOK`) the Jacobian of
the scaled first-order system `z̄ νⱼ + λⱼ = 0` in `(h, z)` is, up to units, `P′ᵢⱼ(h̄)` with
`Pᵢⱼ = νᵢλⱼ − νⱼλᵢ`. The check `jacOK`: for every family, residue `c̄` and direction `η̄ ≠ 0`,
either `gp` is constant (it has no root), or a Bezout identity shows that `P′₁₂`, resp. `P′₁₃`,
does not vanish at any root of `gp` (`bezChk`). `fder` is the formal derivative.
-/

namespace NahmDR

namespace Con24

open FPoly

/-- The formal derivative of a coefficient list. -/
def fder : FP → FP
  | [] => []
  | _ :: l => fadd l (0 :: fder l)

/-- The check for one direction: `gp` constant, or `P′₁₂`, resp. `P′₁₃`, coprime to `gp`. -/
def jacE (Ps : List FP) : Bool :=
  let gp := (mkCertL Ps).gp
  decide (gp.length ≤ 1) || bezChk gp (fder (Ps.getD 0 [])) || bezChk gp (fder (Ps.getD 1 []))

/-- The Jacobian census of one family and one residue `c̄`. -/
def jacFib (f : ℕ) (c : ZMod 7) : Bool :=
  let base := famBase f c
  let tv := famTv f
  let nu := litH.map (nuOf f base)
  let lb := litH.map fun M => tv.map fun i => lamOf f base i M
  (allV tv.length).all fun e => (e.all fun x => decide (x = 0)) ||
    jacE (pairsP nu (lb.map (lamEta tv e)))

/-- **The Jacobian census**: families 1, 3 for all `c̄`, families 2, 4 at `c̄ = 3`. -/
def jacOK : Bool :=
  ((List.range 7).all fun c => jacFib 1 (c : ZMod 7) && jacFib 3 (c : ZMod 7)) &&
    (jacFib 2 3 && jacFib 4 3)

end Con24

end NahmDR
