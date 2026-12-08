import NahmDR.Flat24Defs
import NahmDR.Uch24Lit

/-!
# The determinant-unit census of the integral zero-cubic rows: the definitions

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 17 (the
determinant-unit chart) and Section 20.2 (the first-order rank test at the six exact centres).
At a determinant-unit place the residues `ξ = h̄`, `η = D̄` satisfy `fⱼ(ξ, η) = 0`, where `fⱼ` is the
literal `sUj` (`Uch24Lit.lean`) at `a = β = d = 0` and the residues of the shifts, minus
`r̄ h³D³` for `j = 1`, as a polynomial in `η` with coefficients in `𝔽₇[h]` (`uLevs`, the leading
zero coefficients removed). The first one is linear in `η`: `f₁ = f₁₀(h) + f₁₁(h) η`.

* main branch, `f₁₁(ξ) ≠ 0`: `η = −f₁₀/f₁₁`, so `ξ` is a common root of
  `Pⱼ = Σₖ fⱼₖ (−f₁₀)ᵏ f₁₁^{nⱼ−k}` (`homU`), away from `ξ = 0, −1` and the zeros of `f₁₁`, `f₁₀`
  (`η ≠ 0`), `f₁₁ − f₁₀` (`η ≠ −1`) and `(1 + h) f₁₁ − f₁₀` (`ξ + η + 1 ≠ 0`): a root of `gp` of the
  certificate `mkCertC`;
* special branch, `f₁₁(ξ) = 0`: `f₁₁ = hᵃ M` with `M` linear, so `ξ = x ∈ 𝔽₇` is the root of `M`,
  and `η` is a common root of the `fⱼ(x, ·)`, away from `0, −1, −1 − x`.

`fibOK` checks the certificates and that the degrees of the two `gp` add up to at most `2`, or
(at the shifts `(0,0), (0,1), (1,0)`) the rank test: for every nonzero direction
`e ∈ 𝔽₇⁵` the common roots of `gp` and the linear literals `sG2c`, `sG4c` at `e` (both branches)
are at most two.
-/

namespace NahmDR

namespace Con24

namespace UC

open FPoly

/-- The `D`-levels of a two-variable literal at the direction `(a, b, g)` and the shifts `B, C`
(`ρ = 0`). -/
def levD (a b g B C : ZMod 7) (M : Nest2) : List FP := M.map fun N => fpC B C 0 (dirC a b g N)

/-- Subtract `p` at the level `k`. -/
def subAt : List FP → ℕ → FP → List FP
  | [], 0, p => [fsub [] p]
  | [], k + 1, p => [] :: subAt [] k p
  | q :: L, 0, p => fsub q p :: L
  | q :: L, k + 1, p => q :: subAt L k p

/-- Split off the leading zero levels. -/
def dropZ : List FP → ℕ × List FP
  | [] => (0, [])
  | q :: L => if fzero q then ((dropZ L).1 + 1, (dropZ L).2) else (0, q :: L)

/-- `Σₖ Gₖ (−f₀)ᵏ f₁^{n−k}` for the levels `G₀, …, Gₙ`. -/
def homU (f0 f1 : FP) : List FP → FP
  | [] => []
  | q :: L => fadd (fmul q (fpow f1 L.length)) (fmul (fsub [] f0) (homU f0 f1 L))

/-- The value at `x ∈ 𝔽₇`. -/
def fev (x : ZMod 7) : FP → ZMod 7
  | [] => 0
  | c :: l => c + x * fev x l

/-- The four equations at the residues `(B, C, r)`. -/
def uLevs (B C r : ZMod 7) : List (List FP) :=
  [(dropZ (subAt (levD 0 0 0 B C (parseN2 sU1)) 3 [0, 0, 0, r])).2,
    (dropZ (levD 0 0 0 B C (parseN2 sU2))).2, (dropZ (levD 0 0 0 B C (parseN2 sU3))).2,
    (dropZ (levD 0 0 0 B C (parseN2 sU4))).2]

/-- The polynomials of the main branch. -/
def mainPs (f0 f1 : FP) (L : List (List FP)) : List FP :=
  [homU f0 f1 (L.getD 1 []), homU f0 f1 (L.getD 2 []), homU f0 f1 (L.getD 3 []),
    homU f0 f1 (L.getD 3 [])]

/-- The excluded factors of the main branch. -/
def mainHL (f0 f1 : FP) : FP := fmul (fmul f1 f0) (fmul (fsub f1 f0) (fsub (fmul [1, 1] f1) f0))

/-- The polynomials of the special branch `h = x`. -/
def specPs (L : List (List FP)) (x : ZMod 7) : List FP :=
  [(L.getD 0 []).map (fev x), (L.getD 1 []).map (fev x), (L.getD 2 []).map (fev x),
    (L.getD 3 []).map (fev x)]

/-- The degree bound read off a list. -/
def degB (g : FP) : ℕ := g.length - 1

/-- The rank test in the direction `e`: the common roots of `gp` and the two linear literals
(both branches) are at most two. -/
def rankE (f0 f1 gm gs : FP) (x : ZMod 7) (N2 N4 : Nest2) (e : List (ZMod 7)) : Bool :=
  let l2 := levD (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) (e.getD 4 0) N2
  let l4 := levD (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0) (e.getD 4 0) N4
  let Pm := [gm, homU f0 f1 l2, homU f0 f1 l4, homU f0 f1 l4]
  let Ps := [gs, l2.map (fev x), l4.map (fev x), l4.map (fev x)]
  let km := mkCertC Pm [1]
  let ks := mkCertC Ps [1 + x, 1]
  certChk Pm [1] 12 km && (certChk Ps [1 + x, 1] 12 ks && decide (degB km.gp + degB ks.gp ≤ 2))

/-- The rank test in every nonzero direction. -/
def rankAll (f0 f1 gm gs : FP) (x : ZMod 7) (N2 N4 : Nest2) : Bool :=
  (allV 5).all fun e => (e.all fun c => decide (c = 0)) || rankE f0 f1 gm gs x N2 N4 e

/-- The exceptional shifts. -/
def excOK (B C : ZMod 7) : Bool := decide ((B = 0 ∧ C = 0) ∨ (B = 0 ∧ C = 1) ∨ (B = 1 ∧ C = 0))

/-- The linear literals of the centre. -/
def excS (B C : ZMod 7) : String × String :=
  if B = 0 ∧ C = 0 then (sG2a, sG4a) else if B = 0 ∧ C = 1 then (sG2b, sG4b) else (sG2c, sG4c)

/-- **The check of one fibre.** -/
def fibOK (B C r : ZMod 7) : Bool :=
  let L := uLevs B C r
  let G1 := L.getD 0 []
  let f0 := G1.getD 0 []
  let f1 := G1.getD 1 []
  let Pm := mainPs f0 f1 L
  let hL := mainHL f0 f1
  let km := mkCertC Pm hL
  let sx := stripX0 (f1.length + 1) f1
  let M := sx.2
  let x := -(M.getD 0 0 * finv (M.getD 1 0))
  let Qs := specPs L x
  let ks := mkCertC Qs [1 + x, 1]
  let gs : FP := if M.length = 2 then ks.gp else [1]
  decide (G1.length = 2) && (feq (fmul (fpow [0, 1] sx.1) M) f1 && (certChk Pm hL 12 km &&
    (((decide (M.length = 1) && decide (M.getD 0 0 ≠ 0)) ||
      (decide (M.length = 2) && (decide (M.getD 1 0 ≠ 0) &&
        (decide (M.getD 0 0 + M.getD 1 0 * x = 0) && certChk Qs [1 + x, 1] 12 ks)))) &&
    (decide (degB km.gp + degB gs ≤ 2) ||
      (excOK B C && rankAll f0 f1 km.gp gs x (parseN2 (excS B C).1) (parseN2 (excS B C).2))))))

/-- **The census**: every fibre `(B̄, C̄, r̄) ∈ 𝔽₇³`. -/
def uCenOK : Bool :=
  (List.range 7).all fun b => (List.range 7).all fun c => (List.range 7).all fun r =>
    fibOK (b : ZMod 7) (c : ZMod 7) (r : ZMod 7)

end UC

end Con24

end NahmDR
