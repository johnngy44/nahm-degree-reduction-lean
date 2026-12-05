import NahmDR.Cen14Q

/-!
# The Eisenstein census (Section 14)

"Classification of symmetric rank-two modular Nahm sums" (arXiv:2611.12868), Section 14.
At an approximate centre `(x₀, y₀)` the defects `η₁, η₂` of the Nahm equations
(`x₀^α y₀^β = (1 + η₁)(1 - x₀)^m`, `x₀^β y₀^δ = (1 + η₂)(1 - y₀)^m`) are, modulo `49`,
`η₁ ≡ (m/Q)(aξₓ + bξᵧ - ξ₁ₓ)` and `η₂ ≡ (m/Q)(bξₓ + dξᵧ - ξ₁ᵧ)` with the principal units
`1 + ξ_z = z^Q` (`Const14`). The centre is Eisenstein (`Disc14.disc_core`) when
`‖bη₁ - Hη₂‖ = 1/7`, `H = a + X₀`. `eChk` / `eChkQ` check, in the jet rings of `Cen14` / `Cen14Q`,
that `b(aξₓ + bξᵧ - ξ₁ₓ) - H(bξₓ + dξᵧ - ξ₁ᵧ)` has valuation exactly `1` at every second digit
vector: the constant term is `7·(unit)` and the linear terms are divisible by `7`; and
`rat_e`, `q_e` run them over all census entries.
-/

namespace NahmDR.Cen14E

open NahmDR.Jet14 NahmDR.Jet14.J5 NahmDR.Mod14 NahmDR.Cen14 NahmDR.Cen14Q

/-- The Eisenstein quantity at a rational entry. -/
def ejR (E : Ent) : T :=
  pb E * (pa E * ξx E + pb E * ξy E - ξ1x E) -
    const (E.H : B3) * (pb E * ξx E + pd E * ξy E - ξ1y E)

/-- Valuation exactly one at every second digit vector. -/
def val1 (x : T) : Bool :=
  dv 1 x.c && (x.c.val / 7) % 7 != 0 && [x.l0, x.l1, x.l2, x.l3, x.l4].all (dv 1)

/-- **The Eisenstein check at a rational entry.** -/
def eChk (E : Ent) : Bool := val1 (ejR E)

/-- The Eisenstein quantity at a quadratic entry (`H = θ`). -/
def ejQ (E : EntQ) : QE E :=
  cq E (pb (ratE E)) * (cq E (pa (ratE E)) * ξxQ E + cq E (pb (ratE E)) * ξyQ E - ξ1xQ E) -
    thE E * (cq E (pb (ratE E)) * ξxQ E + cq E (pd (ratE E)) * ξyQ E - ξ1yQ E)

/-- Valuation exactly one at every second digit vector, in `T[θ]`. -/
def val1Q (E : EntQ) (z : QE E) : Bool :=
  dv 1 z.re.c && dv 1 z.im.c && ((z.re.c.val / 7) % 7 != 0 || (z.im.c.val / 7) % 7 != 0) &&
    [z.re.l0, z.re.l1, z.re.l2, z.re.l3, z.re.l4, z.im.l0, z.im.l1, z.im.l2, z.im.l3,
      z.im.l4].all (dv 1)

/-- **The Eisenstein check at a quadratic entry.** -/
def eChkQ (E : EntQ) : Bool := val1Q E (ejQ E)

/-- Every rational census entry has an Eisenstein centre. -/
theorem rat_e : ratEnts.all eChk = true := by
  native_decide

/-- Every quadratic census entry has an Eisenstein centre. -/
theorem q_e : qEnts.all eChkQ = true := by
  native_decide

end NahmDR.Cen14E
