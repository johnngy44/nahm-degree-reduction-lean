import NahmDR.Cen14Q

/-!
# The centre census (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
`Disc14.disc_core` needs at the centre `h = a + X₀` that `‖q(h)‖ ≤ 1/7` and `‖q'(h)‖ = 1`
(`Cubic22.qcub`, `Cubic22.dqcub`). Both depend only on first digits. `cChk` / `cChkQ` evaluate
`q` and `q'` in the census jet rings of `Cen14` / `Cen14Q` at `(a, b, d, H)` (rational: `H` the
entry's centre lift; quadratic: `H = θ`) and check that `7 ∣ q` and that `q'` is invertible, at every
second digit vector; `rat_c` and `q_c` run them over all census entries.
-/

namespace NahmDR.Cen14C

open NahmDR.Jet14 NahmDR.Jet14.J5 NahmDR.Mod14 NahmDR.Cen14 NahmDR.Cen14Q NahmDR.Cubic22

/-- `q(H)` at a rational entry. -/
def qC (E : Ent) : T := qcub (pa E) (pb E) (pd E) (const (E.H : B3))

/-- `q'(H)` at a rational entry. -/
def dqC (E : Ent) : T := dqcub (pa E) (pb E) (pd E) (const (E.H : B3))

/-- **The centre check at a rational entry.** -/
def cChk (E : Ent) : Bool := jdv 1 (qC E) && invOK (dqC E)

/-- `q(θ)` at a quadratic entry, by components (`θ² = n + tθ`, `θ³ = tn + (n + t²)θ`); the
coefficients `k₃, k₂, k₁, k₀` of `q` are computed in `T` (no generic ring code in `T[θ]`). -/
def qCQ (E : EntQ) : QE E :=
  let n := nE E
  let t := tE E
  let c3 := NahmDR.Cubic22.k3 (pd (ratE E))
  let c2 := NahmDR.Cubic22.k2 (pb (ratE E)) (pd (ratE E))
  let c1 := NahmDR.Cubic22.k1 (pa (ratE E)) (pb (ratE E))
  let c0 := NahmDR.Cubic22.k0 (pa (ratE E)) (pb (ratE E))
  ⟨c3 * (t * n) + c2 * n + c0, c3 * (n + t * t) + c2 * t + c1⟩

/-- `q'(θ)` at a quadratic entry, by components. -/
def dqCQ (E : EntQ) : QE E :=
  let n := nE E
  let t := tE E
  let c3 := NahmDR.Cubic22.k3 (pd (ratE E))
  let c2 := NahmDR.Cubic22.k2 (pb (ratE E)) (pd (ratE E))
  let c1 := NahmDR.Cubic22.k1 (pa (ratE E)) (pb (ratE E))
  ⟨3 * c3 * n + c1, 3 * c3 * t + 2 * c2⟩

/-- **The centre check at a quadratic entry.** -/
def cChkQ (E : EntQ) : Bool := jdvQ E 1 (qCQ E) && invOKQ E (dqCQ E)

/-- Every rational census entry has a simple centre. -/
theorem rat_c : ratEnts.all cChk = true := by
  native_decide

/-- Every quadratic census entry has a simple centre. -/
theorem q_c : qEnts.all cChkQ = true := by
  native_decide

/-! ## The component forms are `q(θ)`, `q'(θ)` -/

theorem qCQ_eq (E : EntQ) :
    qCQ E = qcub (cq E (pa (ratE E))) (cq E (pb (ratE E))) (cq E (pd (ratE E))) (thE E) := by
  rw [NahmDR.Cubic22.qcub_eq]
  apply QuadraticAlgebra.ext
  · simp only [qCQ, cq, thE, NahmDR.Cubic22.k3, NahmDR.Cubic22.k2, NahmDR.Cubic22.k1, NahmDR.Cubic22.k0, pow_succ, pow_zero, one_mul, QuadraticAlgebra.re_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_sub,
      QuadraticAlgebra.im_sub, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
      QuadraticAlgebra.im_add, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
    ring
  · simp only [qCQ, cq, thE, NahmDR.Cubic22.k3, NahmDR.Cubic22.k2, NahmDR.Cubic22.k1, NahmDR.Cubic22.k0, pow_succ, pow_zero, one_mul, QuadraticAlgebra.re_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_sub,
      QuadraticAlgebra.im_sub, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
      QuadraticAlgebra.im_add, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
    ring

theorem dqCQ_eq (E : EntQ) :
    dqCQ E = dqcub (cq E (pa (ratE E))) (cq E (pb (ratE E))) (cq E (pd (ratE E))) (thE E) := by
  rw [NahmDR.Cubic22.dqcub_eq]
  apply QuadraticAlgebra.ext
  · simp only [dqCQ, cq, thE, NahmDR.Cubic22.k3, NahmDR.Cubic22.k2, NahmDR.Cubic22.k1, pow_succ, pow_zero, one_mul, QuadraticAlgebra.re_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_sub,
      QuadraticAlgebra.im_sub, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
      QuadraticAlgebra.im_add, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
    ring
  · simp only [dqCQ, cq, thE, NahmDR.Cubic22.k3, NahmDR.Cubic22.k2, NahmDR.Cubic22.k1, pow_succ, pow_zero, one_mul, QuadraticAlgebra.re_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_sub,
      QuadraticAlgebra.im_sub, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
      QuadraticAlgebra.im_add, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
    ring

end NahmDR.Cen14C
