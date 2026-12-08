import NahmDR.BP24Red
import NahmDR.Asm22

/-!
# Canonical shift poles: simple admissible roots (Section 11.17)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.17.
For the canonical matrix `(1, b; b, d)` (`b = -h`, `d = τ`) the cubic of the determinant chart is

  `q(H) = d(d - 1)H³ - b²(b + 2d - 1)H² + b³(1 + b)H`   (`Cubic22.qcub 1 b d H`).

At a determinant place with `X, 1 + X, Y, 1 + Y` units, the residue of `H = 1 + X` is not a root
of the inadmissible factors `F(H) = H(H - 1)(b² - dH)(b² + (1 - d)H)`: they are `1 + X`, `X`,
`HY` and `H(1 + Y)` modulo `7`. For 39 of the 42 residues `(b, d)` with `b ≢ 0` (all but the
repeated rows `(3, 5)`, `(5, 6)` and the zero-cubic row `(6, 1)`) the admissible roots of `q` are
simple: a certificate `A q + B q' = F^N` over `𝔽₇` (`certs`, checked by `decide`) shows that a
common root of `q` and `q'` is a root of `F`.

* `fev_qL`, `fev_dqL`, `fev_FL`, `fev_fpowL`: the lists modulo `7` evaluated in a ring of
  characteristic `7` (`BP.fev`);
* `cert_root`: in a domain of characteristic `7`, a certificate excludes a common root of `q`
  and `q'` off `F = 0`;
* `dq_unit`: at a determinant place over `ℂ₇` of a residue with a certificate, `q(h)` small
  forces `q'(h)` a unit.

`tools/canu/cert.py` computes the certificates (extended Euclid over `𝔽₇`); only the check
`certs_ok` enters the proofs.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Res22 NahmDR.BP
open NahmDR.Cubic22 (qcub dqcub)

namespace NahmDR.CanU

/-! ## The polynomials modulo `7` -/

/-- `q(H)` for `a = 1`, modulo `7`, lowest coefficient first. -/
def qL (b d : ℕ) : List ℕ :=
  [0, b ^ 3 * (1 + b) % 7, 6 * b ^ 2 * (b + 2 * d + 6) % 7, d * (d + 6) % 7]

/-- `q'(H)` for `a = 1`, modulo `7`. -/
def dqL (b d : ℕ) : List ℕ :=
  [b ^ 3 * (1 + b) % 7, 12 * b ^ 2 * (b + 2 * d + 6) % 7, 3 * d * (d + 6) % 7]

/-- The inadmissible factors `H (H - 1) (b² - dH) (b² + (1 - d)H)`, modulo `7`. -/
def FL (b d : ℕ) : List ℕ :=
  fmul (fmul (fmul [0, 1] [6, 1]) [b ^ 2 % 7, 6 * d % 7]) [b ^ 2 % 7, (1 + 6 * d) % 7]

/-- Powers of a polynomial modulo `7`. -/
def fpowL (p : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => fmul p (fpowL p n)

/-- The certificates `(b, d, N, A, B)` with `A q + B q' = F^N` modulo `7`, for the 39 simple
residues. -/
def certs : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) :=
  [(1, 0, 0, [], [4]), (1, 1, 0, [2], [4,6]), (1, 2, 1, [0,3,5,6], [0,3,4,2,5]),
    (1, 3, 0, [1], [4,2]), (1, 4, 0, [3,6], [4,1,5]), (1, 5, 0, [6,4], [4,6,1]),
    (1, 6, 0, [4,5], [4,2,3]), (2, 0, 0, [1], [5,3]), (2, 1, 0, [3], [5,2]),
    (2, 2, 0, [3,5], [5,3,3]), (2, 3, 0, [0,4], [5,0,1]), (2, 4, 0, [3,4], [5,5,1]),
    (2, 5, 0, [6,2], [5,3,4]), (2, 6, 0, [4,2], [5,6,4]), (3, 0, 0, [1], [5,3]),
    (3, 1, 0, [2], [5,6]), (3, 2, 0, [4], [5,1]), (3, 3, 0, [6,2], [5,3,4]),
    (3, 4, 0, [4,4], [5,2,1]), (3, 6, 0, [0,6], [5,0,5]), (4, 0, 0, [6], [3,4]),
    (4, 1, 0, [3], [3,2]), (4, 2, 0, [0,3], [3,0,6]), (4, 3, 0, [6,1], [3,3,2]),
    (4, 4, 0, [0,5], [3,4,3]), (4, 5, 0, [0,6], [3,6,5]), (4, 6, 0, [4,6], [3,4,5]),
    (5, 0, 0, [1], [1,3]), (5, 1, 0, [5], [1,1]), (5, 2, 0, [3,6], [1,5,5]),
    (5, 3, 0, [1], [1,2]), (5, 4, 0, [4], [1,1]), (5, 5, 0, [0,1], [1,0,2]),
    (6, 0, 1, [], [5,0,2]), (6, 2, 1, [4,5,6,6], [2,0,6,1,5]), (6, 3, 1, [3,3,5,3], [1,0,3,4,6]),
    (6, 4, 1, [5,2,4,3], [3,0,5,0,6]), (6, 5, 1, [6,3,6,6], [4,0,3,2,5]),
    (6, 6, 1, [1,2,6,5], [6,0,5,0,3])]

/-- The identity of a certificate. -/
def certOK (c : ℕ × ℕ × ℕ × List ℕ × List ℕ) : Bool :=
  decide (fadd (fmul c.2.2.2.1 (qL c.1 c.2.1)) (fmul c.2.2.2.2 (dqL c.1 c.2.1)) =
    fpowL (FL c.1 c.2.1) c.2.2.1)

theorem certs_ok : certs.all certOK = true := by native_decide

/-- The residues with a certificate. -/
def simpleC (b d : ℕ) : Bool := certs.any fun c => c.1 == b && c.2.1 == d

/-- The check behind `simpleC_of`. -/
def simpleCOK : Bool :=
  (List.range 7).all fun b => (List.range 7).all fun d =>
    decide (b ≠ 0 → ¬(b = 6 ∧ d = 1) → ¬(b = 3 ∧ d = 5) → ¬(b = 5 ∧ d = 6) → simpleC b d = true)

theorem simpleCOK_ok : simpleCOK = true := by native_decide

/-- The simple residues: all `b ≢ 0` except `(3, 5)`, `(5, 6)`, `(6, 1)`. -/
theorem simpleC_of : ∀ b < 7, ∀ d < 7, b ≠ 0 → ¬(b = 6 ∧ d = 1) → ¬(b = 3 ∧ d = 5) →
    ¬(b = 5 ∧ d = 6) → simpleC b d = true := by
  intro b hb d hd
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp simpleCOK_ok b
    (List.mem_range.mpr hb)) d (List.mem_range.mpr hd))

/-- A simple residue has a certificate. -/
theorem cert_of_simple {b d : ℕ} (h : simpleC b d = true) :
    ∃ (N : ℕ) (A B : List ℕ), fadd (fmul A (qL b d)) (fmul B (dqL b d)) = fpowL (FL b d) N := by
  unfold simpleC at h
  obtain ⟨c, hc, hcb⟩ := List.any_eq_true.mp h
  have hok := List.all_eq_true.mp certs_ok c hc
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hcb
  obtain ⟨h1, h2⟩ := hcb
  refine ⟨c.2.2.1, c.2.2.2.1, c.2.2.2.2, ?_⟩
  subst h1
  subst h2
  unfold certOK at hok
  exact of_decide_eq_true hok

/-! ## Evaluation in characteristic `7` -/

section Eval

variable {R : Type*} [CommRing R] [CharP R 7]

theorem fev_qL (b d : ℕ) (h : R) : fev (qL b d) h = qcub (1 : R) (b : R) (d : R) h := by
  simp only [qL, fev_cons, fev_nil, cast_mod7]
  push_cast
  unfold qcub
  linear_combination
    (h ^ 2 * (b : R) ^ 2 * ((b : R) + 2 * (d : R) + 5) + h ^ 3 * (d : R)) * (seven_eq_zero (R := R))

theorem fev_dqL (b d : ℕ) (h : R) : fev (dqL b d) h = dqcub (1 : R) (b : R) (d : R) h := by
  simp only [dqL, fev_cons, fev_nil, cast_mod7]
  push_cast
  unfold dqcub
  linear_combination
    (2 * h * (b : R) ^ 2 * ((b : R) + 2 * (d : R) + 5) + 3 * h ^ 2 * (d : R)) * (seven_eq_zero (R := R))

theorem fev_FL (b d : ℕ) (h : R) :
    fev (FL b d) h = h * (h - 1) * ((b : R) ^ 2 - (d : R) * h) * ((b : R) ^ 2 + (1 - (d : R)) * h) := by
  have f0 : fev [0, 1] h = h := by
    simp only [fev_cons, fev_nil, Nat.cast_zero, Nat.cast_one]
    ring
  have f1 : fev [6, 1] h = h - 1 := by
    simp only [fev_cons, fev_nil, Nat.cast_ofNat, Nat.cast_one]
    linear_combination (seven_eq_zero (R := R))
  have f2 : fev [b ^ 2 % 7, 6 * d % 7] h = (b : R) ^ 2 - (d : R) * h := by
    simp only [fev_cons, fev_nil, cast_mod7]
    push_cast
    linear_combination ((d : R) * h) * (seven_eq_zero (R := R))
  have f3 : fev [b ^ 2 % 7, (1 + 6 * d) % 7] h = (b : R) ^ 2 + (1 - (d : R)) * h := by
    simp only [fev_cons, fev_nil, cast_mod7]
    push_cast
    linear_combination ((d : R) * h) * (seven_eq_zero (R := R))
  rw [FL, fev_fmul, fev_fmul, fev_fmul, f0, f1, f2, f3]

theorem fev_fpowL (p : List ℕ) (h : R) : ∀ n : ℕ, fev (fpowL p n) h = fev p h ^ n
  | 0 => by
    simp only [fpowL, fev_cons, fev_nil, pow_zero, Nat.cast_one, mul_zero, add_zero]
  | n + 1 => by rw [fpowL, fev_fmul, fev_fpowL p h n, pow_succ']

/-- **A certificate excludes a common root of `q` and `q'` off `F = 0`.** -/
theorem cert_root [IsDomain R] {b d N : ℕ} {A B : List ℕ}
    (hc : fadd (fmul A (qL b d)) (fmul B (dqL b d)) = fpowL (FL b d) N) {h : R}
    (hq : qcub (1 : R) (b : R) (d : R) h = 0) (hF : fev (FL b d) h ≠ 0) :
    dqcub (1 : R) (b : R) (d : R) h ≠ 0 := by
  intro hdq
  have e := congrArg (fun l => fev l h) hc
  simp only [fev_fadd, fev_fmul, fev_qL, fev_dqL, fev_fpowL, hq, hdq, mul_zero, add_zero] at e
  exact hF (pow_eq_zero e.symm)

end Eval

/-! ## At a determinant place over `ℂ₇` -/

set_option maxHeartbeats 1000000 in
/-- **Simple admissible roots at a determinant place** (Section 11.17). Let `a ≡ 1`, `b ≡ b₀`,
`d ≡ d₀` with a certificate, `X, 1 + X, Y, 1 + Y` units and `D = (a + X)(d + Y) - b²` small. If
`q(h)` is small (`h = a + X`), then `q'(h)` is a unit. -/
theorem dq_unit {b0 d0 N : ℕ} {A B : List ℕ}
    (hc : fadd (fmul A (qL b0 d0)) (fmul B (dqL b0 d0)) = fpowL (FL b0 d0) N)
    {a b d X Y : C7} (ca : ‖a - ((1 : ℕ) : C7)‖ < 1) (cb : ‖b - (b0 : C7)‖ < 1)
    (cd : ‖d - (d0 : C7)‖ < 1) (uX : ‖X‖ = 1) (uX1 : ‖1 + X‖ = 1) (uY : ‖Y‖ = 1)
    (uY1 : ‖1 + Y‖ = 1) (sD : ‖hessDet a b d X Y‖ < 1) (hq : ‖qcub a b d (a + X)‖ < 1) :
    ‖dqcub a b d (a + X)‖ = 1 := by
  have ia : ‖a‖ ≤ 1 := Cen22.int_of_cong ca
  have ib : ‖b‖ ≤ 1 := Cen22.int_of_cong cb
  have id : ‖d‖ ≤ 1 := Cen22.int_of_cong cd
  obtain ⟨aO, eaO⟩ : ∃ aO : O7, (aO : C7) = a := ⟨oc a ia, rfl⟩
  obtain ⟨bO, ebO⟩ : ∃ bO : O7, (bO : C7) = b := ⟨oc b ib, rfl⟩
  obtain ⟨dO, edO⟩ : ∃ dO : O7, (dO : C7) = d := ⟨oc d id, rfl⟩
  obtain ⟨XO, eXO⟩ : ∃ XO : O7, (XO : C7) = X := ⟨oc X (le_of_eq uX), rfl⟩
  obtain ⟨YO, eYO⟩ : ∃ YO : O7, (YO : C7) = Y := ⟨oc Y (le_of_eq uY), rfl⟩
  -- the residues
  have ra : res aO = 1 := by
    have h := res_of_cong (z := aO) (n := 1) (by rw [eaO]; exact ca)
    rw [h, Nat.cast_one, map_one]
  have rb : res bO = (b0 : k7) := by
    rw [res_of_cong (z := bO) (n := b0) (by rw [ebO]; exact cb), map_natCast]
  have rd : res dO = (d0 : k7) := by
    rw [res_of_cong (z := dO) (n := d0) (by rw [edO]; exact cd), map_natCast]
  have hX : res XO ≠ 0 := res_ne_zero.mpr (by rw [eXO]; exact uX)
  have hY : res YO ≠ 0 := res_ne_zero.mpr (by rw [eYO]; exact uY)
  have hX1 : 1 + res XO ≠ 0 := by
    have h : res (1 + XO) ≠ 0 := by
      apply res_ne_zero.mpr
      have e : ((1 + XO : O7) : C7) = 1 + X := by
        rw [← eXO]
        rfl
      rw [e]
      exact uX1
    rwa [RingHom.map_add, RingHom.map_one] at h
  have hY1 : 1 + res YO ≠ 0 := by
    have h : res (1 + YO) ≠ 0 := by
      apply res_ne_zero.mpr
      have e : ((1 + YO : O7) : C7) = 1 + Y := by
        rw [← eYO]
        rfl
      rw [e]
      exact uY1
    rwa [RingHom.map_add, RingHom.map_one] at h
  -- the determinant: `h (d + Y) ≡ b²`
  have hD := Asm22.t_hess eaO ebO edO eXO eYO sD
  rw [ra, rb, rd] at hD
  -- `q(h) ≡ 0`
  obtain ⟨z, hz1, hz2⟩ := Asm22.t_qcub eaO ebO edO eXO
  have hq0 : qcub (1 : k7) (b0 : k7) (d0 : k7) (1 + res XO) = 0 := by
    have h0 : res z = 0 := res_small (by rw [hz1]; exact hq)
    rw [hz2, ra, rb, rd] at h0
    rw [Cubic22.qcub_eq]
    exact h0
  by_contra hne
  have ihX : ‖a + X‖ ≤ 1 := Cubic22.i_add ia (le_of_eq uX)
  have idq : ‖dqcub a b d (a + X)‖ ≤ 1 := (Cubic22.norm_qcub ia ib id ihX).2
  have sdq : ‖dqcub a b d (a + X)‖ < 1 := lt_of_le_of_ne idq hne
  have hdq0 : dqcub (1 : k7) (b0 : k7) (d0 : k7) (1 + res XO) = 0 := by
    have e1 : ((dqcub aO bO dO (aO + XO) : O7) : C7) = dqcub a b d (a + X) := by
      rw [← eaO, ← ebO, ← edO, ← eXO]
      exact Cubic22.map_dqcub O7.subtype aO bO dO (aO + XO)
    have h0 : res (dqcub aO bO dO (aO + XO)) = 0 := res_small (by rw [e1]; exact sdq)
    rw [Cubic22.map_dqcub res, RingHom.map_add, ra, rb, rd] at h0
    exact h0
  have hF : fev (FL b0 d0) (1 + res XO) ≠ 0 := by
    rw [fev_FL]
    have e1 : (1 + res XO) - 1 = res XO := by ring
    have e2 : (b0 : k7) ^ 2 - (d0 : k7) * (1 + res XO) = (1 + res XO) * res YO := by
      linear_combination (-1 : k7) * hD
    have e3 : (b0 : k7) ^ 2 + (1 - (d0 : k7)) * (1 + res XO) = (1 + res XO) * (1 + res YO) := by
      linear_combination (-1 : k7) * hD
    rw [e1, e2, e3]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hX1 hX) (mul_ne_zero hX1 hY))
      (mul_ne_zero hX1 hY1)
  exact cert_root hc hq0 hF hdq0

end NahmDR.CanU
