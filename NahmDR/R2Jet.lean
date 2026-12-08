import NahmDR.R2Int

/-!
# Row R2: first-order jets of the cyclotomic coefficients

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23: the
Taylor data behind Lemmas 23.2 and 23.3, in the coordinate `u = x/ξ - 1`.

Write `a = 1/2 + αₐ`, `b = b* + α_b`, `d = 1/2 + α_d`, with `b* = w + 1/2` and `w² + w + 1 = 0`, and
let every `‖αᵢ‖ ≤ ε ≤ 1`. The coefficients `rₙ = [uⁿ](Φ/u)` are polynomials in the binomial
exponents `-e₃, -e₄, e₁ - e₃, e₂ - e₄` (`e₁ = 1/b`, `e₂ = -a/b`, `e₃ = d/b`, `e₄ = b - ad/b`), and
`(n+1)! rₙ` is a sum of products of falling factorials (`fact_coeff_Phi`).

* `QW`: computable arithmetic in `ℚ(w)`. `Jet`: a value and three linear coefficients in `ℚ(w)`,
  multiplied to first order. A jet is `ok` when its rational numbers are `7`-integral; `ok` is
  stable under the operations.
* `near_mul`: if `x, y` are within `ε²` of the values of two `ok` jets and `‖y‖ ≤ 1`, then `xy`
  is within `ε²` of the value of their product. Nothing of second order is ever formed.
* `near_jR`: `(n+1)! rₙ` is within `ε²` of the value of the computed jet `jR W (n + 1)`, both for
  the critical chart (`W = w`) and for the fold (`W = -1 - w`); the exponents enter through the
  jets `js1 … js4` (`near_exps`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open PowerSeries NahmDR.Strassmann NahmDR.Branch7

noncomputable section

namespace NahmDR.R2

/-! ## `7`-integral rational numbers -/

/-- `c` is `7`-integral. -/
def okQ (c : ℚ) : Prop := ¬ 7 ∣ c.den

instance (c : ℚ) : Decidable (okQ c) := inferInstanceAs (Decidable (¬ 7 ∣ c.den))

theorem okQ_add {a b : ℚ} (ha : okQ a) (hb : okQ b) : okQ (a + b) := fun h =>
  ((Nat.Prime.dvd_mul (by norm_num)).mp (h.trans (Rat.add_den_dvd a b))).elim ha hb

theorem okQ_mul {a b : ℚ} (ha : okQ a) (hb : okQ b) : okQ (a * b) := fun h =>
  ((Nat.Prime.dvd_mul (by norm_num)).mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb

theorem okQ_neg {a : ℚ} (ha : okQ a) : okQ (-a) := by
  unfold okQ
  rwa [Rat.neg_den]

theorem okQ_sub {a b : ℚ} (ha : okQ a) (hb : okQ b) : okQ (a - b) := by
  rw [sub_eq_add_neg]
  exact okQ_add ha (okQ_neg hb)

theorem okQ_natCast (n : ℕ) : okQ (n : ℚ) := by
  unfold okQ
  simp

theorem okQ_zero : okQ 0 := by
  unfold okQ
  simp

theorem okQ_one : okQ 1 := by
  unfold okQ
  simp

/-- A `7`-integral rational number is integral in `ℂ₇`. -/
theorem norm_ratC_le {c : ℚ} (hc : okQ c) : ‖(c : C7)‖ ≤ 1 := by
  rw [← map_ratCast ιQ, norm_ιQ]
  exact Padic.norm_rat_le_one hc

/-! ## Computable arithmetic in `ℚ(w)` -/

/-- `p + q w`, with `w² + w + 1 = 0`. -/
structure QW where
  p : ℚ
  q : ℚ
  deriving DecidableEq

namespace QW

def add (x y : QW) : QW := ⟨x.p + y.p, x.q + y.q⟩

def neg (x : QW) : QW := ⟨-x.p, -x.q⟩

/-- `(p + qw)(p' + q'w) = (pp' - qq') + (pq' + qp' - qq') w`. -/
def mul (x y : QW) : QW := ⟨x.p * y.p - x.q * y.q, x.p * y.q + x.q * y.p - x.q * y.q⟩

def ofQ (c : ℚ) : QW := ⟨c, 0⟩

def pow (x : QW) : ℕ → QW
  | 0 => ofQ 1
  | n + 1 => (pow x n).mul x

/-- Both rational numbers are `7`-integral. -/
def ok (x : QW) : Prop := okQ x.p ∧ okQ x.q

instance (x : QW) : Decidable x.ok := inferInstanceAs (Decidable (okQ x.p ∧ okQ x.q))

theorem ok_add {x y : QW} (hx : x.ok) (hy : y.ok) : (x.add y).ok :=
  ⟨okQ_add hx.1 hy.1, okQ_add hx.2 hy.2⟩

theorem ok_neg {x : QW} (hx : x.ok) : x.neg.ok := ⟨okQ_neg hx.1, okQ_neg hx.2⟩

theorem ok_mul {x y : QW} (hx : x.ok) (hy : y.ok) : (x.mul y).ok :=
  ⟨okQ_sub (okQ_mul hx.1 hy.1) (okQ_mul hx.2 hy.2),
    okQ_sub (okQ_add (okQ_mul hx.1 hy.2) (okQ_mul hx.2 hy.1)) (okQ_mul hx.2 hy.2)⟩

theorem ok_ofQ {c : ℚ} (hc : okQ c) : (ofQ c).ok := ⟨hc, okQ_zero⟩

theorem ok_pow {x : QW} (hx : x.ok) : ∀ n, (x.pow n).ok
  | 0 => ok_ofQ okQ_one
  | n + 1 => ok_mul (ok_pow hx n) hx

end QW

/-! ## First-order jets -/

/-- `c + la αₐ + lb α_b + ld α_d`, to first order. -/
structure Jet where
  c : QW
  la : QW
  lb : QW
  ld : QW
  deriving DecidableEq

namespace Jet

def add (J K : Jet) : Jet := ⟨J.c.add K.c, J.la.add K.la, J.lb.add K.lb, J.ld.add K.ld⟩

def neg (J : Jet) : Jet := ⟨J.c.neg, J.la.neg, J.lb.neg, J.ld.neg⟩

def sub (J K : Jet) : Jet := J.add K.neg

/-- The product, without the terms of second order. -/
def mul (J K : Jet) : Jet :=
  ⟨J.c.mul K.c, (J.c.mul K.la).add (J.la.mul K.c), (J.c.mul K.lb).add (J.lb.mul K.c),
    (J.c.mul K.ld).add (J.ld.mul K.c)⟩

def const (x : QW) : Jet := ⟨x, QW.ofQ 0, QW.ofQ 0, QW.ofQ 0⟩

def scal (x : QW) (J : Jet) : Jet := ⟨x.mul J.c, x.mul J.la, x.mul J.lb, x.mul J.ld⟩

/-- The linear part. -/
def linPart (J : Jet) : Jet := ⟨QW.ofQ 0, J.la, J.lb, J.ld⟩

def ok (J : Jet) : Prop := J.c.ok ∧ J.la.ok ∧ J.lb.ok ∧ J.ld.ok

instance (J : Jet) : Decidable J.ok :=
  inferInstanceAs (Decidable (J.c.ok ∧ J.la.ok ∧ J.lb.ok ∧ J.ld.ok))

theorem ok_add {J K : Jet} (hJ : J.ok) (hK : K.ok) : (J.add K).ok :=
  ⟨QW.ok_add hJ.1 hK.1, QW.ok_add hJ.2.1 hK.2.1, QW.ok_add hJ.2.2.1 hK.2.2.1,
    QW.ok_add hJ.2.2.2 hK.2.2.2⟩

theorem ok_neg {J : Jet} (hJ : J.ok) : J.neg.ok :=
  ⟨QW.ok_neg hJ.1, QW.ok_neg hJ.2.1, QW.ok_neg hJ.2.2.1, QW.ok_neg hJ.2.2.2⟩

theorem ok_sub {J K : Jet} (hJ : J.ok) (hK : K.ok) : (J.sub K).ok := ok_add hJ (ok_neg hK)

theorem ok_mul {J K : Jet} (hJ : J.ok) (hK : K.ok) : (J.mul K).ok :=
  ⟨QW.ok_mul hJ.1 hK.1, QW.ok_add (QW.ok_mul hJ.1 hK.2.1) (QW.ok_mul hJ.2.1 hK.1),
    QW.ok_add (QW.ok_mul hJ.1 hK.2.2.1) (QW.ok_mul hJ.2.2.1 hK.1),
    QW.ok_add (QW.ok_mul hJ.1 hK.2.2.2) (QW.ok_mul hJ.2.2.2 hK.1)⟩

theorem ok_const {x : QW} (hx : x.ok) : (const x).ok :=
  ⟨hx, QW.ok_ofQ okQ_zero, QW.ok_ofQ okQ_zero, QW.ok_ofQ okQ_zero⟩

theorem ok_scal {x : QW} {J : Jet} (hx : x.ok) (hJ : J.ok) : (scal x J).ok :=
  ⟨QW.ok_mul hx hJ.1, QW.ok_mul hx hJ.2.1, QW.ok_mul hx hJ.2.2.1, QW.ok_mul hx hJ.2.2.2⟩

end Jet

/-! ## The jets of the exponents and of the coefficients -/

/-- `w` and the fold parameter `-1 - w`. -/
def qW : QW := ⟨0, 1⟩

def qW2 : QW := ⟨-1, -1⟩

/-- `a = 1/2 + αₐ`. -/
def jA : Jet := ⟨QW.ofQ (1 / 2), QW.ofQ 1, QW.ofQ 0, QW.ofQ 0⟩

/-- `b = (w + 1/2) + α_b`. -/
def jB : Jet := ⟨⟨1 / 2, 1⟩, QW.ofQ 0, QW.ofQ 1, QW.ofQ 0⟩

/-- `d = 1/2 + α_d`. -/
def jD : Jet := ⟨QW.ofQ (1 / 2), QW.ofQ 0, QW.ofQ 0, QW.ofQ 1⟩

/-- `1/b = β* - β*² α_b + O(ε²)` with `β* = -(4w + 2)/3`, `β*² = -4/3`. -/
def jBi : Jet := ⟨⟨-2 / 3, -4 / 3⟩, QW.ofQ 0, QW.ofQ (4 / 3), QW.ofQ 0⟩

/-- `-e₃ = -d/b`. -/
def js1 : Jet := (jD.mul jBi).neg

/-- `-e₄ = a d/b - b`. -/
def js2 : Jet := (jA.mul (jD.mul jBi)).sub jB

/-- `e₁ - e₃ = 1/b - d/b`. -/
def js3 : Jet := jBi.sub (jD.mul jBi)

/-- `e₂ - e₄ = -a/b - b + a d/b`. -/
def js4 : Jet := ((jA.mul jBi).neg.sub jB).add (jA.mul (jD.mul jBi))

/-- The falling factorial `s(s - 1)⋯(s - k + 1)`. -/
def jP (s : Jet) : ℕ → Jet
  | 0 => Jet.const (QW.ofQ 1)
  | j + 1 => (jP s j).mul (s.sub (Jet.const (QW.ofQ j)))

/-- The constant `C(N, k) (-W)ᵏ`. -/
def qc (W : QW) (N k : ℕ) : QW := (QW.ofQ (N.choose k)).mul (W.neg.pow k)

/-- `∑_{k < m} C(N, k) (-W)ᵏ P_k(s) P_{N-k}(s')`. -/
def jSumAux (W : QW) (s s' : Jet) (N : ℕ) : ℕ → Jet
  | 0 => Jet.const (QW.ofQ 0)
  | k + 1 => (jSumAux W s s' N k).add (Jet.scal (qc W N k) ((jP s k).mul (jP s' (N - k))))

/-- The jet of `N! [Xᴺ] Φ`. -/
def jR (W : QW) (N : ℕ) : Jet :=
  (Jet.scal ((QW.ofQ 1).add W) (jSumAux W js1 js2 N (N + 1))).sub
    (Jet.scal W (jSumAux W js3 js4 N (N + 1)))

/-! ## Values in `ℂ₇` -/

section Ev

variable (w : C7)

/-- The value of `p + qw`. -/
noncomputable def QW.ev (x : QW) : C7 := (x.p : C7) + (x.q : C7) * w

theorem QW.ev_add (x y : QW) : (x.add y).ev w = x.ev w + y.ev w := by
  simp only [QW.ev, QW.add, Rat.cast_add]
  ring

theorem QW.ev_neg (x : QW) : x.neg.ev w = -x.ev w := by
  simp only [QW.ev, QW.neg, Rat.cast_neg]
  ring

theorem QW.ev_mul (hw : w ^ 2 + w + 1 = 0) (x y : QW) : (x.mul y).ev w = x.ev w * y.ev w := by
  simp only [QW.ev, QW.mul, Rat.cast_add, Rat.cast_sub, Rat.cast_mul]
  linear_combination (-((x.q : C7) * (y.q : C7))) * hw

theorem QW.ev_ofQ (c : ℚ) : (QW.ofQ c).ev w = (c : C7) := by
  simp only [QW.ev, QW.ofQ, Rat.cast_zero, zero_mul, add_zero]

theorem QW.ev_pow (hw : w ^ 2 + w + 1 = 0) (x : QW) (n : ℕ) : (x.pow n).ev w = x.ev w ^ n := by
  induction n with
  | zero =>
    show (QW.ofQ 1).ev w = x.ev w ^ 0
    rw [QW.ev_ofQ, Rat.cast_one, pow_zero]
  | succ n ih =>
    show ((x.pow n).mul x).ev w = x.ev w ^ (n + 1)
    rw [QW.ev_mul w hw, ih, pow_succ]

theorem QW.norm_ev_le (hw1 : ‖w‖ ≤ 1) {x : QW} (hx : x.ok) : ‖x.ev w‖ ≤ 1 := by
  refine nle_add2 (norm_ratC_le hx.1) ?_
  rw [norm_mul]
  exact mul_le_one₀ (norm_ratC_le hx.2) (norm_nonneg _) hw1

variable (aa ab ad : C7)

/-- The linear part of the value of a jet. -/
noncomputable def Jet.lin (J : Jet) : C7 := J.la.ev w * aa + J.lb.ev w * ab + J.ld.ev w * ad

/-- The value of a jet. -/
noncomputable def Jet.ev (J : Jet) : C7 := J.c.ev w + J.lin w aa ab ad

theorem Jet.ev_add (J K : Jet) : (J.add K).ev w aa ab ad = J.ev w aa ab ad + K.ev w aa ab ad := by
  simp only [Jet.ev, Jet.lin, Jet.add, QW.ev_add]
  ring

theorem Jet.ev_neg (J : Jet) : J.neg.ev w aa ab ad = -J.ev w aa ab ad := by
  simp only [Jet.ev, Jet.lin, Jet.neg, QW.ev_neg]
  ring

theorem Jet.ev_sub (J K : Jet) : (J.sub K).ev w aa ab ad = J.ev w aa ab ad - K.ev w aa ab ad := by
  rw [Jet.sub, Jet.ev_add, Jet.ev_neg]
  ring

theorem Jet.ev_const (x : QW) : (Jet.const x).ev w aa ab ad = x.ev w := by
  simp only [Jet.ev, Jet.lin, Jet.const, QW.ev_ofQ, Rat.cast_zero, zero_mul, add_zero]

theorem Jet.lin_const (x : QW) : (Jet.const x).lin w aa ab ad = 0 := by
  simp only [Jet.lin, Jet.const, QW.ev_ofQ, Rat.cast_zero, zero_mul, add_zero]

theorem Jet.ev_scal (hw : w ^ 2 + w + 1 = 0) (x : QW) (J : Jet) :
    (Jet.scal x J).ev w aa ab ad = x.ev w * J.ev w aa ab ad := by
  simp only [Jet.ev, Jet.lin, Jet.scal, QW.ev_mul w hw]
  ring

theorem Jet.lin_scal (hw : w ^ 2 + w + 1 = 0) (x : QW) (J : Jet) :
    (Jet.scal x J).lin w aa ab ad = x.ev w * J.lin w aa ab ad := by
  simp only [Jet.lin, Jet.scal, QW.ev_mul w hw]
  ring

theorem Jet.ev_linPart (J : Jet) : J.linPart.ev w aa ab ad = J.lin w aa ab ad := by
  simp only [Jet.ev, Jet.lin, Jet.linPart, QW.ev_ofQ, Rat.cast_zero, zero_add]

theorem Jet.ev_eq (J : Jet) : J.ev w aa ab ad = J.c.ev w + J.lin w aa ab ad := rfl

/-- The product of two jets misses exactly the product of their linear parts. -/
theorem Jet.ev_mul_err (hw : w ^ 2 + w + 1 = 0) (J K : Jet) :
    J.ev w aa ab ad * K.ev w aa ab ad - (J.mul K).ev w aa ab ad =
      J.lin w aa ab ad * K.lin w aa ab ad := by
  simp only [Jet.ev, Jet.lin, Jet.mul, QW.ev_add, QW.ev_mul w hw]
  ring

end Ev

/-! ## Approximation -/

/-- The standing hypotheses: `w² + w + 1 = 0`, and the three parameters are at most `ε ≤ 1`. -/
structure JCtx (w aa ab ad : C7) (ε : ℝ) : Prop where
  hw : w ^ 2 + w + 1 = 0
  hw1 : ‖w‖ ≤ 1
  hε0 : 0 ≤ ε
  hε1 : ε ≤ 1
  ha : ‖aa‖ ≤ ε
  hb : ‖ab‖ ≤ ε
  hd : ‖ad‖ ≤ ε

section Approx

variable {w aa ab ad : C7} {ε : ℝ} (C : JCtx w aa ab ad ε)

include C in
theorem Jet.norm_lin_le {J : Jet} (hJ : J.ok) : ‖J.lin w aa ab ad‖ ≤ ε := by
  show ‖J.la.ev w * aa + J.lb.ev w * ab + J.ld.ev w * ad‖ ≤ ε
  have k : ∀ {x : QW} {z : C7}, x.ok → ‖z‖ ≤ ε → ‖x.ev w * z‖ ≤ ε := by
    intro x z hx hz
    rw [norm_mul]
    calc ‖x.ev w‖ * ‖z‖ ≤ 1 * ε := mul_le_mul (QW.norm_ev_le w C.hw1 hx) hz (norm_nonneg _)
          zero_le_one
      _ = ε := one_mul ε
  exact nle_add2 (nle_add2 (k hJ.2.1 C.ha) (k hJ.2.2.1 C.hb)) (k hJ.2.2.2 C.hd)

include C in
theorem Jet.norm_ev_le {J : Jet} (hJ : J.ok) : ‖J.ev w aa ab ad‖ ≤ 1 := by
  rw [Jet.ev_eq]
  exact nle_add2 (QW.norm_ev_le w C.hw1 hJ.1) ((Jet.norm_lin_le C hJ).trans C.hε1)

include C in
/-- **Products of approximations.** -/
theorem near_mul {x y : C7} {J K : Jet} (hJ : J.ok) (hK : K.ok) (hy : ‖y‖ ≤ 1)
    (hx : ‖x - J.ev w aa ab ad‖ ≤ ε ^ 2) (hy' : ‖y - K.ev w aa ab ad‖ ≤ ε ^ 2) :
    ‖x * y - (J.mul K).ev w aa ab ad‖ ≤ ε ^ 2 := by
  have e : x * y - (J.mul K).ev w aa ab ad = (x - J.ev w aa ab ad) * y +
      J.ev w aa ab ad * (y - K.ev w aa ab ad) + J.lin w aa ab ad * K.lin w aa ab ad := by
    linear_combination Jet.ev_mul_err w aa ab ad C.hw J K
  rw [e]
  refine nle_add2 (nle_add2 ?_ ?_) ?_
  · rw [norm_mul]
    calc ‖x - J.ev w aa ab ad‖ * ‖y‖ ≤ ε ^ 2 * 1 :=
          mul_le_mul hx hy (norm_nonneg _) (sq_nonneg ε)
      _ = ε ^ 2 := mul_one _
  · rw [norm_mul]
    calc ‖J.ev w aa ab ad‖ * ‖y - K.ev w aa ab ad‖ ≤ 1 * ε ^ 2 :=
          mul_le_mul (Jet.norm_ev_le C hJ) hy' (norm_nonneg _) zero_le_one
      _ = ε ^ 2 := one_mul _
  · rw [norm_mul, sq]
    exact mul_le_mul (Jet.norm_lin_le C hJ) (Jet.norm_lin_le C hK) (norm_nonneg _) C.hε0

theorem near_add {x y : C7} {J K : Jet} (hx : ‖x - J.ev w aa ab ad‖ ≤ ε ^ 2)
    (hy : ‖y - K.ev w aa ab ad‖ ≤ ε ^ 2) : ‖x + y - (J.add K).ev w aa ab ad‖ ≤ ε ^ 2 := by
  have e : x + y - (J.add K).ev w aa ab ad = (x - J.ev w aa ab ad) + (y - K.ev w aa ab ad) := by
    rw [Jet.ev_add]
    ring
  rw [e]
  exact nle_add2 hx hy

theorem near_neg {x : C7} {J : Jet} (hx : ‖x - J.ev w aa ab ad‖ ≤ ε ^ 2) :
    ‖-x - J.neg.ev w aa ab ad‖ ≤ ε ^ 2 := by
  have e : -x - J.neg.ev w aa ab ad = -(x - J.ev w aa ab ad) := by
    rw [Jet.ev_neg]
    ring
  rw [e, norm_neg]
  exact hx

theorem near_sub {x y : C7} {J K : Jet} (hx : ‖x - J.ev w aa ab ad‖ ≤ ε ^ 2)
    (hy : ‖y - K.ev w aa ab ad‖ ≤ ε ^ 2) : ‖x - y - (J.sub K).ev w aa ab ad‖ ≤ ε ^ 2 := by
  have e : x - y - (J.sub K).ev w aa ab ad = (x - J.ev w aa ab ad) - (y - K.ev w aa ab ad) := by
    rw [Jet.ev_sub]
    ring
  rw [e]
  exact nle_sub2 hx hy

include C in
theorem near_scal {x : C7} {c : QW} {J : Jet} (hc : c.ok) (hx : ‖x - J.ev w aa ab ad‖ ≤ ε ^ 2) :
    ‖c.ev w * x - (Jet.scal c J).ev w aa ab ad‖ ≤ ε ^ 2 := by
  rw [Jet.ev_scal w aa ab ad C.hw, ← mul_sub, norm_mul]
  calc ‖c.ev w‖ * ‖x - J.ev w aa ab ad‖ ≤ 1 * ε ^ 2 :=
        mul_le_mul (QW.norm_ev_le w C.hw1 hc) hx (norm_nonneg _) zero_le_one
    _ = ε ^ 2 := one_mul _

theorem near_exact {x : C7} {J : Jet} (hx : x = J.ev w aa ab ad) :
    ‖x - J.ev w aa ab ad‖ ≤ ε ^ 2 := by
  rw [hx, sub_self, norm_zero]
  exact sq_nonneg ε

/-- The falling factorial in `ℂ₇`. -/
def fP (s : C7) (k : ℕ) : C7 := ∏ i ∈ Finset.range k, (s - i)

include C in
/-- **Falling factorials.** -/
theorem near_jP {s : C7} {J : Jet} (hs : ‖s‖ ≤ 1) (hJ : J.ok)
    (h : ‖s - J.ev w aa ab ad‖ ≤ ε ^ 2) (k : ℕ) :
    (jP J k).ok ∧ ‖fP s k‖ ≤ 1 ∧ ‖fP s k - (jP J k).ev w aa ab ad‖ ≤ ε ^ 2 := by
  induction k with
  | zero =>
    refine ⟨Jet.ok_const (QW.ok_ofQ okQ_one), ?_, ?_⟩
    · simp [fP]
    · have e : fP s 0 - (jP J 0).ev w aa ab ad = 0 := by
        show fP s 0 - (Jet.const (QW.ofQ 1)).ev w aa ab ad = 0
        rw [Jet.ev_const, QW.ev_ofQ, Rat.cast_one]
        simp [fP]
      rw [e, norm_zero]
      exact sq_nonneg ε
  | succ k ih =>
    obtain ⟨ok_k, n_k, h_k⟩ := ih
    have okK : (J.sub (Jet.const (QW.ofQ k))).ok :=
      Jet.ok_sub hJ (Jet.ok_const (QW.ok_ofQ (okQ_natCast k)))
    have hy : ‖s - (k : C7)‖ ≤ 1 := nle_sub2 hs (norm_num_le k)
    have hy' : ‖(s - (k : C7)) - (J.sub (Jet.const (QW.ofQ k))).ev w aa ab ad‖ ≤ ε ^ 2 := by
      have e : (s - (k : C7)) - (J.sub (Jet.const (QW.ofQ k))).ev w aa ab ad =
          s - J.ev w aa ab ad := by
        rw [Jet.ev_sub, Jet.ev_const, QW.ev_ofQ, Rat.cast_natCast]
        ring
      rw [e]
      exact h
    have eP : fP s (k + 1) = fP s k * (s - (k : C7)) := by
      simp only [fP]
      rw [Finset.prod_range_succ]
    refine ⟨Jet.ok_mul ok_k okK, ?_, ?_⟩
    · rw [eP, norm_mul]
      exact mul_le_one₀ n_k (norm_nonneg _) hy
    · rw [eP]
      exact near_mul C ok_k okK hy h_k hy'

/-- `∑_{k < m} C(N, k) κᵏ P_k(s) P_{N-k}(s')` in `ℂ₇`. -/
def fSum (κ s s' : C7) (N m : ℕ) : C7 :=
  ∑ k ∈ Finset.range m, (N.choose k : C7) * κ ^ k * (fP s k * fP s' (N - k))

include C in
theorem near_jSum {W : QW} (hW : W.ok) {κ s s' : C7} (hκ : W.neg.ev w = κ) {J J' : Jet}
    (hs : ‖s‖ ≤ 1) (hs' : ‖s'‖ ≤ 1) (hJ : J.ok) (hJ' : J'.ok)
    (h : ‖s - J.ev w aa ab ad‖ ≤ ε ^ 2) (h' : ‖s' - J'.ev w aa ab ad‖ ≤ ε ^ 2) (N m : ℕ) :
    (jSumAux W J J' N m).ok ∧ ‖fSum κ s s' N m - (jSumAux W J J' N m).ev w aa ab ad‖ ≤ ε ^ 2 := by
  induction m with
  | zero =>
    refine ⟨Jet.ok_const (QW.ok_ofQ okQ_zero), ?_⟩
    have e : fSum κ s s' N 0 - (jSumAux W J J' N 0).ev w aa ab ad = 0 := by
      show fSum κ s s' N 0 - (Jet.const (QW.ofQ 0)).ev w aa ab ad = 0
      rw [Jet.ev_const, QW.ev_ofQ, Rat.cast_zero]
      simp [fSum]
    rw [e, norm_zero]
    exact sq_nonneg ε
  | succ m ih =>
    obtain ⟨ok_m, h_m⟩ := ih
    obtain ⟨okA, -, hA⟩ := near_jP C hs hJ h m
    obtain ⟨okB, nB, hB⟩ := near_jP C hs' hJ' h' (N - m)
    have hc : (qc W N m).ok := QW.ok_mul (QW.ok_ofQ (okQ_natCast _)) (QW.ok_pow (QW.ok_neg hW) m)
    have hcv : (qc W N m).ev w = (N.choose m : C7) * κ ^ m := by
      rw [qc, QW.ev_mul w C.hw, QW.ev_ofQ, QW.ev_pow w C.hw, hκ, Rat.cast_natCast]
    refine ⟨Jet.ok_add ok_m (Jet.ok_scal hc (Jet.ok_mul okA okB)), ?_⟩
    have e : fSum κ s s' N (m + 1) =
        fSum κ s s' N m + (qc W N m).ev w * (fP s m * fP s' (N - m)) := by
      rw [fSum, Finset.sum_range_succ, hcv]
      rfl
    rw [e]
    exact near_add h_m (near_scal C hc (near_mul C okA okB nB hA hB))

end Approx

/-! ## The coefficients as sums of falling factorials -/

/-- `k! C(r, k) = r(r - 1)⋯(r - k + 1)`. -/
theorem fact_mul_choose (r : ℤ_[7]) (k : ℕ) :
    (k.factorial : ℤ_[7]) * Ring.choose r k = ∏ i ∈ Finset.range k, (r - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := choose_step r k
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    linear_combination (k.factorial : ℤ_[7]) * h

theorem coeff_bR_mul (κ s s' : ℤ_[7]) (N : ℕ) :
    coeff N (bR κ s * bR 1 s') =
      ∑ k ∈ Finset.range (N + 1), κ ^ k * Ring.choose s k * Ring.choose s' (N - k) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k _ => ?_
  show coeff k (bR κ s) * coeff (N - k) (bR 1 s') = κ ^ k * Ring.choose s k * Ring.choose s' (N - k)
  rw [coeff_bR, coeff_bR, one_pow, one_mul]

theorem fact_coeff_bR_mul (κ s s' : ℤ_[7]) (N : ℕ) :
    (N.factorial : ℤ_[7]) * coeff N (bR κ s * bR 1 s') =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℤ_[7]) * κ ^ k *
        ((∏ i ∈ Finset.range k, (s - i)) * ∏ i ∈ Finset.range (N - k), (s' - i)) := by
  rw [coeff_bR_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← fact_mul_choose, ← fact_mul_choose]
  have e : (N.factorial : ℤ_[7]) =
      (N.choose k : ℤ_[7]) * (k.factorial : ℤ_[7]) * ((N - k).factorial : ℤ_[7]) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hkN]
  rw [e]
  ring

/-- The image in `ℂ₇` of a falling factorial. -/
theorem ιC_prod_sub (s : ℤ_[7]) (k : ℕ) :
    ιC (∏ i ∈ Finset.range k, (s - i)) = fP (ιC s) k := by
  rw [map_prod, fP]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_sub, map_natCast]

/-- **`(n+1)! rₙ` in `ℂ₇`.** -/
theorem fact_coeff_Phi (ω e1 e2 e3 e4 : ℤ_[7]) (n : ℕ) :
    ((n + 1).factorial : C7) * ιC (coeff (n + 1) (Phi ω e1 e2 e3 e4)) =
      (1 + ιC ω) * fSum (-ιC ω) (ιC (-e3)) (ιC (-e4)) (n + 1) (n + 1 + 1) -
        ιC ω * fSum (-ιC ω) (ιC (e1 - e3)) (ιC (e2 - e4)) (n + 1) (n + 1 + 1) := by
  have key : ∀ s s' : ℤ_[7], ((n + 1).factorial : C7) * ιC (coeff (n + 1) (bR (-ω) s * bR 1 s')) =
      fSum (-ιC ω) (ιC s) (ιC s') (n + 1) (n + 1 + 1) := by
    intro s s'
    have h := congrArg ιC (fact_coeff_bR_mul (-ω) s s' (n + 1))
    rw [map_mul ιC, map_natCast] at h
    rw [h, map_sum, fSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul ιC, map_mul ιC, map_mul ιC, map_pow, map_neg, map_natCast, ιC_prod_sub,
      ιC_prod_sub]
  rw [coeff_Phi_succ, map_sub ιC, map_mul ιC, map_mul ιC, map_add ιC, map_one ιC]
  have k1 := key (-e3) (-e4)
  have k2 := key (e1 - e3) (e2 - e4)
  linear_combination (1 + ιC ω) * k1 - ιC ω * k2

/-! ## The jets of the coefficients -/

section Coeffs

variable {w aa ab ad : C7} {ε : ℝ} (C : JCtx w aa ab ad ε)

include C in
/-- **The coefficients to first order.** If the four binomial exponents are within `ε²` of the
values of `js1 … js4` and the chart parameter `ω'` is the value of `W`, then `(n+1)! rₙ` is within
`ε²` of the value of `jR W (n + 1)`. -/
theorem near_jR {W : QW} (hW : W.ok) {ω' : ℤ_[7]} (hWω : W.ev w = ιC ω')
    {e1 e2 e3 e4 : ℤ_[7]} (h1 : ‖ιC (-e3) - js1.ev w aa ab ad‖ ≤ ε ^ 2)
    (h2 : ‖ιC (-e4) - js2.ev w aa ab ad‖ ≤ ε ^ 2)
    (h3 : ‖ιC (e1 - e3) - js3.ev w aa ab ad‖ ≤ ε ^ 2)
    (h4 : ‖ιC (e2 - e4) - js4.ev w aa ab ad‖ ≤ ε ^ 2)
    (o1 : js1.ok) (o2 : js2.ok) (o3 : js3.ok) (o4 : js4.ok) (n : ℕ) :
    (jR W (n + 1)).ok ∧
      ‖((n + 1).factorial : C7) * ιC (coeff (n + 1) (Phi ω' e1 e2 e3 e4)) -
        (jR W (n + 1)).ev w aa ab ad‖ ≤ ε ^ 2 := by
  have hκ : W.neg.ev w = -ιC ω' := by rw [QW.ev_neg, hWω]
  have nZ : ∀ t : ℤ_[7], ‖ιC t‖ ≤ 1 := fun t => by
    rw [norm_ιC]
    exact PadicInt.norm_le_one t
  obtain ⟨okS1, hS1⟩ := near_jSum C hW hκ (nZ _) (nZ _) o1 o2 h1 h2 (n + 1) (n + 1 + 1)
  obtain ⟨okS2, hS2⟩ := near_jSum C hW hκ (nZ _) (nZ _) o3 o4 h3 h4 (n + 1) (n + 1 + 1)
  have hW1 : ((QW.ofQ 1).add W).ok := QW.ok_add (QW.ok_ofQ okQ_one) hW
  have hW1v : ((QW.ofQ 1).add W).ev w = 1 + ιC ω' := by
    rw [QW.ev_add, QW.ev_ofQ, Rat.cast_one, hWω]
  refine ⟨Jet.ok_sub (Jet.ok_scal hW1 okS1) (Jet.ok_scal hW okS2), ?_⟩
  rw [fact_coeff_Phi]
  have a1 := near_scal C hW1 hS1
  have a2 := near_scal C hW hS2
  rw [hW1v] at a1
  rw [hWω] at a2
  exact near_sub a1 a2

end Coeffs

end NahmDR.R2
