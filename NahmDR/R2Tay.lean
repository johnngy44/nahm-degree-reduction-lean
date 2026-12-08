import NahmDR.R2Jet

/-!
# Row R2: the Taylor data at the cyclotomic point

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23: the
Taylor facts of Lemmas 23.2 and 23.3 in the coordinate `u = x/ξ - 1`, from the jets of `R2Jet`.

`MatData` collects a matrix `(a, b; b, d)` over `ℤ₇` with `a = 1/2 + αₐ`, `b = w + 1/2 + α_b`,
`d = 1/2 + α_d`, `‖αᵢ‖ ≤ ε ≤ 1/7`, and its binomial exponents `e₁ = 1/b`, …. Write `rₙ` for the
coefficients of `Φ/u` at the critical chart `w` and `r'ₙ` at the fold `-1 - w`, and
`ℓ₀ = αₐ - 2α_b + α_d`. Then (`taylor`):

* `‖r₀ - ℓ₀‖ ≤ ε²` and `‖rₙ - ℓₙ‖ ≤ ε²` for `n = 1, 2, 3`, with explicit `7`-integral linear forms;
* `‖r₄ - r₄*‖, ‖r₅ - r₅*‖ ≤ ε`, `‖r₆ - r₆* - ℓ₀/7‖ ≤ ε`, `‖r₇ - r₇*‖ ≤ 7ε`;
* `κ*`, the inverse of `r₄* + r₅* X + r₆* X² + r₇* X³` modulo `X⁴`, is integral;
* the critical linear forms `Lₖ = ∑ κ*_{k-j} ℓⱼ` satisfy `L₀ - L₁ + L₂ - L₃ = 5(αₐ + 2α_b + α_d)`
  and `L₁ = 90 αₐ + λ(αₐ + α_d) + μ α_b` with `λ, μ` integral;
* at the fold, `‖r'₀ + (αₐ + 2α_b + α_d)‖ ≤ ε²` and `‖r'₁ - 1‖ ≤ ε`.

All numbers are computed by the jet arithmetic and checked by `native_decide`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open PowerSeries NahmDR.Strassmann NahmDR.Branch7

noncomputable section

namespace NahmDR.R2

/-! ## Computed values -/

theorem js_ok : js1.ok ∧ js2.ok ∧ js3.ok ∧ js4.ok := by native_decide

theorem base_ok : jA.ok ∧ jB.ok ∧ jD.ok ∧ jBi.ok ∧ qW.ok ∧ qW2.ok := by native_decide

/-- `1/n!` times the linear part of `jR (n + 1)`. -/
def lj (n : ℕ) : Jet := Jet.scal (QW.ofQ (1 / ((n + 1).factorial : ℚ))) (jR qW (n + 1)).linPart

/-- The same at the fold. -/
def ljf (n : ℕ) : Jet := Jet.scal (QW.ofQ (1 / ((n + 1).factorial : ℚ))) (jR qW2 (n + 1)).linPart

/-- `rₙ(A*)`. -/
def rst (n : ℕ) : QW := (QW.ofQ (1 / ((n + 1).factorial : ℚ))).mul (jR qW (n + 1)).c

/-- The inverse series `κ*`. -/
def kst0 : QW := ⟨30, 60⟩

def kst1 : QW := ⟨120, 150⟩

def kst2 : QW := ⟨160, 140⟩

def kst3 : QW := ⟨175 / 2, 60⟩

/-- `ℓ₆ - ℓ₀/7`, which is integral. -/
def mu6 : Jet :=
  (lj 6).sub ⟨QW.ofQ 0, QW.ofQ (1 / 7), QW.ofQ (-2 / 7), QW.ofQ (1 / 7)⟩

/-- The linear parts of the critical quartic. -/
def Lj0 : Jet := Jet.scal kst0 (lj 0)

def Lj1 : Jet := (Jet.scal kst1 (lj 0)).add (Jet.scal kst0 (lj 1))

def Lj2 : Jet := ((Jet.scal kst2 (lj 0)).add (Jet.scal kst1 (lj 1))).add (Jet.scal kst0 (lj 2))

def Lj3 : Jet :=
  (((Jet.scal kst3 (lj 0)).add (Jet.scal kst2 (lj 1))).add (Jet.scal kst1 (lj 2))).add
    (Jet.scal kst0 (lj 3))

/-- The critical chart: `r₀, …, r₃` vanish at `A*`, and `r₀ = ℓ₀` to first order. -/
theorem crit_low : (jR qW (0 + 1)).c = QW.ofQ 0 ∧ (jR qW (1 + 1)).c = QW.ofQ 0 ∧
    (jR qW (2 + 1)).c = QW.ofQ 0 ∧ (jR qW (3 + 1)).c = QW.ofQ 0 ∧
    lj 0 = ⟨QW.ofQ 0, QW.ofQ 1, QW.ofQ (-2), QW.ofQ 1⟩ := by native_decide

/-- The fold: `r'₀ = -(αₐ + 2α_b + α_d)` to first order, `r'₁(A*) = 1`. -/
theorem fold_low : (jR qW2 (0 + 1)).c = QW.ofQ 0 ∧
    ljf 0 = ⟨QW.ofQ 0, QW.ofQ (-1), QW.ofQ (-2), QW.ofQ (-1)⟩ ∧
    (jR qW2 (1 + 1)).c = QW.ofQ 2 := by native_decide

/-- `κ*` inverts `r₄* + r₅* X + r₆* X² + r₇* X³` modulo `X⁴`. -/
theorem kst_rel : (rst 4).mul kst0 = QW.ofQ 1 ∧
    ((rst 4).mul kst1).add ((rst 5).mul kst0) = QW.ofQ 0 ∧
    (((rst 4).mul kst2).add ((rst 5).mul kst1)).add ((rst 6).mul kst0) = QW.ofQ 0 ∧
    ((((rst 4).mul kst3).add ((rst 5).mul kst2)).add ((rst 6).mul kst1)).add
      ((rst 7).mul kst0) = QW.ofQ 0 := by native_decide

theorem kst_ok : kst0.ok ∧ kst1.ok ∧ kst2.ok ∧ kst3.ok ∧
    (rst 4).ok ∧ (rst 5).ok ∧ (rst 6).ok ∧ (rst 7).ok := by native_decide

theorem lj_ok : (lj 0).ok ∧ (lj 1).ok ∧ (lj 2).ok ∧ (lj 3).ok ∧ mu6.ok ∧ mu6.c = QW.ofQ 0 := by
  native_decide

theorem lj_c : (lj 1).c = QW.ofQ 0 ∧ (lj 2).c = QW.ofQ 0 ∧ (lj 3).c = QW.ofQ 0 := by
  native_decide

/-- The norm identity and the shape of `L₁`. -/
theorem Lj_facts : (Lj0.sub Lj1).add (Lj2.sub Lj3) = ⟨QW.ofQ 0, QW.ofQ 5, QW.ofQ 10, QW.ofQ 5⟩ ∧
    Lj1.c = QW.ofQ 0 ∧ Lj1.la = Lj1.ld.add (QW.ofQ 90) ∧ Lj1.lb.ok ∧ Lj1.ld.ok := by
  native_decide

/-! ## Norms of factorials -/

theorem norm_natC_one {N : ℕ} (h : Nat.Coprime 7 N) : ‖(N : C7)‖ = 1 := C7.norm_natCast_eq_one h

theorem norm_fact_small {n : ℕ} (hn : n ≤ 5) : ‖(((n + 1).factorial : ℕ) : C7)‖ = 1 := by
  refine C7.norm_natCast_eq_one ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr fun h => ?_)
  have := (Nat.Prime.dvd_factorial (by norm_num)).mp h
  omega

/-- `‖7!‖ = ‖8!‖ = 1/7`. -/
theorem norm_fact_seven : ‖(((6 + 1).factorial : ℕ) : C7)‖ = 7⁻¹ := by
  have e : (((6 + 1).factorial : ℕ) : C7) = 7 * (720 : ℕ) := by
    rw [show Nat.factorial (6 + 1) = 7 * 720 from rfl, Nat.cast_mul, Nat.cast_ofNat]
  rw [e, norm_mul, Gauss7.C7.norm_seven, norm_natC_one (by decide), mul_one]

theorem norm_fact_eight : ‖(((7 + 1).factorial : ℕ) : C7)‖ = 7⁻¹ := by
  have e : (((7 + 1).factorial : ℕ) : C7) = 7 * (5760 : ℕ) := by
    rw [show Nat.factorial (7 + 1) = 7 * 5760 from rfl, Nat.cast_mul, Nat.cast_ofNat]
  rw [e, norm_mul, Gauss7.C7.norm_seven, norm_natC_one (by decide), mul_one]

/-! ## The matrix data -/

/-- A matrix of the normalized residue class `(4, 6, 4)`, as deviations from `A*`. -/
structure MatData (ω a b d e1 e2 e3 e4 : ℤ_[7]) (aa ab ad : C7) (ε : ℝ) : Prop where
  hω : ω ^ 2 + ω + 1 = 0
  ha : ιC a = 1 / 2 + aa
  hb : ιC b = 1 / 2 + ιC ω + ab
  hd : ιC d = 1 / 2 + ad
  r1 : b * e1 = 1
  r2 : b * e2 = -a
  r3 : b * e3 = d
  r4 : b * e4 = b ^ 2 - a * d
  hε0 : 0 ≤ ε
  hε7 : ε ≤ 7⁻¹
  haa : ‖aa‖ ≤ ε
  hab : ‖ab‖ ≤ ε
  had : ‖ad‖ ≤ ε

/-- The coefficients `rₙ = [uⁿ](Φ/u)` in `ℂ₇`. -/
noncomputable def rC (ω e1 e2 e3 e4 : ℤ_[7]) (n : ℕ) : C7 := ιC (coeff n (Rser ω e1 e2 e3 e4))

theorem norm_rC_le (ω e1 e2 e3 e4 : ℤ_[7]) (n : ℕ) : ‖rC ω e1 e2 e3 e4 n‖ ≤ 1 := by
  rw [rC, norm_ιC]
  exact PadicInt.norm_le_one _

namespace MatData

variable {ω a b d e1 e2 e3 e4 : ℤ_[7]} {aa ab ad : C7} {ε : ℝ}
  (M : MatData ω a b d e1 e2 e3 e4 aa ab ad ε)

include M in
theorem ctx : JCtx (ιC ω) aa ab ad ε :=
  ⟨w_rel M.hω, (norm_w M.hω).le, M.hε0, M.hε7.trans (by norm_num), M.haa, M.hab, M.had⟩

include M in
theorem hε1 : ε ≤ 1 := M.hε7.trans (by norm_num)

include M in
/-- The four binomial exponents are within `ε²` of their jets. -/
theorem exps : ‖ιC (-e3) - js1.ev (ιC ω) aa ab ad‖ ≤ ε ^ 2 ∧
    ‖ιC (-e4) - js2.ev (ιC ω) aa ab ad‖ ≤ ε ^ 2 ∧
    ‖ιC (e1 - e3) - js3.ev (ιC ω) aa ab ad‖ ≤ ε ^ 2 ∧
    ‖ιC (e2 - e4) - js4.ev (ιC ω) aa ab ad‖ ≤ ε ^ 2 := by
  have C := M.ctx
  obtain ⟨okA, okB, okD, okBi, -, -⟩ := base_ok
  have nZ : ∀ t : ℤ_[7], ‖ιC t‖ ≤ 1 := fun t => by
    rw [norm_ιC]
    exact PadicInt.norm_le_one t
  have hB1 : ιC b * ιC e1 = 1 := by rw [← map_mul, M.r1, map_one]
  have hB2 : ιC b * ιC e2 = -ιC a := by rw [← map_mul, M.r2, map_neg]
  have hB3 : ιC b * ιC e3 = ιC d := by rw [← map_mul, M.r3]
  have hB4 : ιC b * ιC e4 = ιC b ^ 2 - ιC a * ιC d := by
    rw [← map_mul, M.r4, map_sub, map_pow, map_mul]
  have hB0 : ιC b ≠ 0 := fun h => by
    rw [h, zero_mul] at hB1
    exact zero_ne_one hB1
  have e3' : ιC e3 = ιC d * ιC e1 :=
    mul_left_cancel₀ hB0 (by linear_combination hB3 - ιC d * hB1)
  have e2' : ιC e2 = -(ιC a * ιC e1) :=
    mul_left_cancel₀ hB0 (by linear_combination hB2 + ιC a * hB1)
  have e4' : ιC e4 = ιC b - ιC a * (ιC d * ιC e1) :=
    mul_left_cancel₀ hB0 (by linear_combination hB4 + ιC a * ιC d * hB1)
  -- the values of the base jets
  have vA : ιC a = jA.ev (ιC ω) aa ab ad := by
    rw [M.ha]
    simp only [jA, Jet.ev, Jet.lin, QW.ev, QW.ofQ, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_zero]
    ring
  have vB : ιC b = jB.ev (ιC ω) aa ab ad := by
    rw [M.hb]
    simp only [jB, Jet.ev, Jet.lin, QW.ev, QW.ofQ, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_zero]
    ring
  have vD : ιC d = jD.ev (ιC ω) aa ab ad := by
    rw [M.hd]
    simp only [jD, Jet.ev, Jet.lin, QW.ev, QW.ofQ, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_zero]
    ring
  -- `1/b`
  have hBE : (1 / 2 + ιC ω + ab) * ιC e1 = 1 := by
    rw [← M.hb]
    exact hB1
  have eBi : ιC e1 - jBi.ev (ιC ω) aa ab ad = -(4 / 3) * ab ^ 2 * ιC e1 := by
    simp only [jBi, Jet.ev, Jet.lin, QW.ev, QW.ofQ, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_zero, Rat.cast_neg]
    linear_combination ((-2 / 3 - 4 / 3 * ιC ω) - (-2 / 3 - 4 / 3 * ιC ω) ^ 2 * ab) * hBE +
      (-(4 / 3) * ιC e1 * ((-2 / 3 - 4 / 3 * ιC ω) * ab - 1) - 16 / 9 * ab +
        16 / 9 * ab ^ 2 * ιC e1) * w_rel M.hω
  have nBi : ‖ιC e1 - jBi.ev (ιC ω) aa ab ad‖ ≤ ε ^ 2 := by
    rw [eBi, norm_mul, norm_mul, norm_neg, norm_div, norm_four_C7, norm_three_C7, norm_pow]
    have h1 : ‖ab‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) M.hab 2
    calc 1 / 1 * ‖ab‖ ^ 2 * ‖ιC e1‖ = ‖ab‖ ^ 2 * ‖ιC e1‖ := by ring
      _ ≤ ε ^ 2 * 1 := mul_le_mul h1 (nZ e1) (norm_nonneg _) (sq_nonneg ε)
      _ = ε ^ 2 := mul_one _
  have nA := near_exact (ε := ε) vA
  have nB := near_exact (ε := ε) vB
  have nD := near_exact (ε := ε) vD
  have hDE : ‖ιC d * ιC e1‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ (nZ d) (norm_nonneg _) (nZ e1)
  have nDBi := near_mul C okD okBi (nZ e1) nD nBi
  have okDBi := Jet.ok_mul okD okBi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_neg, e3']
    exact near_neg nDBi
  · have e : ιC (-e4) = ιC a * (ιC d * ιC e1) - ιC b := by
      rw [map_neg, e4']
      ring
    rw [e]
    exact near_sub (near_mul C okA okDBi hDE nA nDBi) nB
  · rw [map_sub, e3']
    exact near_sub nBi nDBi
  · have e : ιC (e2 - e4) = -(ιC a * ιC e1) - ιC b + ιC a * (ιC d * ιC e1) := by
      rw [map_sub, e2', e4']
      ring
    rw [e]
    exact near_add (near_sub (near_neg (near_mul C okA okBi (nZ e1) nA nBi)) nB)
      (near_mul C okA okDBi hDE nA nDBi)

include M in
/-- The critical coefficients to first order. -/
theorem crit (n : ℕ) : (jR qW (n + 1)).ok ∧
    ‖((n + 1).factorial : C7) * rC ω e1 e2 e3 e4 n - (jR qW (n + 1)).ev (ιC ω) aa ab ad‖ ≤
      ε ^ 2 := by
  obtain ⟨n1, n2, n3, n4⟩ := M.exps
  obtain ⟨o1, o2, o3, o4⟩ := js_ok
  have hW : qW.ev (ιC ω) = ιC ω := by
    simp only [qW, QW.ev, Rat.cast_zero, Rat.cast_one, zero_add, one_mul]
  rw [rC, coeff_Rser]
  exact near_jR M.ctx base_ok.2.2.2.2.1 hW n1 n2 n3 n4 o1 o2 o3 o4 n

include M in
/-- The fold coefficients to first order. -/
theorem fold (n : ℕ) : (jR qW2 (n + 1)).ok ∧
    ‖((n + 1).factorial : C7) * rC (-1 - ω) e1 e2 e3 e4 n -
      (jR qW2 (n + 1)).ev (ιC ω) aa ab ad‖ ≤ ε ^ 2 := by
  obtain ⟨n1, n2, n3, n4⟩ := M.exps
  obtain ⟨o1, o2, o3, o4⟩ := js_ok
  have hW : qW2.ev (ιC ω) = ιC (-1 - ω) := by
    simp only [qW2, QW.ev, Rat.cast_neg, Rat.cast_one, map_sub, map_neg, map_one]
    ring
  rw [rC, coeff_Rser]
  exact near_jR M.ctx base_ok.2.2.2.2.2 hW n1 n2 n3 n4 o1 o2 o3 o4 n

end MatData

/-! ## Dividing by `n!` -/

section Div

variable {w aa ab ad : C7}

/-- `r - (1/m) J = m⁻¹ (m r - J)`. -/
theorem sub_scal_inv (hw : w ^ 2 + w + 1 = 0) (r : C7) (J : Jet) {m : ℕ} (hm : m ≠ 0) :
    r - (Jet.scal (QW.ofQ (1 / (m : ℚ))) J).ev w aa ab ad =
      ((m : C7))⁻¹ * ((m : C7) * r - J.ev w aa ab ad) := by
  have hm' : (m : C7) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [Jet.ev_scal w aa ab ad hw, QW.ev_ofQ, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div,
    mul_sub, ← mul_assoc, inv_mul_cancel₀ hm', one_mul]

/-- `r - (1/m) c = m⁻¹ (m r - J) + m⁻¹ (linear part of J)`. -/
theorem sub_const_inv (hw : w ^ 2 + w + 1 = 0) (r : C7) (J : Jet) {m : ℕ} (hm : m ≠ 0) :
    r - ((QW.ofQ (1 / (m : ℚ))).mul J.c).ev w =
      ((m : C7))⁻¹ * ((m : C7) * r - J.ev w aa ab ad) + ((m : C7))⁻¹ * J.lin w aa ab ad := by
  have hm' : (m : C7) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hi : ((m : C7))⁻¹ * (m : C7) = 1 := inv_mul_cancel₀ hm'
  rw [QW.ev_mul w hw, QW.ev_ofQ, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div,
    Jet.ev_eq]
  linear_combination (-r) * hi

/-- The value of the linear part of the scaled jet. -/
theorem ev_scal_linPart (hw : w ^ 2 + w + 1 = 0) (J : Jet) {m : ℕ} :
    (Jet.scal (QW.ofQ (1 / (m : ℚ))) J.linPart).ev w aa ab ad =
      ((m : C7))⁻¹ * J.lin w aa ab ad := by
  rw [Jet.ev_scal w aa ab ad hw, QW.ev_ofQ, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div,
    Jet.ev_linPart]

end Div

/-! ## The Taylor facts -/

/-- `7ε² ≤ ε` for `0 ≤ ε ≤ 1/7`. -/
theorem seven_sq_le {ε : ℝ} (h0 : 0 ≤ ε) (h7 : ε ≤ 7⁻¹) : 7 * ε ^ 2 ≤ ε := by
  have h1 : 7 * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h7 (by norm_num : (0 : ℝ) ≤ 7)
    rwa [mul_inv_cancel₀ (by norm_num : (7 : ℝ) ≠ 0)] at this
  calc 7 * ε ^ 2 = (7 * ε) * ε := by ring
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h1 h0
    _ = ε := one_mul ε

/-- The value of the correction jet `μ₆ = ℓ₆ - ℓ₀/7`. -/
theorem mu6_ev {w aa ab ad : C7} (hw : w ^ 2 + w + 1 = 0) :
    mu6.ev w aa ab ad = (((6 + 1).factorial : ℕ) : C7)⁻¹ * (jR qW (6 + 1)).lin w aa ab ad -
      (aa - 2 * ab + ad) / 7 := by
  have hlit : (⟨QW.ofQ 0, QW.ofQ (1 / 7), QW.ofQ (-2 / 7), QW.ofQ (1 / 7)⟩ : Jet).ev w aa ab ad =
      (aa - 2 * ab + ad) / 7 := by
    simp only [Jet.ev, Jet.lin, QW.ev, QW.ofQ, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_zero, Rat.cast_neg]
    ring
  rw [mu6, Jet.ev_sub, lj, ev_scal_linPart hw, hlit]

namespace MatData

variable {ω a b d e1 e2 e3 e4 : ℤ_[7]} {aa ab ad : C7} {ε : ℝ}
  (M : MatData ω a b d e1 e2 e3 e4 aa ab ad ε)

include M in
/-- `rₙ` against its linear form, when `rₙ(A*) = 0` and `(n+1)!` is a unit. -/
theorem tay_lin {n : ℕ} (hn : n ≤ 5) (hc : (jR qW (n + 1)).c = QW.ofQ 0) :
    ‖rC ω e1 e2 e3 e4 n - (lj n).ev (ιC ω) aa ab ad‖ ≤ ε ^ 2 := by
  obtain ⟨-, h⟩ := M.crit n
  have hw := w_rel M.hω
  have e : (lj n).ev (ιC ω) aa ab ad = (((n + 1).factorial : ℕ) : C7)⁻¹ *
      (jR qW (n + 1)).ev (ιC ω) aa ab ad := by
    rw [lj, ev_scal_linPart hw, Jet.ev_eq, hc, QW.ev_ofQ, Rat.cast_zero, zero_add]
  have hm' : (((n + 1).factorial : ℕ) : C7) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have eq2 : rC ω e1 e2 e3 e4 n - (lj n).ev (ιC ω) aa ab ad = (((n + 1).factorial : ℕ) : C7)⁻¹ *
      ((((n + 1).factorial : ℕ) : C7) * rC ω e1 e2 e3 e4 n - (jR qW (n + 1)).ev (ιC ω) aa ab ad) := by
    rw [e, mul_sub, ← mul_assoc, inv_mul_cancel₀ hm', one_mul]
  rw [eq2, norm_mul, norm_inv, norm_fact_small hn, inv_one, one_mul]
  exact h

include M in
/-- `‖rₙ - rₙ*‖ ≤ ε` when `(n+1)!` is a unit. -/
theorem tay_const {n : ℕ} (hn : n ≤ 5) :
    ‖rC ω e1 e2 e3 e4 n - (rst n).ev (ιC ω)‖ ≤ ε := by
  obtain ⟨hok, h⟩ := M.crit n
  have hw := w_rel M.hω
  have e := sub_const_inv (aa := aa) (ab := ab) (ad := ad) hw (rC ω e1 e2 e3 e4 n) (jR qW (n + 1))
    (Nat.factorial_ne_zero (n + 1))
  rw [rst, e]
  refine nle_add2 ?_ ?_
  · rw [norm_mul, norm_inv, norm_fact_small hn, inv_one, one_mul]
    exact h.trans (by nlinarith [M.hε0, M.hε1])
  · rw [norm_mul, norm_inv, norm_fact_small hn, inv_one, one_mul]
    exact Jet.norm_lin_le M.ctx hok

include M in
/-- `‖rₙ - rₙ* - ℓ₀/7‖ ≤ ε` from a unit-free correction jet `μ` with `μ(A*) = 0`, when
`‖(n+1)!‖ = 1/7`. -/
theorem tay_mu {n : ℕ} (hF : ‖(((n + 1).factorial : ℕ) : C7)‖ = 7⁻¹) {μ : Jet}
    (hμc : μ.c = QW.ofQ 0) (hμ : μ.ok)
    (hμv : μ.ev (ιC ω) aa ab ad = (((n + 1).factorial : ℕ) : C7)⁻¹ *
      (jR qW (n + 1)).lin (ιC ω) aa ab ad - (aa - 2 * ab + ad) / 7) :
    ‖rC ω e1 e2 e3 e4 n - (rst n).ev (ιC ω) - (aa - 2 * ab + ad) / 7‖ ≤ ε := by
  obtain ⟨-, h⟩ := M.crit n
  have hw := w_rel M.hω
  have e := sub_const_inv (aa := aa) (ab := ab) (ad := ad) hw (rC ω e1 e2 e3 e4 n) (jR qW (n + 1))
    (Nat.factorial_ne_zero (n + 1))
  have hmu1 : ‖μ.ev (ιC ω) aa ab ad‖ ≤ ε := by
    rw [Jet.ev_eq, hμc, QW.ev_ofQ, Rat.cast_zero, zero_add]
    exact Jet.norm_lin_le M.ctx hμ
  have eq2 : rC ω e1 e2 e3 e4 n - (rst n).ev (ιC ω) - (aa - 2 * ab + ad) / 7 =
      (((n + 1).factorial : ℕ) : C7)⁻¹ * ((((n + 1).factorial : ℕ) : C7) * rC ω e1 e2 e3 e4 n -
        (jR qW (n + 1)).ev (ιC ω) aa ab ad) + μ.ev (ιC ω) aa ab ad := by
    rw [hμv, rst, e, add_sub_assoc]
  rw [eq2]
  refine nle_add2 ?_ hmu1
  rw [norm_mul, norm_inv, hF, inv_inv]
  calc 7 * ‖(((n + 1).factorial : ℕ) : C7) * rC ω e1 e2 e3 e4 n -
        (jR qW (n + 1)).ev (ιC ω) aa ab ad‖ ≤ 7 * ε ^ 2 :=
        mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ ε := seven_sq_le M.hε0 M.hε7

include M in
/-- `‖r₆ - r₆* - ℓ₀/7‖ ≤ ε`. -/
theorem tay_six : ‖rC ω e1 e2 e3 e4 6 - (rst 6).ev (ιC ω) - (aa - 2 * ab + ad) / 7‖ ≤ ε :=
  M.tay_mu norm_fact_seven lj_ok.2.2.2.2.2 lj_ok.2.2.2.2.1 (mu6_ev (w_rel M.hω))

include M in
/-- `‖r₇ - r₇*‖ ≤ 7ε`. -/
theorem tay_seven : ‖rC ω e1 e2 e3 e4 7 - (rst 7).ev (ιC ω)‖ ≤ 7 * ε := by
  obtain ⟨hok, h⟩ := M.crit 7
  have hw := w_rel M.hω
  have e := sub_const_inv (aa := aa) (ab := ab) (ad := ad) hw (rC ω e1 e2 e3 e4 7) (jR qW (7 + 1))
    (Nat.factorial_ne_zero (7 + 1))
  rw [rst, e]
  refine nle_add2 ?_ ?_
  · rw [norm_mul, norm_inv, norm_fact_eight, inv_inv]
    nlinarith [M.hε0, M.hε1]
  · rw [norm_mul, norm_inv, norm_fact_eight, inv_inv]
    have := Jet.norm_lin_le M.ctx hok
    linarith

include M in
/-- `‖r₀ - ℓ₀‖ ≤ ε²` with `ℓ₀ = αₐ - 2α_b + α_d`. -/
theorem tay_zero : ‖rC ω e1 e2 e3 e4 0 - (aa - 2 * ab + ad)‖ ≤ ε ^ 2 := by
  have h := M.tay_lin (n := 0) (by norm_num) crit_low.1
  have e : (lj 0).ev (ιC ω) aa ab ad = aa - 2 * ab + ad := by
    rw [crit_low.2.2.2.2]
    simp only [Jet.ev, Jet.lin, QW.ev, QW.ofQ, Rat.cast_zero, Rat.cast_one, Rat.cast_neg,
      Rat.cast_ofNat]
    ring
  rwa [e] at h

include M in
/-- The fold: `‖r'₀ + (αₐ + 2α_b + α_d)‖ ≤ ε²`. -/
theorem fold_zero : ‖rC (-1 - ω) e1 e2 e3 e4 0 + (aa + 2 * ab + ad)‖ ≤ ε ^ 2 := by
  obtain ⟨-, h⟩ := M.fold 0
  have hw := w_rel M.hω
  have e : (ljf 0).ev (ιC ω) aa ab ad = (((0 + 1).factorial : ℕ) : C7)⁻¹ *
      (jR qW2 (0 + 1)).ev (ιC ω) aa ab ad := by
    rw [ljf, ev_scal_linPart hw, Jet.ev_eq, fold_low.1, QW.ev_ofQ, Rat.cast_zero,
      zero_add ((jR qW2 (0 + 1)).lin (ιC ω) aa ab ad)]
  have e1' : (ljf 0).ev (ιC ω) aa ab ad = -(aa + 2 * ab + ad) := by
    rw [fold_low.2.1]
    simp only [Jet.ev, Jet.lin, QW.ev, QW.ofQ, Rat.cast_zero, Rat.cast_one, Rat.cast_neg,
      Rat.cast_ofNat]
    ring
  have f1 : (((0 + 1).factorial : ℕ) : C7) = 1 := by
    rw [show Nat.factorial (0 + 1) = 1 from rfl, Nat.cast_one]
  rw [f1, inv_one, one_mul] at e
  rw [f1, one_mul, ← e, e1'] at h
  rwa [sub_neg_eq_add] at h

include M in
/-- The fold: `‖r'₁ - 1‖ ≤ ε`. -/
theorem fold_one : ‖rC (-1 - ω) e1 e2 e3 e4 1 - 1‖ ≤ ε := by
  obtain ⟨hok, h⟩ := M.fold 1
  have hw := w_rel M.hω
  have f2 : (((1 + 1).factorial : ℕ) : C7) = 2 := by
    rw [show Nat.factorial (1 + 1) = 2 from rfl, Nat.cast_ofNat]
  have h2 : (2 : C7) ≠ 0 := two_ne_zero
  have hc : (jR qW2 (1 + 1)).c.ev (ιC ω) = 2 := by
    rw [fold_low.2.2, QW.ev_ofQ, Rat.cast_ofNat]
  have e : rC (-1 - ω) e1 e2 e3 e4 1 - 1 = (2 : C7)⁻¹ * (2 * rC (-1 - ω) e1 e2 e3 e4 1 -
      (jR qW2 (1 + 1)).ev (ιC ω) aa ab ad) + (2 : C7)⁻¹ * (jR qW2 (1 + 1)).lin (ιC ω) aa ab ad := by
    have hi : (2 : C7)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
    rw [Jet.ev_eq, hc]
    linear_combination (-(rC (-1 - ω) e1 e2 e3 e4 1 - 1)) * hi
  rw [f2] at h
  rw [e]
  refine nle_add2 ?_ ?_
  · rw [norm_mul, norm_inv, norm_two_C7, inv_one, one_mul]
    exact h.trans (by nlinarith [M.hε0, M.hε1])
  · rw [norm_mul, norm_inv, norm_two_C7, inv_one, one_mul]
    exact Jet.norm_lin_le M.ctx hok

end MatData

end NahmDR.R2
