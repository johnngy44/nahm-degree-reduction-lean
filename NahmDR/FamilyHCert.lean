import NahmDR.FamilyHTab

/-!
# Family H: the meaning of the residue tables

Row E1a.H of Table 6 (Section 7 of "A complete classification of modular Nahm sums of rank two",
arXiv:2611.12868). The tables of `FamilyHTab.lean` are Boolean computations; this file proves
what they mean for a monic `μ ∈ 𝔽₇[X]` (the reduction of the minimal polynomial).

* `dvd_gp_of_certOKH`: a checked certificate gives `μ ∣ gp` when `μ` divides the inputs and is
  coprime to `X`, `X + 1`, `X - 1`.
* `int_row`, `caseI_row`: the rows of the two tables.
* `not_sq_dvd_dN`: no square of a nonconstant polynomial divides `D̄_N` (`sep_tab`).
* `candOK_false`: if `μ` has degree `≥ 5`, divides `gp`, and has no cube factor, then `candOK gp`
  fails.
* `orbOK_sound`: if `μ` has degree `≥ 5` and divides `gp`, then `orbOK` forces `μ = φψ²`.
-/

set_option linter.unusedSectionVars false

namespace NahmDR

namespace FamilyH

open Polynomial FPoly Residue7 QPoly QuintT

/-! ## Small polynomials -/

theorem toPoly_X_sub_one : toPoly [-1, 1] = X - 1 := by
  simp only [toPoly_cons, toPoly_nil, map_neg, map_one, mul_zero, add_zero, mul_one]
  ring

theorem toPoly_lin (x : ZMod 7) : toPoly [-x, 1] = X - C x := by
  simp only [toPoly_cons, toPoly_nil, map_neg, map_one, mul_zero, add_zero, mul_one]
  ring

theorem toPoly_one : toPoly ([1] : FP) = 1 := by
  simp only [toPoly_cons, toPoly_nil, map_one, mul_zero, add_zero]

theorem eval_toPoly (l : FP) (x : ZMod 7) : (toPoly l).eval x = fev7 l x := by
  induction l with
  | nil => simp [fev7]
  | cons a l ih =>
    simp only [toPoly_cons, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, ih, fev7]

/-! ## Certificates -/

/-- **A checked certificate.** -/
theorem dvd_gp_of_certOKH {μ : (ZMod 7)[X]} {Ps As : List FP} {g gp : FP} {a b c : ℕ}
    (hc : certOKH Ps As g gp a b c = true) (hP : ∀ P ∈ Ps, μ ∣ toPoly P)
    (hX : IsCoprime μ X) (hX1 : IsCoprime μ (X + 1)) (hXm : IsCoprime μ (X - 1)) :
    μ ∣ toPoly gp ∧ toPoly gp ≠ 0 := by
  simp only [certOKH, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  have hg : μ ∣ toPoly g := by
    rw [← toPoly_eq_of_feq h1]
    exact dvd_combo As Ps hP
  rw [← toPoly_eq_of_feq h2, toPoly_fmul, toPoly_fmul, toPoly_fmul, toPoly_fpow, toPoly_fpow,
    toPoly_fpow, toPoly_X, toPoly_X_add_one, toPoly_X_sub_one] at hg
  exact ⟨hXm.pow_right.dvd_of_dvd_mul_left (hX1.pow_right.dvd_of_dvd_mul_left
    (hX.pow_right.dvd_of_dvd_mul_left hg)), toPoly_ne_zero h3⟩

theorem intOK_sound {Ps : List FP} (h : intOK Ps = true) :
    ∃ (As : List FP) (g gp : FP) (a b c : ℕ), certOKH Ps As g gp a b c = true ∧
      gp.length ≤ 5 := by
  unfold intOK intOKk at h
  rw [Bool.and_eq_true] at h
  exact ⟨_, _, _, _, _, _, h.1, of_decide_eq_true h.2⟩

theorem caseIOK_sound {t b c : ZMod 7} {Ps : List FP} (h : caseIOK t b c Ps = true) :
    ∃ (As : List FP) (g gp : FP) (a b' c' : ℕ), certOKH Ps As g gp a b' c' = true ∧
      gp.length ≤ 7 ∧ (decide (gp.length ≤ 5) || candOK gp || orbOK t b c gp) = true := by
  unfold caseIOK caseIOKk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨_, _, _, _, _, _, h.1.1, of_decide_eq_true h.1.2, h.2⟩

/-! ## The rows of the tables -/

/-- **A row of the integral chart.** -/
theorem int_row (t b c : ZMod 7) (o : Option (ZMod 7)) (ho : o ∈ pencilIdx) :
    intOK [pencilL (topL t b c 1) (d3L t) o, redQ t b c Q2Hlit] = true := by
  have h := int_tab
  unfold intTab at h
  have h1 : (sevens.all fun b => sevens.all fun c =>
      intRow (redQ t b c Q2Hlit) (topL t b c 1) (d3L t)) = true :=
    List.all_eq_true.mp h t (mem_sevens t)
  have h2 : (sevens.all fun c => intRow (redQ t b c Q2Hlit) (topL t b c 1) (d3L t)) = true :=
    List.all_eq_true.mp h1 b (mem_sevens b)
  have h3 : intRow (redQ t b c Q2Hlit) (topL t b c 1) (d3L t) = true :=
    List.all_eq_true.mp h2 c (mem_sevens c)
  unfold intRow at h3
  exact List.all_eq_true.mp h3 o ho

/-- **A row of the shift-pole chart.** -/
theorem caseI_row (t b c : ZMod 7) (hbc : b ≠ 0 ∨ c ≠ 0) (o : Option (ZMod 7))
    (ho : o ∈ pencilIdx) :
    caseIOK t b c [pencilL (topL t b c 0) (d3L t) o, redQ t b c (topQ 3 Q2Hlit),
      redQ t b c (topQ 4 Q3Hlit)] = true := by
  have h := caseI_tab
  unfold caseITab at h
  have h1 : (sevens.all fun b => sevens.all fun c => decide (b = 0 ∧ c = 0) ||
      caseIRow (redQ t b c (topQ 3 Q2Hlit)) (redQ t b c (topQ 4 Q3Hlit)) t b c) = true :=
    List.all_eq_true.mp h t (mem_sevens t)
  have h2 : (sevens.all fun c => decide (b = 0 ∧ c = 0) ||
      caseIRow (redQ t b c (topQ 3 Q2Hlit)) (redQ t b c (topQ 4 Q3Hlit)) t b c) = true :=
    List.all_eq_true.mp h1 b (mem_sevens b)
  have h3 : (decide (b = 0 ∧ c = 0) ||
      caseIRow (redQ t b c (topQ 3 Q2Hlit)) (redQ t b c (topQ 4 Q3Hlit)) t b c) = true :=
    List.all_eq_true.mp h2 c (mem_sevens c)
  have hne : decide (b = 0 ∧ c = 0) = false := by
    rw [decide_eq_false_iff_not]
    rintro ⟨h0, h0'⟩
    rcases hbc with h' | h'
    · exact h' h0
    · exact h' h0'
  rw [hne, Bool.false_or] at h3
  unfold caseIRow at h3
  exact List.all_eq_true.mp h3 o ho

/-! ## `D̄_N` has no square factor -/

theorem derivative_dNL (t : ZMod 7) : derivative (toPoly (dNL t)) = toPoly (dNL' t) := by
  simp only [dNL, dNL', toPoly_cons, toPoly_nil, mul_zero, add_zero, derivative_add,
    derivative_C, derivative_mul, derivative_X, zero_add, one_mul, map_mul]
  rw [map_ofNat C 2]
  ring

/-- **No square factor.** -/
theorem not_sq_dvd_dN (t : ZMod 7) {p : (ZMod 7)[X]} (hp : 1 ≤ p.natDegree) :
    ¬ p ^ 2 ∣ toPoly (dNL t) := by
  intro h2
  have hd : p ∣ derivative (toPoly (dNL t)) := by
    have := pow_sub_one_dvd_derivative_of_pow_dvd h2
    simpa using this
  have h1 : p ∣ toPoly (dNL t) := (dvd_pow_self p two_ne_zero).trans h2
  rw [derivative_dNL] at hd
  have h := sep_tab t
  unfold sepOK at h
  have e := toPoly_eq_of_feq h
  rw [toPoly_fadd, toPoly_fmul, toPoly_fmul, toPoly_one] at e
  have hone : p ∣ (1 : (ZMod 7)[X]) := by
    rw [← e]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right hd _)
  have hle := Polynomial.natDegree_le_of_dvd hone one_ne_zero
  rw [natDegree_one] at hle
  omega

/-! ## Divisors of degree `≥ 5` of a polynomial of degree `≤ 6` -/

theorem dvd_cases {μ G : (ZMod 7)[X]} (hmon : μ.Monic) (h5 : 5 ≤ μ.natDegree) (hdvd : μ ∣ G)
    (hne : G ≠ 0) (h6 : G.natDegree ≤ 6) :
    (∃ c : ZMod 7, c ≠ 0 ∧ G = μ * C c) ∨
      (G.natDegree = 6 ∧ ∃ x c : ZMod 7, c ≠ 0 ∧ G = (X - C x) * (μ * C c)) := by
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hne hq
  have hdeg : G.natDegree = μ.natDegree + q.natDegree := by
    rw [hq, hmon.natDegree_mul' hq0]
  by_cases hq1 : q.natDegree = 0
  · left
    refine ⟨q.coeff 0, ?_, ?_⟩
    · intro h0
      apply hq0
      rw [eq_C_of_natDegree_eq_zero hq1, h0, C_0]
    · rw [hq, ← eq_C_of_natDegree_eq_zero hq1]
  · right
    have hq1' : q.natDegree = 1 := by omega
    refine ⟨by omega, ?_⟩
    have hdq : q.degree = 1 := by
      rw [degree_eq_natDegree hq0, hq1'] <;> rfl
    obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one hdq
    have hfac : (X - C x) * (q /ₘ (X - C x)) = q := mul_divByMonic_eq_iff_isRoot.mpr hx
    obtain ⟨q', hq'⟩ : ∃ q', q' = q /ₘ (X - C x) := ⟨_, rfl⟩
    rw [← hq'] at hfac
    have hq'0 : q' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hfac
      exact hq0 hfac.symm
    have hdeg' : q.natDegree = 1 + q'.natDegree := by
      rw [← hfac, natDegree_mul (X_sub_C_ne_zero x) hq'0, natDegree_X_sub_C]
    have hq'd : q'.natDegree = 0 := by omega
    refine ⟨x, q'.coeff 0, ?_, ?_⟩
    · intro h0
      apply hq'0
      rw [eq_C_of_natDegree_eq_zero hq'd, h0, C_0]
    · rw [hq, ← hfac, ← eq_C_of_natDegree_eq_zero hq'd]
      ring

/-! ## Cube factors -/

theorem cubeAt_sound {M p : FP} (h : cubeAt M p = true) :
    1 ≤ (toPoly p).natDegree ∧ toPoly p ^ 3 ∣ toPoly M := by
  unfold cubeAt at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hl := of_decide_eq_true h1
  have hc := of_decide_eq_true h2
  constructor
  · have hcoef : (toPoly p).coeff (p.length - 1) ≠ 0 := by
      rw [coeff_toPoly]
      exact hc
    have := le_natDegree_of_ne_zero hcoef
    omega
  · have e := toPoly_eq_of_feq h3
    rw [toPoly_fmul, toPoly_fpow] at e
    exact ⟨_, e.symm⟩

theorem cubeAny_sound {M : FP} (h : cubeAny M = true) :
    ∃ p : (ZMod 7)[X], 1 ≤ p.natDegree ∧ p ^ 3 ∣ toPoly M := by
  obtain ⟨w, -, hw⟩ := List.any_eq_true.mp h
  exact ⟨toPoly w, cubeAt_sound hw⟩

/-- **The candidates have cube factors.** -/
theorem candOK_false {μ : (ZMod 7)[X]} (hmon : μ.Monic) (h5 : 5 ≤ μ.natDegree) {gp : FP}
    (hdvd : μ ∣ toPoly gp) (hne : toPoly gp ≠ 0) (hlen : gp.length ≤ 7)
    (hcube : ∀ p : (ZMod 7)[X], 1 ≤ p.natDegree → ¬ p ^ 3 ∣ μ) (hc : candOK gp = true) :
    False := by
  have hunit : ∀ (c : ZMod 7), c ≠ 0 → ∀ N : FP, toPoly N = μ * C c → cubeAny N = true →
      False := by
    intro c hc0 N hN hN3
    obtain ⟨p, hp1, hp3⟩ := cubeAny_sound hN3
    apply hcube p hp1
    have e : μ = μ * C c * C c⁻¹ := by
      rw [mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, mul_one]
    rw [e, ← hN]
    exact dvd_mul_of_dvd_left hp3 _
  unfold candOK at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have h6 : (toPoly gp).natDegree ≤ 6 := by
    have := natDegree_toPoly_le gp
    omega
  rcases dvd_cases hmon h5 hdvd hne h6 with ⟨c, hc0, hG⟩ | ⟨hG6, x, c, hc0, hG⟩
  · exact hunit c hc0 gp hG hc1
  · have hlen7 : ¬ gp.length ≤ 6 := by
      have := natDegree_toPoly_le gp
      omega
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc2
    rcases hc2 with h | hall
    · exact hlen7 h
    have hx := List.all_eq_true.mp hall x (mem_sevens x)
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hx
    have hroot : fev7 gp x = 0 := by
      rw [← eval_toPoly, hG, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul]
    rcases hx with hx | ⟨hx1, hx2⟩
    · exact hx hroot
    · have e := toPoly_eq_of_feq hx1
      rw [toPoly_fmul, toPoly_lin, hG] at e
      exact hunit c hc0 _ (mul_left_cancel₀ (X_sub_C_ne_zero x) e) hx2

/-! ## The orbit classes -/

theorem orbTarget_length (n : ℕ) : (orbTarget n).length = 7 := by
  unfold orbTarget
  split <;> rfl

theorem orbTarget_coeff6 (n : ℕ) : (toPoly (orbTarget n)).coeff 6 = 1 := by
  rw [coeff_toPoly]
  unfold orbTarget
  split <;> rfl

theorem orbTarget_natDegree (n : ℕ) : (toPoly (orbTarget n)).natDegree = 6 := by
  apply le_antisymm
  · have h := natDegree_toPoly_le (orbTarget n)
    rw [orbTarget_length] at h
    omega
  · exact le_natDegree_of_ne_zero (by rw [orbTarget_coeff6]; exact one_ne_zero)

theorem orbIdx_cases {t b c : ZMod 7} (h : orbIdx t b c ≠ 0) :
    (orbIdx t b c = 1 ∧ t = 5 ∧ b = c ∧ c ≠ 0) ∨
      (orbIdx t b c = 2 ∧ t = 4 ∧ b = 3 * c ∧ c ≠ 0) := by
  unfold orbIdx at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact Or.inl ⟨rfl, h1⟩
  · exact Or.inr ⟨rfl, h2⟩
  · exact absurd rfl h

/-- **The orbit classes.** -/
theorem orbOK_sound {μ : (ZMod 7)[X]} (hmon : μ.Monic) (h5 : 5 ≤ μ.natDegree) {gp : FP}
    (hdvd : μ ∣ toPoly gp) (hne : toPoly gp ≠ 0) (hlen : gp.length ≤ 7) {t b c : ZMod 7}
    (h : orbOK t b c gp = true) :
    orbIdx t b c ≠ 0 ∧ μ = toPoly (orbTarget (orbIdx t b c)) := by
  unfold orbOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hidx, hroots⟩, hfeq⟩ := h
  refine ⟨of_decide_eq_true hidx, ?_⟩
  have h6 : (toPoly gp).natDegree ≤ 6 := by
    have := natDegree_toPoly_le gp
    omega
  rcases dvd_cases hmon h5 hdvd hne h6 with ⟨c', -, hG⟩ | ⟨-, x, c', -, hG⟩
  · have e := toPoly_eq_of_feq hfeq
    rw [toPoly_fsmul, hG] at e
    have e2 : toPoly (orbTarget (orbIdx t b c)) = C (finv (flead gp) * c') * μ := by
      rw [← e, C_mul]
      ring
    have hu : finv (flead gp) * c' ≠ 0 := by
      intro h0
      rw [h0, C_0, zero_mul] at e2
      have := orbTarget_natDegree (orbIdx t b c)
      rw [e2, natDegree_zero] at this
      omega
    have hd : μ.natDegree = 6 := by
      have := orbTarget_natDegree (orbIdx t b c)
      rw [e2, natDegree_C_mul hu] at this
      exact this
    have h1 := orbTarget_coeff6 (orbIdx t b c)
    rw [e2, coeff_C_mul] at h1
    have hm6 : μ.coeff 6 = 1 := by
      have := hmon.leadingCoeff
      rwa [Polynomial.leadingCoeff, hd] at this
    rw [hm6, mul_one] at h1
    rw [e2, h1, C_1, one_mul]
  · exfalso
    have hx : decide (fev7 gp x ≠ 0) = true := List.all_eq_true.mp hroots x (mem_sevens x)
    apply of_decide_eq_true hx
    rw [← eval_toPoly, hG, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul]

end FamilyH

end NahmDR
