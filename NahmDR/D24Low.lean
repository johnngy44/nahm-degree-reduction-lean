import NahmDR.D24Core
import NahmDR.D24Sig3Data
import NahmDR.D24Thin
import NahmDR.D24Glue

/-!
# Common components of low degree: the axis and the thin cases

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4. Let `G` be an irreducible common component of `f_r`, `σ₂` (and `σ₃`), `b ≠ 0`.

* `con0_chi_fr`, `con1_chi_fr`, `con0_chi_sigma2`, `con1_chi_sigma2`, `con1_chi_sigma3`: the
  values of `f_r`, `σ₂`, `σ₃` along the determinant conic; `conic_split`: the identities for
  factorizations `f_r = G L`, `σ₂ = G J` with `G` of degree `n` in `Y`.
* `axis_case`: `G` of degree `0` in `Y` does not pass through a point with `X > 0`.
* `thin_generic`: for `d ≠ 1` and `G` of degree `(2, 1)` or `(1, 2)` the parameters lie on one of
  the five loci.
-/

noncomputable section

namespace NahmDR.D24

open Polynomial

/-! ## The values along the conic -/

section Conic

variable (a b d B Cq r : ℚ)

theorem con0_chi_fr :
    con0 3 (chi a b d (fr a b d B Cq r)) = C (-5 / 24 * b ^ 3) * Qc a b d ^ 2 := by
  rw [fr_eq_eval, con0_chi_eval, eval_eq_of_eqOK conFr0_ok, eval_conR0]

theorem con1_chi_fr :
    con1 3 (chi a b d (fr a b d B Cq r)) =
      C (b ^ 3 / 8) * X * pc a b * Qc1 a b d -
        C (b ^ 3 / 24) * Qc a b d * QPoly.eval (wZ a b d B Cq r 35) j0K := by
  rw [fr_eq_eval, con1_chi_eval, eval_eq_of_eqOK conFr1_ok, eval_conR1]

theorem con0_chi_sigma2 :
    con0 4 (chi a b d (sigma2 a b d B Cq r)) =
      C (-5 / 21) * (C (7 * b / 10) * (pc a b * Qc1 a b d -
        QPoly.eval (wZ a b d B Cq r 35) eeK * Qc a b d)) ^ 2 +
      Qc a b d * (C (7 / 48 * b ^ 2) * pc a b ^ 2 * Qc2 b d +
        QPoly.eval (wZ a b d B Cq r 35) u1K * Qc a b d +
        QPoly.eval (wZ a b d B Cq r 35) u2K * Qc1 a b d) := by
  rw [sigma2_eq_eval, con0_chi_eval, eval_eq_of_eqOK conS0_ok, eval_conS0]

theorem con1_chi_sigma2 :
    con1 4 (chi a b d (sigma2 a b d B Cq r)) =
      -(C (1 / 8 * b ^ 2 * (d * (d - 1))) * X * pc a b ^ 3) +
        QPoly.eval (wZ a b d B Cq r 35) v1K * Qc a b d +
        QPoly.eval (wZ a b d B Cq r 35) v2K * Qc1 a b d +
        QPoly.eval (wZ a b d B Cq r 35) v3K * Qc2 b d := by
  rw [sigma2_eq_eval, con1_chi_eval, eval_eq_of_eqOK conS1_ok, eval_conS1]

/-- `σ₃` as an evaluation. -/
theorem sigma3_eq_eval : sigma3 a b d B Cq r = QPoly.eval (vXYr a b d B Cq r) sig3q := by
  have h0 : QPoly.eval (vXYr a b d B Cq r) c30Q = c30xy a b d B Cq :=
    eval_congr_usesOnly c30_uses fun _ hk => vXYr_slots a b d B Cq r hk
  have h1 : QPoly.eval (vXYr a b d B Cq r) c31Q = c31xy a b d B Cq :=
    eval_congr_usesOnly c31_uses fun _ hk => vXYr_slots a b d B Cq r hk
  have h2 : QPoly.eval (vXYr a b d B Cq r) c32Q = c32xy a b d B Cq :=
    eval_congr_usesOnly c32_uses fun _ hk => vXYr_slots a b d B Cq r hk
  have h3 : QPoly.eval (vXYr a b d B Cq r) Div14.Dq = Dxy a b d B Cq :=
    eval_congr_usesOnly Dq_uses fun _ hk => vXYr_slots a b d B Cq r hk
  have h29 : vXYr a b d B Cq r 29 = MvPolynomial.C r := by simp [vXYr]
  simp only [sig3q, QPoly.eval_add, QPoly.eval_mul, QPoly.eval_smul, QPoly.eval_pow,
    QPoly.eval_var, h0, h1, h2, h3, h29, sigma3, MvPolynomial.algebraMap_eq, map_mul, map_pow]
  ring

theorem eval_conT1 :
    QPoly.eval (wZ a b d B Cq r 35) conT1 =
      -(C (21 / 640 * b ^ 3) * X * pc a b ^ 4 * Qc2 b d ^ 2) +
        QPoly.eval (wZ a b d B Cq r 35) a3K * Qc a b d +
        QPoly.eval (wZ a b d B Cq r 35) b3K * Qc1 a b d := by
  refine Polynomial.funext fun x => ?_
  simp only [eval_eval_wZ, eval_add, eval_neg, eval_mul, eval_pow, eval_C, eval_X,
    eval_Qc_eq a b d B Cq r, eval_Qc1_eq a b d B Cq r, eval_Qc2_eq a b d B Cq r,
    eval_pc_eq a b d B Cq r]
  simp only [conT1, QPoly.eval_add, QPoly.eval_smul, QPoly.eval_mul, QPoly.eval_pow,
    QPoly.eval_var, npt_31, npt_35, Algebra.algebraMap_self_apply]
  ring

/-- **`σ₃` along the conic**: the term of order `1` is
`-(21/640) b³ κ p⁴ Q̂''² + A₃ Q̂ + B₃ Q̂'`. -/
theorem con1_chi_sigma3 :
    con1 6 (chi a b d (sigma3 a b d B Cq r)) =
      -(C (21 / 640 * b ^ 3) * X * pc a b ^ 4 * Qc2 b d ^ 2) +
        QPoly.eval (wZ a b d B Cq r 35) a3K * Qc a b d +
        QPoly.eval (wZ a b d B Cq r 35) b3K * Qc1 a b d := by
  rw [sigma3_eq_eval, con1_chi_eval, eval_eq_of_eqOK conS3_ok, eval_conT1]

/-- **`f_r = G L` and `σ₂ = G J` along the conic**, for `G` of degree at most `n` in `Y`. -/
theorem conic_split {G L J : MvPolynomial (Fin 2) ℚ} {n : ℕ} (hL : fr a b d B Cq r = G * L)
    (hJ : sigma2 a b d B Cq r = G * J) (hn : n ≤ 3) (hG : MvPolynomial.degreeOf 1 G ≤ n)
    (hLd : MvPolynomial.degreeOf 1 L ≤ 3 - n) (hJd : MvPolynomial.degreeOf 1 J ≤ 4 - n) :
    con0 n (chi a b d G) * con0 (3 - n) (chi a b d L) = C (-5 / 24 * b ^ 3) * Qc a b d ^ 2 ∧
    con1 n (chi a b d G) * con0 (3 - n) (chi a b d L) +
        con0 n (chi a b d G) * con1 (3 - n) (chi a b d L) =
      C (b ^ 3 / 8) * X * pc a b * Qc1 a b d -
        C (b ^ 3 / 24) * Qc a b d * QPoly.eval (wZ a b d B Cq r 35) j0K ∧
    con0 n (chi a b d G) * con0 (4 - n) (chi a b d J) =
      C (-5 / 21) * (C (7 * b / 10) * (pc a b * Qc1 a b d -
        QPoly.eval (wZ a b d B Cq r 35) eeK * Qc a b d)) ^ 2 +
      Qc a b d * (C (7 / 48 * b ^ 2) * pc a b ^ 2 * Qc2 b d +
        QPoly.eval (wZ a b d B Cq r 35) u1K * Qc a b d +
        QPoly.eval (wZ a b d B Cq r 35) u2K * Qc1 a b d) := by
  have hGd := (natDegree_chi_le a b d G).trans hG
  have hLd' := (natDegree_chi_le a b d L).trans hLd
  have hJd' := (natDegree_chi_le a b d J).trans hJd
  have hn3 : n + (3 - n) = 3 := by omega
  have hn4 : n + (4 - n) = 4 := by omega
  have eL : chi a b d (fr a b d B Cq r) = chi a b d G * chi a b d L := by
    rw [hL, map_mul]
  have eJ : chi a b d (sigma2 a b d B Cq r) = chi a b d G * chi a b d J := by
    rw [hJ, map_mul]
  have e0 := con0_mul (M := n) (N := 3 - n) hGd hLd'
  have e1 := con1_mul (M := n) (N := 3 - n) hGd hLd'
  have e2 := con0_mul (M := n) (N := 4 - n) hGd hJd'
  rw [hn3, ← eL] at e0 e1
  rw [hn4, ← eJ] at e2
  refine ⟨?_, ?_, ?_⟩
  · rw [← e0, con0_chi_fr]
  · rw [← e1, con1_chi_fr]
  · rw [← e2, con0_chi_sigma2]

end Conic

/-! ## A component of degree `0` in `Y` -/

/-- **The axis case.** For `b ≠ 0` an irreducible common component of `f_r`, `σ₂`, `σ₃` of
degree `0` in `Y` and at most `2` in `X` has no real zero with `X > 0`. -/
theorem axis_case {a b d B Cq r : ℚ} {G : MvPolynomial (Fin 2) ℚ} (ha : 0 < a)
    (hΔ : 0 < a * d - b ^ 2) (hb : b ≠ 0) (hG : Irreducible G)
    (hGf : G ∣ fr a b d B Cq r) (hG2 : G ∣ sigma2 a b d B Cq r)
    (hG3 : G ∣ sigma3 a b d B Cq r) (hw : MvPolynomial.degreeOf 0 G ≤ 2)
    (hh : MvPolynomial.degreeOf 1 G = 0) {x y : ℝ} (hx : 0 < x)
    (hGz : MvPolynomial.aeval ![x, y] G = 0) : False := by
  obtain ⟨g, hg, hgC, hgd, hroot⟩ := axis_chart (a := a) (d := d) hb hG hh
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  obtain ⟨κ, hκ, hk⟩ : ∃ κ : ℝ, (b : ℝ) * κ = -((a : ℝ) + x) ∧ aeval κ g = 0 :=
    ⟨-((a : ℝ) + x) / b, mul_div_cancel₀ _ hb', hroot x y hGz⟩
  -- `g` divides the conic values of every multiple of `G`
  have key : ∀ F : MvPolynomial (Fin 2) ℚ, G ∣ F → ∀ N : ℕ,
      g ∣ con0 N (chi a b d F) ∧ g ∣ con1 N (chi a b d F) := by
    intro F hF N
    have h : C g ∣ chi a b d F := by
      rw [← hgC]
      exact _root_.map_dvd (chi a b d) hF
    exact dvd_con_of_C_dvd h N
  have d0 := (key _ hGf 3).1
  have d1 := (key _ hGf 3).2
  have d2 := (key _ hG2 4).2
  have d3 := (key _ hG3 6).2
  rw [con0_chi_fr] at d0
  rw [con1_chi_fr] at d1
  rw [con1_chi_sigma2] at d2
  rw [con1_chi_sigma3] at d3
  -- `g` has the real root `κ`, where `κ ≠ 0` and `p(κ) ≠ 0`
  have hgX : ¬ g ∣ X := by
    rintro ⟨T, hT⟩
    have e := congrArg (aeval κ : ℚ[X] →ₐ[ℚ] ℝ) hT
    rw [aeval_X, map_mul, hk, zero_mul] at e
    rw [e, mul_zero] at hκ
    linarith
  have hgp : ¬ g ∣ pc a b := by
    rintro ⟨T, hT⟩
    have e := congrArg (aeval κ : ℚ[X] →ₐ[ℚ] ℝ) hT
    rw [map_mul, hk, zero_mul] at e
    simp only [pc, map_mul, map_add, map_sub, map_one, aeval_C, aeval_X, eq_ratCast] at e
    rw [hκ] at e
    nlinarith [mul_pos hx (add_pos hx one_pos)]
  obtain ⟨h0, h1, -, h3⟩ := axis_master (c0 := a * (a - 1)) (c1 := b * (2 * a - 1 + b))
    (c2 := b * (2 * d - 1 + b)) (c3 := d * (d - 1)) (β := b) hg (hgd.trans hw) hb hgX hgp
    d0 d1 d2 d3
  have hd0 : 0 < d := by nlinarith [sq_nonneg b]
  have ha1 : a = 1 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h ha.ne'
    · linarith
  have hd1 : d = 1 := by
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hd0.ne'
    · linarith
  have hb1 : b = -1 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hb
    · linarith
  rw [ha1, hd1, hb1] at hΔ
  norm_num at hΔ

/-! ## Components of degree `(2, 1)` and `(1, 2)` -/

section Thin

variable {a b d B Cq r : ℚ} {G : MvPolynomial (Fin 2) ℚ}

/-- Primitivity of the conic coefficients of a component of degree `1` in `Y`. -/
theorem prim_of_layout1 (hb : b ≠ 0) (hG : Irreducible G)
    (hh : MvPolynomial.degreeOf 1 G = 1) :
    (∀ q : ℚ[X], Irreducible q → ¬ Associated q X → q ^ 2 ∣ con0 1 (chi a b d G) →
      ¬ q ∣ con1 1 (chi a b d G)) ∧
      (X ^ 2 ∣ con0 1 (chi a b d G) → ¬ X ^ 2 ∣ con1 1 (chi a b d G)) := by
  obtain ⟨hcop, ec0, ec1⟩ := layout1_chart (a := a) (d := d) hb hG hh
  rw [ec0, ec1]
  exact prim_layout1 hcop

/-- Primitivity of the conic coefficients of a component of degree `1` in `X` and `2` in `Y`. -/
theorem prim_of_layout2 (hb : b ≠ 0) (hG : Irreducible G)
    (hw : MvPolynomial.degreeOf 0 G = 1) (hh : MvPolynomial.degreeOf 1 G = 2) :
    (∀ q : ℚ[X], Irreducible q → ¬ Associated q X → q ^ 2 ∣ con0 2 (chi a b d G) →
      ¬ q ∣ con1 2 (chi a b d G)) ∧
      (X ^ 2 ∣ con0 2 (chi a b d G) → ¬ X ^ 2 ∣ con1 2 (chi a b d G)) := by
  obtain ⟨h1, h2, h3, h4⟩ := layout2_chart (a := a) (d := d) hb hG hw hh
  exact prim_layout2 h1 h2 h3 h4

/-- The thin case from primitivity: `G` of degree `n` in `Y` and `3 - n` in `X`. -/
theorem thin_from_prim {n : ℕ} (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) (hb : b ≠ 0) (hd1 : d ≠ 1)
    (hG : Irreducible G) (hGf : G ∣ fr a b d B Cq r) (hG2 : G ∣ sigma2 a b d B Cq r)
    (hh : MvPolynomial.degreeOf 1 G = n) (hw : MvPolynomial.degreeOf 0 G + n = 3)
    (prim : (∀ q : ℚ[X], Irreducible q → ¬ Associated q X → q ^ 2 ∣ con0 n (chi a b d G) →
      ¬ q ∣ con1 n (chi a b d G)) ∧
      (X ^ 2 ∣ con0 n (chi a b d G) → ¬ X ^ 2 ∣ con1 n (chi a b d G))) :
    a = d ∨ (b = a ∧ d = a + 1) ∨ (b = d ∧ a = d + 1) ∨ (a = 1 ∧ b = -1) ∨ (d = 1 ∧ b = -1) := by
  have hd0 : 0 < d := by nlinarith [sq_nonneg b]
  obtain ⟨J, hJ⟩ := hG2
  obtain ⟨L, hL⟩ := hGf
  have hf0 : fr a b d B Cq r ≠ 0 := fr_ne_zero ha hΔ (fun h => hb h.1)
  have hG0 : G ≠ 0 := hG.ne_zero
  have hL0 : L ≠ 0 := by
    rintro rfl
    exact hf0 (by rw [hL, mul_zero])
  have dL0 : MvPolynomial.degreeOf 0 L ≤ 3 - MvPolynomial.degreeOf 0 G := by
    have e := degreeOf_zero_mul' hG0 hL0
    rw [← hL] at e
    have := (deg_fr a b d B Cq r).1
    omega
  have dL1 : MvPolynomial.degreeOf 1 L ≤ 3 - n := by
    have e := degreeOf_one_mul hG0 hL0
    rw [← hL] at e
    have := (deg_fr a b d B Cq r).2
    omega
  have dJ1 : MvPolynomial.degreeOf 1 J ≤ 4 - n := by
    by_cases hJ0 : J = 0
    · rw [hJ0, MvPolynomial.degreeOf_zero]
      exact Nat.zero_le _
    · have e1 := degreeOf_one_mul hG0 hJ0
      rw [← hJ] at e1
      have := (deg_sigma2 a b d B Cq r).2
      omega
  obtain ⟨P1, P2, P3⟩ := conic_split a b d B Cq r hL hJ (by omega) hh.le dL1 dJ1
  have hg0 : (con0 n (chi a b d G)).natDegree ≤ 3 :=
    (natDegree_con0_chi_le a b d n G).trans (by omega)
  have hl0 : (con0 (3 - n) (chi a b d L)).natDegree ≤ 3 :=
    (natDegree_con0_chi_le a b d (3 - n) L).trans (by omega)
  have hc3 : d * (d - 1) ≠ 0 := mul_ne_zero hd0.ne' (sub_ne_zero.mpr hd1)
  have hpd : (pc a b).natDegree ≤ 2 := by
    unfold pc
    compute_degree
  obtain ⟨k3, hk3⟩ : ∃ k3 : ℚ, b * k3 = 2 - a :=
    ⟨b⁻¹ * (2 - a), by rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]⟩
  have hp0 : pc a b ≠ 0 := by
    intro h0
    have h := congrArg (eval k3) h0
    simp only [pc, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one, eval_zero] at h
    have e : a + b * k3 = 2 := by linear_combination hk3
    rw [e] at h
    norm_num at h
  have hpe0 : (pc a b).eval 0 = a * (a - 1) := by
    simp only [pc, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one]
    ring
  have hJ0 : (QPoly.eval (wZ a b d B Cq r 35) j0K).eval 0 = 15 * (a * (a - 1)) := by
    rw [eval_eval_wZ]
    simp only [j0K, c0K, QPoly.eval_add, QPoly.eval_mul, QPoly.eval_smul, QPoly.eval_sub,
      QPoly.eval_pow, QPoly.eval_var, QPoly.eval_const, npt_30, npt_31, npt_35,
      Algebra.algebraMap_self_apply]
    ring
  obtain ⟨k, hk, hk1, hpk⟩ := thin_master (c0 := a * (a - 1)) (c1 := b * (2 * a - 1 + b))
    (c2 := b * (2 * d - 1 + b)) (c3 := d * (d - 1)) (β := b) hg0 hl0 P1 P2 P3 hb hc3 hpd hp0
    hpe0 hJ0 prim.1 prim.2
  simp only [pc, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one] at hpk
  exact grid_repeated_root ha hΔ hb hd1 hk hk1 hpk

/-- **The thin case** for `d ≠ 1`: a common component of `f_r` and `σ₂` of degree `(2, 1)` or
`(1, 2)` exists only on the five parameter loci. -/
theorem thin_generic (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) (hb : b ≠ 0) (hd1 : d ≠ 1)
    (hG : Irreducible G) (hGf : G ∣ fr a b d B Cq r) (hG2 : G ∣ sigma2 a b d B Cq r)
    (hdeg : (MvPolynomial.degreeOf 0 G = 2 ∧ MvPolynomial.degreeOf 1 G = 1) ∨
      (MvPolynomial.degreeOf 0 G = 1 ∧ MvPolynomial.degreeOf 1 G = 2)) :
    a = d ∨ (b = a ∧ d = a + 1) ∨ (b = d ∧ a = d + 1) ∨ (a = 1 ∧ b = -1) ∨ (d = 1 ∧ b = -1) := by
  rcases hdeg with ⟨hw, hh⟩ | ⟨hw, hh⟩
  · exact thin_from_prim ha hΔ hb hd1 hG hGf hG2 hh (by omega) (prim_of_layout1 hb hG hh)
  · exact thin_from_prim ha hΔ hb hd1 hG hGf hG2 hh (by omega) (prim_of_layout2 hb hG hw hh)

end Thin

end NahmDR.D24
