import NahmDR.Chart14Data
import NahmDR.Div14b
import NahmDR.Val14
import NahmDR.Cubic22

/-!
# The chart at an exact centre: the coefficient equations of Lemma 14.6 (Section 14.4)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.4.
At a point `(X, Y)` with `h = a + X` a unit, `D = (a + X)(d + Y) - b²` nonzero and small, and an
exact root `H` of the determinant cubic `q` with `t = h - H` small, the equations
`Ψ₁ = r D³`, `Ψ₂ = Ψ₃ = 0` give the point structure `Val14.Pt` of the valuation analysis, with
the jets of `Chart14a` (`jetsAt`).

* `chart_pt0`: everything of `Val14.Pt` except that the remainder of `V♯` is only bounded by
  `max(‖t‖³, ‖t‖‖D‖, ‖D‖²)` (`Pt0`): `h⁴V_G` has a `D²` term.
* `rD2_lt0`, `two_balance0`: Lemma 14.6 from `Pt0` (the proofs of `Val14.rD2_lt` and
  `Val14.two_balance` only use the equations `E₁`, `E₂`); then `‖D‖² = ‖t‖⁴ ≤ ‖t‖³` and
  `Pt0.toPt` gives `Val14.Pt`.
* The two lowest jets of `R♯` vanish: `h³R` restricted to `D = 0` is `(5/24) q(h)²`
  (`rho00_chk`, `rho10_chk`, checked polynomial identities) and `q(H) = 0`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.FlatExtra NahmDR.QPoly NahmDR.Calc NahmDR.Univ Finset
  NahmDR.Val14

namespace NahmDR.Chart14

/-! ## The jets at a point -/

/-- The value of the jet `J_{l,k}` of `F` (degree `j` in `Y`). -/
def Jv (a b d B C H D t h : C7) (j k l : ℕ) (F : QPoly) : C7 :=
  eval (wS a b d B C H D t h) (jet j k l F)

/-- **The jets of the chart** (`Val14.Jets`): `R♯ = h³R`, `J₂♯ = h⁴J₂`, `A♯ = h²A_G`,
`J₃♯ = h⁶J₃`, `V♯ = h⁴V_G`. -/
def jetsAt (a b d B C H D t h : C7) : Val14.Jets where
  ρ20 := Jv a b d B C H D t h 3 0 2 Div14.R1
  ρ30 := Jv a b d B C H D t h 3 0 3 Div14.R1
  ρ01 := Jv a b d B C H D t h 3 1 0 Div14.R1
  ρ11 := Jv a b d B C H D t h 3 1 1 Div14.R1
  D2 := -Jv a b d B C H D t h 3 0 2 Div14.R1 / Jv a b d B C H D t h 3 1 0 Div14.R1
  D3 := -(Jv a b d B C H D t h 3 0 3 Div14.R1 + Jv a b d B C H D t h 3 1 1 Div14.R1 *
    (-Jv a b d B C H D t h 3 0 2 Div14.R1 / Jv a b d B C H D t h 3 1 0 Div14.R1)) /
      Jv a b d B C H D t h 3 1 0 Div14.R1
  j00 := Jv a b d B C H D t h 4 0 0 Div14.J2
  j10 := Jv a b d B C H D t h 4 0 1 Div14.J2
  j20 := Jv a b d B C H D t h 4 0 2 Div14.J2
  j30 := Jv a b d B C H D t h 4 0 3 Div14.J2
  j01 := Jv a b d B C H D t h 4 1 0 Div14.J2
  j11 := Jv a b d B C H D t h 4 1 1 Div14.J2
  α00 := Jv a b d B C H D t h 2 0 0 Div14.AG
  α10 := Jv a b d B C H D t h 2 0 1 Div14.AG
  k00 := Jv a b d B C H D t h 6 0 0 Div14b.J3
  k10 := Jv a b d B C H D t h 6 0 1 Div14b.J3
  k20 := Jv a b d B C H D t h 6 0 2 Div14b.J3
  k30 := Jv a b d B C H D t h 6 0 3 Div14b.J3
  k01 := Jv a b d B C H D t h 6 1 0 Div14b.J3
  k11 := Jv a b d B C H D t h 6 1 1 Div14b.J3
  v00 := Jv a b d B C H D t h 4 0 0 Div14b.VG
  v10 := Jv a b d B C H D t h 4 0 1 Div14b.VG
  v20 := Jv a b d B C H D t h 4 0 2 Div14b.VG
  v01 := Jv a b d B C H D t h 4 1 0 Div14b.VG

/-! ## The determinant cubic as a polynomial in `a, b, d, H` -/

theorem eval_qP (a b d B C H D t h : C7) :
    eval (wS a b d B C H D t h) qP = Cubic22.qcub a b d H := by
  have e30 : wS a b d B C H D t h 30 = a := by simp [wS]
  have e31 : wS a b d B C H D t h 31 = b := by simp [wS]
  have e32 : wS a b d B C H D t h 32 = d := by simp [wS]
  have e35 : wS a b d B C H D t h 35 = H := by simp [wS]
  simp only [qP, eval_sub, eval_add, eval_mul, eval_pow, eval_smul, eval_const, eval_var, e30, e31,
    e32, e35, map_one, map_ofNat]
  unfold Cubic22.qcub
  ring

theorem eval_dqP (a b d B C H D t h : C7) :
    eval (wS a b d B C H D t h) dqP = Cubic22.dqcub a b d H := by
  have e30 : wS a b d B C H D t h 30 = a := by simp [wS]
  have e31 : wS a b d B C H D t h 31 = b := by simp [wS]
  have e32 : wS a b d B C H D t h 32 = d := by simp [wS]
  have e35 : wS a b d B C H D t h 35 = H := by simp [wS]
  simp only [dqP, eval_sub, eval_add, eval_mul, eval_pow, eval_smul, eval_const, eval_var, e30,
    e31, e32, e35, map_one, map_ofNat]
  unfold Cubic22.dqcub
  ring

/-! ## The point structure without the `D²` bound for `V♯` -/

/-- `Val14.Pt` with `‖e_V‖ ≤ max(W₃, ‖D‖²)`. -/
structure Pt0 (J : Jets) (t D r h e1 e2 e3 eA eV : C7) : Prop where
  hh : ‖h‖ = 1
  ht : ‖t‖ < 1
  hD0 : D ≠ 0
  hD : ‖D‖ < 1
  E1 : Rs J t D e1 = r * h ^ 3 * D ^ 3
  E2 : J2s J t D e2 + r * D ^ 2 * h ^ 2 * As J t eA + 36 / 5 * r ^ 2 * D ^ 4 * h ^ 4 = 0
  E3 : J3s J t D e3 + r * D ^ 2 * h ^ 2 * Vs J t D eV + 138 / 5 * r ^ 2 * D ^ 4 * h ^ 4 * As J t eA +
    2652 / 25 * r ^ 3 * D ^ 6 * h ^ 6 = 0
  e1 : ‖e1‖ ≤ W4 t D
  e2 : ‖e2‖ ≤ W4 t D
  e3 : ‖e3‖ ≤ W4 t D
  eA : ‖eA‖ ≤ W2 t D
  eV : ‖eV‖ ≤ max (W3 t D) (‖D‖ ^ 2)

variable {J : Jets} {t D r h e1 e2 e3 eA eV : C7}

/-- `Val14.rD2_lt` for `Pt0` (the same proof). -/
theorem rD2_lt0 (F : Facts J) (P : Pt0 J t D r h e1 e2 e3 eA eV) : ‖r * D ^ 2‖ < 1 := by
  by_contra hcon
  push_neg at hcon
  have h1 := J2s_lt F P.ht P.hD P.e2
  have h2 := As_lt F P.ht P.hD P.eA
  have hT2 : ‖r * D ^ 2 * h ^ 2 * As J t eA‖ < ‖r * D ^ 2‖ := by
    rw [norm_mul, norm_mul (r * D ^ 2), norm_pow, P.hh, one_pow, mul_one]
    calc ‖r * D ^ 2‖ * ‖As J t eA‖ < ‖r * D ^ 2‖ * 1 :=
          mul_lt_mul_of_pos_left h2 (by linarith)
      _ = ‖r * D ^ 2‖ := mul_one _
  have hT3 : ‖(36 / 5 : C7) * r ^ 2 * D ^ 4 * h ^ 4‖ = ‖r * D ^ 2‖ ^ 2 := nr36 P.hh
  have hle : ‖r * D ^ 2‖ ≤ ‖r * D ^ 2‖ ^ 2 := by nlinarith
  have hlt : ‖J2s J t D e2 + r * D ^ 2 * h ^ 2 * As J t eA‖ <
      ‖(36 / 5 : C7) * r ^ 2 * D ^ 4 * h ^ 4‖ := by
    rw [hT3]
    exact lt_of_lt_of_le (nlt_add (lt_of_lt_of_le h1 hcon) hT2) hle
  have hne := add_ne_zero_of_lt hlt
  apply hne
  linear_combination P.E2

/-- `Val14.two_balance` for `Pt0`: `‖D‖ = ‖t‖²` (the same proof). -/
theorem two_balance0 (F : Facts J) (P : Pt0 J t D r h e1 e2 e3 eA eV) : ‖D‖ = ‖t‖ ^ 2 := by
  have hN := rD2_lt0 F P
  have hT0 := norm_nonneg t
  have hDp : 0 < ‖D‖ := norm_pos_iff.mpr P.hD0
  set M := max (‖t‖ ^ 2) ‖D‖ with hMdef
  have hM : 0 < M := lt_of_lt_of_le hDp (le_max_right _ _)
  have hDM : ‖D‖ ≤ M := le_max_right _ _
  have htM : ‖t‖ ^ 2 ≤ M := le_max_left _ _
  have hRHS : ‖r * h ^ 3 * D ^ 3 - J.ρ30 * t ^ 3 - J.ρ11 * (t * D) - e1‖ < M := by
    refine nlt_sub (nlt_sub (nlt_sub ?_ ?_) ?_) ?_
    · have e : ‖r * h ^ 3 * D ^ 3‖ = ‖r * D ^ 2‖ * ‖D‖ := by
        simp only [norm_mul, norm_pow, P.hh]
        ring
      rw [e]
      calc ‖r * D ^ 2‖ * ‖D‖ < 1 * ‖D‖ := mul_lt_mul_of_pos_right hN hDp
        _ = ‖D‖ := one_mul _
        _ ≤ M := hDM
    · refine lt_of_le_of_lt (nterm F.ρ30) ?_
      rw [norm_pow]
      calc ‖t‖ ^ 3 = ‖t‖ ^ 2 * ‖t‖ := by ring
        _ ≤ M * ‖t‖ := mul_le_mul_of_nonneg_right htM hT0
        _ < M * 1 := mul_lt_mul_of_pos_left P.ht hM
        _ = M := mul_one _
    · refine lt_of_le_of_lt (nterm F.ρ11) ?_
      rw [norm_mul]
      calc ‖t‖ * ‖D‖ ≤ ‖t‖ * M := mul_le_mul_of_nonneg_left hDM hT0
        _ < 1 * M := mul_lt_mul_of_pos_right P.ht hM
        _ = M := one_mul _
    · refine lt_of_le_of_lt P.e1 ?_
      have t2 : ‖t‖ ^ 2 < 1 := pow_lt_one₀ hT0 P.ht (by norm_num)
      unfold W4
      refine max_lt ?_ (max_lt ?_ ?_)
      · calc ‖t‖ ^ 4 = ‖t‖ ^ 2 * ‖t‖ ^ 2 := by ring
          _ ≤ M * ‖t‖ ^ 2 := mul_le_mul_of_nonneg_right htM (by positivity)
          _ < M * 1 := mul_lt_mul_of_pos_left t2 hM
          _ = M := mul_one _
      · calc ‖t‖ ^ 2 * ‖D‖ ≤ M * ‖D‖ := mul_le_mul_of_nonneg_right htM (norm_nonneg _)
          _ < M * 1 := mul_lt_mul_of_pos_left P.hD hM
          _ = M := mul_one _
      · calc ‖D‖ ^ 2 = ‖D‖ * ‖D‖ := by ring
          _ ≤ M * ‖D‖ := mul_le_mul_of_nonneg_right hDM (norm_nonneg _)
          _ < M * 1 := mul_lt_mul_of_pos_left P.hD hM
          _ = M := mul_one _
  have hdiff : ‖D - J.D2 * t ^ 2‖ < M := by
    have e : J.ρ01 * (D - J.D2 * t ^ 2) =
        r * h ^ 3 * D ^ 3 - J.ρ30 * t ^ 3 - J.ρ11 * (t * D) - e1 := by
      have e0 := P.E1
      unfold Rs at e0
      linear_combination e0 - t ^ 2 * F.hD2
    have e' := congrArg (fun z : C7 => ‖z‖) e
    simp only [norm_mul, F.ρ01, one_mul] at e'
    rw [e']
    exact hRHS
  have hD2t : ‖J.D2 * t ^ 2‖ = ‖t‖ ^ 2 := by rw [norm_mul, nD2 F, one_mul, norm_pow]
  by_contra hne
  have hne' : ‖D‖ ≠ ‖-(J.D2 * t ^ 2)‖ := by rw [norm_neg, hD2t]; exact hne
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne'
  rw [← sub_eq_add_neg, norm_neg, hD2t, max_comm] at e
  rw [e] at hdiff
  exact lt_irrefl _ hdiff

/-- **`Pt0` gives `Val14.Pt`.** -/
theorem Pt0.toPt (F : Facts J) (P : Pt0 J t D r h e1 e2 e3 eA eV) :
    Pt J t D r h e1 e2 e3 eA eV := by
  have hDt := two_balance0 F P
  have hT0 := norm_nonneg t
  have hW : max (W3 t D) (‖D‖ ^ 2) = W3 t D := by
    refine max_eq_left ?_
    rw [hDt, W3_eq hDt, ← pow_mul]
    exact pow_le_pow_of_le_one hT0 P.ht.le (by norm_num)
  exact ⟨P.hh, P.ht, P.hD0, P.hD, P.E1, P.E2, P.E3, P.e1, P.e2, P.e3, P.eA, P.eV.trans hW.le⟩

/-! ## The point structure at a point -/

theorem eval_of_chk {n : ℕ} {p q : QPoly} (h : (normalize (Div14.padM n (sub p q))).isEmpty = true)
    (v : ℕ → C7) : eval v p = eval v q := by
  have h0 : normalize (Div14.padM n (sub p q)) = [] := List.isEmpty_iff.mp h
  have e := eval_normalize v (Div14.padM n (sub p q))
  rw [h0, eval_nil, Div14.eval_padM, eval_sub] at e
  exact sub_eq_zero.mp e.symm

theorem n3 {x y z r0 r1 r2 : C7} (h0 : ‖r0‖ ≤ 1) (h1 : ‖r1‖ ≤ 1) (h2 : ‖r2‖ ≤ 1) :
    ‖x * r0 + y * r1 + z * r2‖ ≤ max ‖x‖ (max ‖y‖ ‖z‖) := by
  have a0 : ‖x * r0‖ ≤ ‖x‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) h0
  have a1 : ‖y * r1‖ ≤ ‖y‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) h1
  have a2 : ‖z * r2‖ ≤ ‖z‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) h2
  refine (C7.isNonarchimedean _ _).trans (max_le ((C7.isNonarchimedean _ _).trans (max_le ?_ ?_)) ?_)
  · exact a0.trans (le_max_left _ _)
  · exact a1.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact a2.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **The coefficient equations at a point** (Lemma 14.6 set-up): `Ψ₁ = rD³`, `Ψ₂ = Ψ₃ = 0` at
a point of the residue disc of an exact root `H` of `q` give `Pt0` for the jets `jetsAt`. -/
theorem chart_pt0 {a b d B C X Y H r : C7} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) (hC : ‖C‖ ≤ 1) (hH : ‖H‖ ≤ 1) (hh : ‖a + X‖ = 1)
    (hD0 : hessDet a b d X Y ≠ 0) (hD : ‖hessDet a b d X Y‖ < 1) (ht : ‖a + X - H‖ < 1)
    (hq : Cubic22.qcub a b d H = 0)
    (h1 : Psi a b d B C X Y 1 = r * hessDet a b d X Y ^ 3) (h2 : Psi a b d B C X Y 2 = 0)
    (h3 : Psi a b d B C X Y 3 = 0) :
    ∃ e1 e2 e3 eA eV : C7, Pt0 (jetsAt a b d B C H (hessDet a b d X Y) (a + X - H) (a + X))
      (a + X - H) (hessDet a b d X Y) r (a + X) e1 e2 e3 eA eV := by
  have hDn : ‖hessDet a b d X Y‖ ≤ 1 := hD.le
  have hh1 : ‖a + X‖ ≤ 1 := hh.le
  -- the five charts
  obtain ⟨r0R, r1R, r2R, n0R, n1R, n2R, eR⟩ :=
    chart_expand (L0 := 4) (L1 := 2) chartR_ok ha hb hd hB hC hH hh1 hDn (X := X) (Y := Y)
  obtain ⟨r0J, r1J, r2J, n0J, n1J, n2J, eJ⟩ :=
    chart_expand (L0 := 4) (L1 := 2) chartJ2_ok ha hb hd hB hC hH hh1 hDn (X := X) (Y := Y)
  obtain ⟨r0A, r1A, r2A, n0A, n1A, n2A, eA⟩ :=
    chart_expand (L0 := 2) (L1 := 0) chartAG_ok ha hb hd hB hC hH hh1 hDn (X := X) (Y := Y)
  obtain ⟨r0V, r1V, r2V, n0V, n1V, n2V, eV⟩ :=
    chart_expand (L0 := 3) (L1 := 1) chartVG_ok ha hb hd hB hC hH hh1 hDn (X := X) (Y := Y)
  obtain ⟨r0K, r1K, r2K, n0K, n1K, n2K, eK⟩ :=
    chart_expand (L0 := 4) (L1 := 2) chartJ3_ok ha hb hd hB hC hH hh1 hDn (X := X) (Y := Y)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, one_mul, zero_add]
    at eR eJ eA eV eK
  -- the lowest jets of `R♯`
  have z0 : eval (wS a b d B C H (hessDet a b d X Y) (a + X - H) (a + X)) (jet 3 0 0 Div14.R1) = 0 := by
    rw [eval_of_chk rho00_chk, eval_smul, eval_mul, eval_qP, hq]
    ring
  have z1 : eval (wS a b d B C H (hessDet a b d X Y) (a + X - H) (a + X)) (jet 3 0 1 Div14.R1) = 0 := by
    rw [eval_of_chk rho10_chk, eval_smul, eval_mul, eval_qP, hq]
    ring
  rw [z0, z1] at eR
  -- the divided forms
  have p1 := Div14.psi_one a b d B C X Y hD0
  have p2 := Div14.psi2_div a b d B C X Y hD0
  have p3 := Div14b.psi3_div a b d B C X Y hD0
  set D := hessDet a b d X Y with hDdef
  set t := a + X - H with htdef
  set h := a + X with hhdef
  set R := eval (Div14.pt a b d B C X Y) Div14.R1 with hR
  set A := eval (Div14.pt a b d B C X Y) Div14.AG with hA
  set V := eval (Div14.pt a b d B C X Y) Div14b.VG with hV
  set J2 := eval (Div14.pt a b d B C X Y) Div14.J2 with hJ2
  set J3 := eval (Div14.pt a b d B C X Y) Div14b.J3 with hJ3
  have hR3 : R = r * D ^ 3 := by rw [← p1, h1]
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD0
  have hD3 : D ^ 3 ≠ 0 := pow_ne_zero 3 hD0
  have key2 : J2 + r * D ^ 2 * A + 36 / 5 * r ^ 2 * D ^ 4 = 0 := by
    rw [h2, h1] at p2
    have e : D ^ 2 * (J2 + r * D ^ 2 * A + 36 / 5 * r ^ 2 * D ^ 4) = 0 := by
      linear_combination -p2
    exact (mul_eq_zero.mp e).resolve_left hD2
  have key3 : J3 + r * D ^ 2 * V + 138 / 5 * r ^ 2 * D ^ 4 * A + 2652 / 25 * r ^ 3 * D ^ 6 = 0 := by
    rw [h3, h1] at p3
    have e : D ^ 3 * (J3 + r * D ^ 2 * V + 138 / 5 * r ^ 2 * D ^ 4 * A +
        2652 / 25 * r ^ 3 * D ^ 6) = 0 := by
      linear_combination -p3
    exact (mul_eq_zero.mp e).resolve_left hD3
  refine ⟨t ^ 4 * r0R + D * t ^ 2 * r1R + D ^ 2 * r2R, t ^ 4 * r0J + D * t ^ 2 * r1J + D ^ 2 * r2J,
    t ^ 4 * r0K + D * t ^ 2 * r1K + D ^ 2 * r2K, t ^ 2 * r0A + D * r1A + D ^ 2 * r2A,
    t ^ 3 * r0V + D * t * r1V + D ^ 2 * r2V, ?_⟩
  -- the chart values
  have cR : Rs (jetsAt a b d B C H D t h) t D (t ^ 4 * r0R + D * t ^ 2 * r1R + D ^ 2 * r2R) =
      h ^ 3 * R := by
    rw [eR]
    simp only [Rs, jetsAt, Jv]
    ring
  have cJ : J2s (jetsAt a b d B C H D t h) t D (t ^ 4 * r0J + D * t ^ 2 * r1J + D ^ 2 * r2J) =
      h ^ 4 * J2 := by
    rw [eJ]
    simp only [J2s, jetsAt, Jv]
    ring
  have cA : As (jetsAt a b d B C H D t h) t (t ^ 2 * r0A + D * r1A + D ^ 2 * r2A) = h ^ 2 * A := by
    rw [eA]
    simp only [As, jetsAt, Jv]
    ring
  have cV : Vs (jetsAt a b d B C H D t h) t D (t ^ 3 * r0V + D * t * r1V + D ^ 2 * r2V) =
      h ^ 4 * V := by
    rw [eV]
    simp only [Vs, jetsAt, Jv]
    ring
  have cK : J3s (jetsAt a b d B C H D t h) t D (t ^ 4 * r0K + D * t ^ 2 * r1K + D ^ 2 * r2K) =
      h ^ 6 * J3 := by
    rw [eK]
    simp only [J3s, jetsAt, Jv]
    ring
  have hDt : ‖D * t ^ 2‖ = ‖t‖ ^ 2 * ‖D‖ := by rw [norm_mul, norm_pow, mul_comm]
  have hDt1 : ‖D * t‖ = ‖t‖ * ‖D‖ := by rw [norm_mul, mul_comm]
  have hDD : ‖D‖ ^ 2 ≤ ‖D‖ := by
    have := norm_nonneg D
    nlinarith [hD.le]
  refine ⟨hh, ht, hD0, hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cR, hR3]
    ring
  · rw [cJ, cA]
    linear_combination h ^ 4 * key2
  · rw [cK, cV, cA]
    linear_combination h ^ 6 * key3
  · refine (n3 n0R n1R n2R).trans ?_
    rw [norm_pow, hDt, norm_pow]
    exact le_refl _
  · refine (n3 n0J n1J n2J).trans ?_
    rw [norm_pow, hDt, norm_pow]
    exact le_refl _
  · refine (n3 n0K n1K n2K).trans ?_
    rw [norm_pow, hDt, norm_pow]
    exact le_refl _
  · refine (n3 n0A n1A n2A).trans ?_
    rw [norm_pow, norm_pow]
    unfold W2
    exact max_le (le_max_left _ _) (max_le (le_max_right _ _) (hDD.trans (le_max_right _ _)))
  · refine (n3 n0V n1V n2V).trans ?_
    rw [norm_pow, hDt1, norm_pow]
    unfold W3
    exact max_le ((le_max_left _ _).trans (le_max_left _ _))
      (max_le ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _))

end NahmDR.Chart14
