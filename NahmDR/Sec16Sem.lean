import NahmDR.Sec16Defs
import NahmDR.Trunc16
import NahmDR.Norm22
import NahmDR.Div14
import NahmDR.Wt22

/-!
# Theorem 16.3: from a place to the census of an exact locus

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 16.2 and
16.5. This file turns the computations of `Sec16Defs.lean` into statements at a place, for a
family `F : Fam16` in the chart of `Norm22Defs.lean`. It follows `Norm22.lean`, with the
universal polynomial `BP.psiLit j` of `Ψⱼ` and integral shifts `(B, C)` in place of the
leading parts at a shift pole.

The place is described by the point `Norm22.wN T W sc z₁ z₂ z₃ z₄ θ a' f' Ω n₁ n₂ n₃` of the
chart: `T`, `W = 1/T`, the scale `sc`, the scaled normal coordinates `zᵢ`, the fourth normal
coordinate `θ` (at `x₂₉`), the two kept parameters `a', f'`, the transverse coordinate `Ω` and
the normal coordinates `n₁, n₂, n₃`, with `Ω = sc ω`, `nᵢ = sc zᵢ`, `θ = sc z₄`.

* `ChartRep16`: the polynomials of the family take the values `X, Y, a, b, d, B, C` of the place,
  and `c₁ r` is the product of `c₁` and `r`.
* `eval_subs16`: the chain of substitutions gives the point of the universal calculator;
  `psiLit_val`: there the universal polynomial is `Ψⱼ`.
* `eqP_approx`: `Ψⱼ` to first order is within `ε²` of `Ψⱼ` when the small coordinates are at
  most `ε` and `T W = 1` (`Trunc16.approx_substAllC`); `eq0_small16`, `eqJ_small16`: the four equations are at
  most `ε²` at a place.
* `fibre_smallZ`: with `‖ω‖ < 1` (Lemma 16.2 in Section 16.5) the four polynomials of the fibre
  are small, and `D` is a unit, at the residue point with `ω = 0`.
* `normal_dirZ`: for a normalized direction of a checked fibre, the derivation of the direction
  announces a residue `t₀` (`ptZ`) and `T ≡ t₀`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.Trunc16 NahmDR.FlatExtra

namespace NahmDR.Sec16

/-! ## The facts from the checks -/

theorem baseF_facts {F : Fam16} (h : baseF F = true) :
    Cen22.subsChk 2 30 (subs16 F) = true ∧ Norm22.subsInt (subs16 F) = true ∧
      intOK F.c1 = true ∧ intOK F.c1r = true ∧ intOK (famD F) = true := by
  unfold baseF at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem subs16_facts {F : Fam16} (h : baseF F = true) :
    ∀ is ∈ subs16 F, ((2 ≤ is.1 ∧ is.1 < 30) ∧
      ∀ t ∈ is.2, ∀ k, 2 ≤ k → k < 30 → t.1.getD k 0 = 0) ∧ intOK is.2 = true := by
  obtain ⟨h1, h2, -, -, -⟩ := baseF_facts h
  intro is his
  have h3 : intOK is.2 = true := List.all_eq_true.mp h2 is his
  exact ⟨(subsChk_facts h1).1 is his, h3⟩

theorem mid_facts (hmid : midAll = true) {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) :
    mid16 (BP.psiLit j) = true := by
  have h : ([1, 2, 3, 4] : List ℕ).all (fun j => mid16 (BP.psiLit j)) = true := hmid
  exact List.all_eq_true.mp h j hj

theorem famChk_facts {F : Fam16} (h : famChk F = true) :
    baseF F = true ∧ midAll = true ∧
      ((eqP F 1).2 = true ∧ (eqP F 2).2 = true ∧ (eqP F 3).2 = true ∧ (eqP F 4).2 = true) ∧
      ((Norm22.postG (e0Of F (eqP F 1).1)).2 = true ∧ (Norm22.postG (eqP F 2).1).2 = true ∧
        (Norm22.postG (eqP F 3).1).2 = true ∧ (Norm22.postG (eqP F 4).1).2 = true) := by
  unfold famChk at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, ⟨h.1.2.1.1.1, h.1.2.1.1.2, h.1.2.1.2, h.1.2.2⟩,
    ⟨h.2.1.1.1, h.2.1.1.2, h.2.1.2, h.2.2⟩⟩

/-- `famAllZ` is the conjunction of the generic checks and of the census. -/
theorem famAllZ_eq (dual : Bool) (F : Fam16) (fibs : List (ℕ × ℕ)) :
    famAllZ dual F fibs = (famChk F && censusZ dual (famG F) (famDc F) fibs) := rfl

theorem famChk_of_allZ {dual : Bool} {F : Fam16} {fibs : List (ℕ × ℕ)}
    (h : famAllZ dual F fibs = true) : famChk F = true := by
  rw [famAllZ_eq, Bool.and_eq_true] at h
  exact h.1

theorem fibChkZ_of_allZ {dual : Bool} {F : Fam16} {fibs : List (ℕ × ℕ)}
    (h : famAllZ dual F fibs = true) {a0 f0 : ℕ} (hmem : (a0, f0) ∈ fibs) :
    fibChkZ dual (famG F) (famDc F) a0 f0 = true := by
  rw [famAllZ_eq, Bool.and_eq_true] at h
  have h2 : (fibs.all fun (af : ℕ × ℕ) => fibChkZ dual (famG F) (famDc F) af.1 af.2) = true :=
    h.2
  exact List.all_eq_true.mp h2 (a0, f0) hmem

/-! The next lemmas only unfold definitions (a reducible `rfl`: the unifier must not start to
evaluate the substitutions). -/

theorem eqP_fst (F : Fam16) (j : ℕ) : (eqP F j).1 = add (psiJ F j).1.1 (psiJ F j).1.2 := by
  unfold eqP
  with_reducible rfl

theorem eqP_snd (F : Fam16) (j : ℕ) :
    (eqP F j).2 = (intOK (padC (BP.psiLit j)) && (psiJ F j).2) := by
  unfold eqP
  with_reducible rfl

theorem psiJ_eq (F : Fam16) (j : ℕ) :
    psiJ F j = substAllC Norm22.L1 (subs16 F) (padC (BP.psiLit j), []) true := by
  unfold psiJ
  with_reducible rfl

theorem famG_g0 (F : Fam16) : (famG F).g0 = (Norm22.postG (e0Of F (eqP F 1).1)).1 := by
  unfold famG
  with_reducible rfl

theorem famG_g1 (F : Fam16) : (famG F).g1 = (Norm22.postG (eqP F 2).1).1 := by
  unfold famG
  with_reducible rfl

theorem famG_g2 (F : Fam16) : (famG F).g2 = (Norm22.postG (eqP F 3).1).1 := by
  unfold famG
  with_reducible rfl

theorem famG_g3 (F : Fam16) : (famG F).g3 = (Norm22.postG (eqP F 4).1).1 := by
  unfold famG
  with_reducible rfl

theorem fibGZ_g0 (G : G4) (a f : ℕ) :
    (fibGZ G a f).g0 = Norm22.sv 1 0 (Norm22.clearW (Norm22.specAF a f G.g0)) := by
  unfold fibGZ G4.map
  with_reducible rfl

theorem fibGZ_g1 (G : G4) (a f : ℕ) :
    (fibGZ G a f).g1 = Norm22.sv 1 0 (Norm22.clearW (Norm22.specAF a f G.g1)) := by
  unfold fibGZ G4.map
  with_reducible rfl

theorem fibGZ_g2 (G : G4) (a f : ℕ) :
    (fibGZ G a f).g2 = Norm22.sv 1 0 (Norm22.clearW (Norm22.specAF a f G.g2)) := by
  unfold fibGZ G4.map
  with_reducible rfl

theorem fibGZ_g3 (G : G4) (a f : ℕ) :
    (fibGZ G a f).g3 = Norm22.sv 1 0 (Norm22.clearW (Norm22.specAF a f G.g3)) := by
  unfold fibGZ G4.map
  with_reducible rfl

/-! ## The chart of a family -/

/-- The point `w` of the chart represents the place: the polynomials of the family take there
the values `X, Y, a, b, d, B, C`, and `c₁ r` is the product of `c₁` and `r`. -/
structure ChartRep16 (F : Fam16) (w : ℕ → C7) (a b d B C r X Y : C7) : Prop where
  hX : eval w F.X = X
  hY : eval w (famY F) = Y
  ha : eval w F.a = a
  hb : eval w F.b = b
  hd : eval w F.d = d
  hB : eval w F.B = B
  hC : eval w F.C = C
  hr : eval w F.c1r = eval w F.c1 * r

section Chart

variable {F : Fam16} {w : ℕ → C7} {a b d B C r X Y : C7}

theorem ChartRep16.s11 (h : ChartRep16 F w a b d B C r X Y) : eval w (famS11 F) = d + Y := by
  rw [famS11, eval_add, h.hd, h.hY]

theorem ChartRep16.s22 (h : ChartRep16 F w a b d B C r X Y) : eval w (famS22 F) = a + X := by
  rw [famS22, eval_add, h.ha, h.hX]

theorem ChartRep16.D (h : ChartRep16 F w a b d B C r X Y) :
    eval w (famD F) = hessDet a b d X Y := by
  rw [famD, eval_sub, eval_mul, eval_mul, h.s22, h.s11, h.hb]
  unfold hessDet
  ring

theorem mem2 (F : Fam16) : ((2 : ℕ), famD F) ∈ subs16 F := by
  unfold subs16
  apply List.mem_append_right
  simp

theorem mem3 (F : Fam16) : ((3 : ℕ), famS11 F) ∈ subs16 F := by
  unfold subs16
  apply List.mem_append_right
  simp

theorem mem4 (F : Fam16) : ((4 : ℕ), neg F.b) ∈ subs16 F := by
  unfold subs16
  apply List.mem_append_right
  simp

theorem mem5 (F : Fam16) : ((5 : ℕ), famS22 F) ∈ subs16 F := by
  unfold subs16
  apply List.mem_append_right
  simp

theorem mem6 (F : Fam16) : ((6 : ℕ), F.B) ∈ subs16 F := by
  unfold subs16
  apply List.mem_append_right
  simp

theorem mem7 (F : Fam16) : ((7 : ℕ), F.C) ∈ subs16 F := by
  unfold subs16
  apply List.mem_append_right
  simp

theorem memP (F : Fam16) {k : ℕ} (hk : k ≤ 10) : (8 + k, evalPQ nvC k F.X) ∈ subs16 F := by
  unfold subs16
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨k, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), rfl⟩

theorem memQ (F : Fam16) {k : ℕ} (hk : k ≤ 10) :
    (19 + k, evalPQ nvC k (famY F)) ∈ subs16 F := by
  unfold subs16
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨k, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), rfl⟩

/-- **The chart**: after the substitutions the point is the point of the universal calculator. -/
theorem applyAll_subs16 (hrep : ChartRep16 F w a b d B C r X Y)
    (hsub : Cen22.subsChk 2 30 (subs16 F) = true) (p : QPoly) (hp : mid16 p = true) :
    eval (applyAll w (subs16 F)) p = eval (uval5 a b d B C X Y) p := by
  obtain ⟨hs1, hnd⟩ := subsChk_facts hsub
  obtain ⟨u, hu⟩ : ∃ u : ℕ → C7, u = applyAll w (subs16 F) := ⟨_, rfl⟩
  have hum : ∀ i s, (i, s) ∈ subs16 F → u i = eval w s := by
    rw [hu]
    exact applyAll_mem _ (subs16 F) hnd
  have u2 : u 2 = hessDet a b d X Y := by rw [hum 2 _ (mem2 F), hrep.D]
  have u3 : u 3 = d + Y := by rw [hum 3 _ (mem3 F), hrep.s11]
  have u4 : u 4 = -b := by rw [hum 4 _ (mem4 F), eval_neg, hrep.hb]
  have u5 : u 5 = a + X := by rw [hum 5 _ (mem5 F), hrep.s22]
  have u6 : u 6 = B := by rw [hum 6 _ (mem6 F), hrep.hB]
  have u7 : u 7 = C := by rw [hum 7 _ (mem7 F), hrep.hC]
  have uP : ∀ k ≤ 10, u (8 + k) = evalP k X := by
    intro k hk
    rw [hum _ _ (memP F hk), eval_evalPQC, hrep.hX]
  have uQ : ∀ k ≤ 10, u (19 + k) = evalP k Y := by
    intro k hk
    rw [hum _ _ (memQ F hk), eval_evalPQC, hrep.hY]
  rw [← hu]
  refine eval_congr p fun t ht k hk => ?_
  have hm : (decide (t.1.length ≤ 30) && decide (t.1.getD 0 0 = 0) &&
      decide (t.1.getD 1 0 = 0)) = true := List.all_eq_true.mp hp t ht
  rw [Bool.and_eq_true, Bool.and_eq_true] at hm
  obtain ⟨⟨hl, h0⟩, h1⟩ := hm
  have hl' : t.1.length ≤ 30 := of_decide_eq_true hl
  have h0' : t.1.getD 0 0 = 0 := of_decide_eq_true h0
  have h1' : t.1.getD 1 0 = 0 := of_decide_eq_true h1
  have hk0 : k ≠ 0 := by
    intro e
    rw [e] at hk
    exact hk h0'
  have hk1 : k ≠ 1 := by
    intro e
    rw [e] at hk
    exact hk h1'
  have hk30 : k < 30 := by
    by_contra hge
    exact hk (getD_of_length_le t.1 k (by omega))
  have hcases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ (8 ≤ k ∧ k ≤ 18) ∨
      (19 ≤ k ∧ k ≤ 29) := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · rw [h, u2, uv2]
  · rw [h, u3, uv3]
  · rw [h, u4, uv4]
  · rw [h, u5, uv5]
  · rw [h, u6, uv6]
  · rw [h, u7, uv7]
  · rw [uv_P a b d B C X Y h.1 h.2]
    have e := uP (k - 8) (by omega)
    rw [show 8 + (k - 8) = k by omega] at e
    exact e
  · rw [uv_Q a b d B C X Y h.1 h.2]
    have e := uQ (k - 19) (by omega)
    rw [show 19 + (k - 19) = k by omega] at e
    exact e

theorem eval_subs16 (hrep : ChartRep16 F w a b d B C r X Y)
    (hsub : Cen22.subsChk 2 30 (subs16 F) = true) (p : QPoly) (hp : mid16 p = true) :
    eval w (substAll (subs16 F) (padC p)) = eval (uval5 a b d B C X Y) p := by
  rw [UProd.eval_substAll' w (subs16 F) _ (subsChk_facts hsub).1, eval_padC]
  exact applyAll_subs16 hrep hsub p hp

/-! ## The first-order equations -/

/-- **`Ψⱼ` to first order.** The polynomial `(eqP F j).1` differs from the value of `Ψⱼ` at the
universal point by at most `ε²`, when the small coordinates `Ω, n₁, n₂, n₃` are at most `ε`. -/
theorem eqP_approx {ε : ℝ} {j : ℕ} (hrep : ChartRep16 F w a b d B C r X Y)
    (hbase : baseF F = true) (hmid : mid16 (BP.psiLit j) = true) (hfl : (eqP F j).2 = true)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hL : ∀ i ∈ Norm22.L1, ‖w i‖ ≤ ε)
    (h01 : w 0 * w 1 = 1) :
    ‖eval w (eqP F j).1 - eval (uval5 a b d B C X Y) (BP.psiLit j)‖ ≤ ε ^ 2 := by
  obtain ⟨hsub, -, -, -, -⟩ := baseF_facts hbase
  have hS := subs16_facts hbase
  have hfl' := hfl
  rw [eqP_snd, Bool.and_eq_true] at hfl'
  obtain ⟨hit, hch⟩ := hfl'
  rw [psiJ_eq] at hch
  have hp0 : pairOK Norm22.L1 (padC (BP.psiLit j), []) = true :=
    Norm22.pairOK_nil Norm22.L1 _ hit
  have h1 := approx_substAllC hw hε0 hε1 Norm22.L1_nodup hL Norm22.L1_out le_rfl h01 (subs16 F)
    (padC (BP.psiLit j), []) true hS hp0 hch
  have ep1 : (padC (BP.psiLit j), ([] : QPoly)).1 = padC (BP.psiLit j) := rfl
  have ep2 : (padC (BP.psiLit j), ([] : QPoly)).2 = [] := rfl
  have eU : eval w (substAll (subs16 F) (padC (BP.psiLit j))) =
      eval (uval5 a b d B C X Y) (BP.psiLit j) := eval_subs16 hrep hsub _ hmid
  have eZ : eval w (substAll (subs16 F) []) = 0 := by
    rw [UProd.eval_substAll' w (subs16 F) [] (subsChk_facts hsub).1, eval_nil]
  rw [← psiJ_eq F j, ep1, ep2, eU, eZ, add_zero] at h1
  rw [eqP_fst, eval_add]
  exact h1

/-- The universal polynomial has the value `Ψⱼ`. -/
theorem psiLit_val {a b d B C X Y : C7} (hD : hessDet a b d X Y ≠ 0) {j : ℕ}
    (hj : j ∈ [1, 2, 3, 4]) :
    eval (uval5 a b d B C X Y) (BP.psiLit j) = Psi a b d B C X Y j := by
  rw [Div14.eval_psiLit' hj, Wt22.eval_psi4 hD hj]

/-- The equations `Ψ₂, Ψ₃, Ψ₄` are at most `ε²` at a place. -/
theorem eqJ_small16 {ε : ℝ} {j : ℕ} (hrep : ChartRep16 F w a b d B C r X Y)
    (hbase : baseF F = true) (hmid : mid16 (BP.psiLit j) = true) (hfl : (eqP F j).2 = true)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hL : ∀ i ∈ Norm22.L1, ‖w i‖ ≤ ε)
    (h01 : w 0 * w 1 = 1) (hP : eval (uval5 a b d B C X Y) (BP.psiLit j) = 0) :
    ‖eval w (eqP F j).1‖ ≤ ε ^ 2 := by
  have h := eqP_approx hrep hbase hmid hfl hw hε0 hε1 hL h01
  rw [hP, sub_zero] at h
  exact h

/-- The first equation `c₁ Ψ₁ - (c₁ r) D³` is at most `ε²` at a place. -/
theorem eq0_small16 {ε : ℝ} (hrep : ChartRep16 F w a b d B C r X Y) (hbase : baseF F = true)
    (hmid : mid16 (BP.psiLit 1) = true) (hfl : (eqP F 1).2 = true) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hL : ∀ i ∈ Norm22.L1, ‖w i‖ ≤ ε) (h01 : w 0 * w 1 = 1)
    (hP : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3) :
    ‖eval w (e0Of F (eqP F 1).1)‖ ≤ ε ^ 2 := by
  obtain ⟨-, -, hc1, -, -⟩ := baseF_facts hbase
  have h := eqP_approx hrep hbase hmid hfl hw hε0 hε1 hL h01
  have hc : ‖eval w F.c1‖ ≤ 1 := norm_eval_int hw F.c1 hc1
  have e : eval w (e0Of F (eqP F 1).1) =
      eval w F.c1 * (eval w (eqP F 1).1 - eval (uval5 a b d B C X Y) (BP.psiLit 1)) := by
    unfold e0Of
    rw [eval_sub, eval_mul, eval_mul, eval_pow, hrep.D, hrep.hr, hP]
    ring
  rw [e, norm_mul]
  exact (mul_le_mul hc h (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))

end Chart

/-! ## The residue point with `ω = 0` -/

/-- **`D` on the family is a unit at the residue point.** -/
theorem Dc_unit16 {F : Fam16} (hD : intOK (famD F) = true) {w wc : ℕ → C7}
    (hw : ∀ i, ‖w i‖ ≤ 1) (hwc : ∀ i, ‖wc i‖ ≤ 1) (hd : ∀ i, ‖wc i - w i‖ < 1)
    (h1 : wc 1 = wc 26) (h32 : ‖w 32‖ < 1) (h33 : ‖w 33‖ < 1) (h34 : ‖w 34‖ < 1)
    (h35 : ‖w 35‖ < 1) (hu : ‖eval w (famD F)‖ = 1) (om : C7) :
    ‖eval (Function.update wc 1 om) (famDc F)‖ = 1 := by
  have e26 : eval (Function.update wc 1 om) (xC 26) = wc 1 := by
    rw [xC, eval_var, Function.update_of_ne (by decide : (26 : ℕ) ≠ 1), h1]
  rw [famDc, eval_substVar, e26, Function.update_idem, Function.update_eq_self]
  simp only [substAll]
  rw [eval_substVar, Norm22.eval_cC, eval_substVar, Norm22.eval_cC, eval_substVar,
    Norm22.eval_cC, eval_substVar, Norm22.eval_cC, Nat.cast_zero]
  obtain ⟨wz, hwz⟩ : ∃ wz : ℕ → C7, wz = Function.update (Function.update (Function.update
      (Function.update wc 35 0) 34 0) 33 0) 32 0 := ⟨_, rfl⟩
  rw [← hwz]
  have z : ‖(0 : C7)‖ ≤ 1 := by
    rw [norm_zero]
    exact zero_le_one
  have hwzi : ∀ i, ‖wz i‖ ≤ 1 := by
    rw [hwz]
    exact Norm22.upd_le z (Norm22.upd_le z (Norm22.upd_le z (Norm22.upd_le z hwc)))
  have hdz : ∀ i, ‖wz i - w i‖ < 1 := by
    rw [hwz]
    refine Norm22.upd_sub_lt_left ?_ (Norm22.upd_sub_lt_left ?_ (Norm22.upd_sub_lt_left ?_
      (Norm22.upd_sub_lt_left ?_ hd)))
    · rw [zero_sub, norm_neg]
      exact h32
    · rw [zero_sub, norm_neg]
      exact h33
    · rw [zero_sub, norm_neg]
      exact h34
    · rw [zero_sub, norm_neg]
      exact h35
  exact unit_of_cong hu (UCensus.norm_eval_sub_lt hwzi hw hdz (famD F) hD)

/-- One equation, from the point of the chart to the residue point of the fibre with `ω = 0`.
Here `‖ω‖ < 1`. -/
theorem one_smallZ {e : QPoly} (hpost : (Norm22.postG e).2 = true) {w wc : ℕ → C7}
    {sc om : C7} {a0 f0 : ℕ} (hw : ∀ i, ‖w i‖ ≤ 1) (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1)
    (hL : ∀ i ∈ Norm22.L2, ‖w i‖ ≤ ‖sc‖) (h026 : w 0 * w 26 = 1) (h1 : w 1 = w 26)
    (h2 : w 2 = sc) (h32 : sc * om = w 32) (h33 : sc * w 3 = w 33) (h34 : sc * w 4 = w 34)
    (h35 : sc * w 5 = w 35) (h29 : sc * w 6 = w 29) (he : ‖eval w e‖ ≤ ‖sc‖ ^ 2)
    (hom : ‖om‖ < 1) (hwc : ∀ i, ‖wc i‖ ≤ 1) (hd : ∀ i, ‖w i - wc i‖ < 1)
    (h30 : wc 30 = (a0 : C7)) (h31 : wc 31 = (f0 : C7)) (hc026 : wc 0 * wc 26 = 1)
    (hT : ‖wc 0‖ = 1) :
    ‖eval (Function.update wc 1 ((0 : ℕ) : C7))
      (Norm22.sv 1 0 (Norm22.clearW (Norm22.specAF a0 f0 (Norm22.postG e).1)))‖ < 1 := by
  obtain ⟨-, -, -, hiG⟩ := Norm22.postG_facts hpost
  rw [Norm22.postG_fst]
  have hG := Norm22.G_small hpost hw hsc0 hsc.le hL h026 h1 h2 h32 h33 h34 h35 h29 he
  have hG1 : ‖eval (Function.update w 1 om) (Norm22.toG e)‖ < 1 := lt_of_le_of_lt hG hsc
  have z0 : ‖((0 : ℕ) : C7)‖ ≤ 1 := TPoint.norm_nat_le_one 0
  have hom0 : ‖om - ((0 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_zero, sub_zero]
    exact hom
  have hG0 : ‖eval (Function.update wc 1 ((0 : ℕ) : C7)) (Norm22.toG e)‖ < 1 :=
    Norm22.res_small hiG (Norm22.upd_le hom.le hw) (Norm22.upd_le z0 hwc)
      (Norm22.upd_sub_lt hom0 hd) hG1
  have e1 : (Function.update wc 1 ((0 : ℕ) : C7)) 1 = ((0 : ℕ) : C7) := by
    rw [Function.update_self]
  rw [Norm22.eval_sv _ 1 0 _ e1]
  refine Norm22.fib_small ?_ ?_ ?_ ?_ hG0
  · rw [Function.update_of_ne (by decide : (30 : ℕ) ≠ 1)]
    exact h30
  · rw [Function.update_of_ne (by decide : (31 : ℕ) ≠ 1)]
    exact h31
  · rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (26 : ℕ) ≠ 1)]
    exact hc026
  · rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
    exact hT

/-- **The polynomials of the fibre at the residue point, with `ω = 0`.** The point of the chart
represents the place, the small coordinates are `sc` times integral numbers `ω, z₁, …, z₄`
with `‖ω‖ < 1`, and the place satisfies `Ψ₁ = r D³`, `Ψ₂ = Ψ₃ = Ψ₄ = 0`. Replace the kept
parameters and the scaled normal coordinates by their residues and `ω` by `0`: at this point
`wz` the four polynomials of the fibre are small and `D` is a unit. -/
theorem fibre_smallZ {F : Fam16} (hchk : famChk F = true)
    {T W sc z1 z2 z3 z4 th a' f' Om n1 n2 n3 om a b d B C r X Y : C7}
    (hrep : ChartRep16 F (Norm22.wN T W sc z1 z2 z3 z4 th a' f' Om n1 n2 n3) a b d B C r X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1) (ha : ‖a'‖ ≤ 1) (hf : ‖f'‖ ≤ 1) (hsc0 : sc ≠ 0)
    (hsc : ‖sc‖ < 1) (hom : ‖om‖ < 1) (rO : sc * om = Om) (r1 : sc * z1 = n1)
    (r2 : sc * z2 = n2) (r3 : sc * z3 = n3) (r4 : sc * z4 = th) {a0 f0 c1 c2 c3 c4 : ℕ}
    (ca : ‖a' - (a0 : C7)‖ < 1) (cf : ‖f' - (f0 : C7)‖ < 1) (k1 : ‖z1 - (c1 : C7)‖ < 1)
    (k2 : ‖z2 - (c2 : C7)‖ < 1) (k3 : ‖z3 - (c3 : C7)‖ < 1) (k4 : ‖z4 - (c4 : C7)‖ < 1)
    (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0)
    {wz : ℕ → C7} (hwz : wz = Function.update (Norm22.wN T W sc (c1 : C7) (c2 : C7) (c3 : C7)
      (c4 : C7) th (a0 : C7) (f0 : C7) Om n1 n2 n3) 1 ((0 : ℕ) : C7)) :
    ‖eval wz (fibGZ (famG F) a0 f0).g0‖ < 1 ∧ ‖eval wz (fibGZ (famG F) a0 f0).g1‖ < 1 ∧
      ‖eval wz (fibGZ (famG F) a0 f0).g2‖ < 1 ∧ ‖eval wz (fibGZ (famG F) a0 f0).g3‖ < 1 ∧
      ‖eval wz (Norm22.clearW (Norm22.specAF a0 f0 (famDc F)))‖ = 1 := by
  obtain ⟨hbase, hmidA, ⟨f1, f2, f3, f4⟩, ⟨p0, p1, p2, p3⟩⟩ := famChk_facts hchk
  obtain ⟨-, -, -, -, hiD⟩ := baseF_facts hbase
  obtain ⟨w, hw⟩ : ∃ w : ℕ → C7, w = Norm22.wN T W sc z1 z2 z3 z4 th a' f' Om n1 n2 n3 :=
    ⟨_, rfl⟩
  obtain ⟨wc, hwc⟩ : ∃ wc : ℕ → C7, wc = Norm22.wN T W sc (c1 : C7) (c2 : C7) (c3 : C7)
      (c4 : C7) th (a0 : C7) (f0 : C7) Om n1 n2 n3 := ⟨_, rfl⟩
  rw [← hw] at hrep
  rw [← hwc] at hwz
  subst hwz
  -- norms
  have hW : ‖W‖ = 1 := by
    have h := congrArg norm hTW
    rw [norm_mul, hT, one_mul, norm_one] at h
    exact h
  have i1 : ‖z1‖ ≤ 1 := int_of_cong k1
  have i2 : ‖z2‖ ≤ 1 := int_of_cong k2
  have i3 : ‖z3‖ ≤ 1 := int_of_cong k3
  have i4 : ‖z4‖ ≤ 1 := int_of_cong k4
  have hsc1 : ‖sc‖ ≤ 1 := hsc.le
  have bO : ‖Om‖ ≤ ‖sc‖ := Norm22.mul_le_sc rO hom.le
  have b1 : ‖n1‖ ≤ ‖sc‖ := Norm22.mul_le_sc r1 i1
  have b2 : ‖n2‖ ≤ ‖sc‖ := Norm22.mul_le_sc r2 i2
  have b3 : ‖n3‖ ≤ ‖sc‖ := Norm22.mul_le_sc r3 i3
  have bth : ‖th‖ ≤ ‖sc‖ := Norm22.mul_le_sc r4 i4
  -- the coordinates of the point of the chart
  have w0 : w 0 = T := by rw [hw, Norm22.wN0]
  have w1 : w 1 = W := by rw [hw, Norm22.wN1]
  have w2 : w 2 = sc := by rw [hw, Norm22.wN2]
  have w3 : w 3 = z1 := by rw [hw, Norm22.wN3]
  have w4 : w 4 = z2 := by rw [hw, Norm22.wN4]
  have w5 : w 5 = z3 := by rw [hw, Norm22.wN5]
  have w6 : w 6 = z4 := by rw [hw, Norm22.wN6]
  have w26 : w 26 = W := by rw [hw, Norm22.wN26]
  have w29 : w 29 = th := by rw [hw, Norm22.wN29]
  have w32 : w 32 = Om := by rw [hw, Norm22.wN32]
  have w33 : w 33 = n1 := by rw [hw, Norm22.wN33]
  have w34 : w 34 = n2 := by rw [hw, Norm22.wN34]
  have w35 : w 35 = n3 := by rw [hw, Norm22.wN35]
  have hwi : ∀ i, ‖w i‖ ≤ 1 := by
    rw [hw]
    exact Norm22.wN_le hT.le hW.le hsc1 i1 i2 i3 i4 (bth.trans hsc1) ha hf (bO.trans hsc1)
      (b1.trans hsc1) (b2.trans hsc1) (b3.trans hsc1)
  have hL : ∀ i ∈ Norm22.L2, ‖w i‖ ≤ ‖sc‖ := by
    intro i hi
    simp [Norm22.L2] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · rw [w29]
      exact bth
    · rw [w32]
      exact bO
    · rw [w33]
      exact b1
    · rw [w34]
      exact b2
    · rw [w35]
      exact b3
  have hL1 : ∀ i ∈ Norm22.L1, ‖w i‖ ≤ ‖sc‖ := fun i hi => hL i (Norm22.L1_sub_L2 hi)
  have h01 : w 0 * w 1 = 1 := by
    rw [w0, w1]
    exact hTW
  -- the equations are small
  have E0 : ‖eval w (e0Of F (eqP F 1).1)‖ ≤ ‖sc‖ ^ 2 :=
    eq0_small16 hrep hbase (mid_facts hmidA (by simp)) f1 hwi (norm_nonneg _) hsc1 hL1 h01 hP1
  have EJ : ∀ j ∈ [2, 3, 4], (eqP F j).2 = true → ‖eval w (eqP F j).1‖ ≤ ‖sc‖ ^ 2 := by
    intro j hj hfl
    have hj' : j ∈ [1, 2, 3, 4] := List.mem_cons_of_mem _ hj
    exact eqJ_small16 hrep hbase (mid_facts hmidA hj') hfl hwi (norm_nonneg _) hsc1 hL1 h01
      (hPj j hj)
  -- the residue point
  have hwci : ∀ i, ‖wc i‖ ≤ 1 := by
    rw [hwc]
    exact Norm22.wN_le hT.le hW.le hsc1 (TPoint.norm_nat_le_one c1) (TPoint.norm_nat_le_one c2)
      (TPoint.norm_nat_le_one c3) (TPoint.norm_nat_le_one c4) (bth.trans hsc1)
      (TPoint.norm_nat_le_one a0) (TPoint.norm_nat_le_one f0) (bO.trans hsc1) (b1.trans hsc1)
      (b2.trans hsc1) (b3.trans hsc1)
  have hdw : ∀ i, ‖w i - wc i‖ < 1 := by
    rw [hw, hwc]
    exact Norm22.wN_sub_lt (Norm22.nself T) (Norm22.nself W) (Norm22.nself sc) k1 k2 k3 k4
      (Norm22.nself th) ca cf (Norm22.nself Om) (Norm22.nself n1) (Norm22.nself n2)
      (Norm22.nself n3)
  have c0 : wc 0 = T := by rw [hwc, Norm22.wN0]
  have c1' : wc 1 = W := by rw [hwc, Norm22.wN1]
  have c26 : wc 26 = W := by rw [hwc, Norm22.wN26]
  have c30 : wc 30 = (a0 : C7) := by rw [hwc, Norm22.wN30]
  have c31 : wc 31 = (f0 : C7) := by rw [hwc, Norm22.wN31]
  have t026 : w 0 * w 26 = 1 := by
    rw [w0, w26]
    exact hTW
  have t1 : w 1 = w 26 := by rw [w1, w26]
  have q32 : sc * om = w 32 := by
    rw [w32]
    exact rO
  have q33 : sc * w 3 = w 33 := by
    rw [w3, w33]
    exact r1
  have q34 : sc * w 4 = w 34 := by
    rw [w4, w34]
    exact r2
  have q35 : sc * w 5 = w 35 := by
    rw [w5, w35]
    exact r3
  have q29 : sc * w 6 = w 29 := by
    rw [w6, w29]
    exact r4
  have s026 : wc 0 * wc 26 = 1 := by
    rw [c0, c26]
    exact hTW
  have sT : ‖wc 0‖ = 1 := by
    rw [c0]
    exact hT
  -- one equation
  have key : ∀ e : QPoly, (Norm22.postG e).2 = true → ‖eval w e‖ ≤ ‖sc‖ ^ 2 →
      ‖eval (Function.update wc 1 ((0 : ℕ) : C7))
        (Norm22.sv 1 0 (Norm22.clearW (Norm22.specAF a0 f0 (Norm22.postG e).1)))‖ < 1 :=
    fun e hpost he => one_smallZ hpost hwi hsc0 hsc hL t026 t1 w2 q32 q33 q34 q35 q29 he hom
      hwci hdw c30 c31 s026 sT
  have m2 : (2 : ℕ) ∈ [2, 3, 4] := by simp
  have m3 : (3 : ℕ) ∈ [2, 3, 4] := by simp
  have m4 : (4 : ℕ) ∈ [2, 3, 4] := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [fibGZ_g0, famG_g0]
    exact key _ p0 E0
  · rw [fibGZ_g1, famG_g1]
    exact key _ p1 (EJ 2 m2 f2)
  · rw [fibGZ_g2, famG_g2]
    exact key _ p2 (EJ 3 m3 f3)
  · rw [fibGZ_g3, famG_g3]
    exact key _ p3 (EJ 4 m4 f4)
  · have hu : ‖eval w (famD F)‖ = 1 := by
      rw [hrep.D]
      exact hD
    have hdc : ∀ i, ‖wc i - w i‖ < 1 := by
      intro i
      rw [norm_sub_rev]
      exact hdw i
    have hDc := Dc_unit16 hiD hwi hwci hdc (by rw [c1', c26])
      (by rw [w32]; exact lt_of_le_of_lt bO hsc) (by rw [w33]; exact lt_of_le_of_lt b1 hsc)
      (by rw [w34]; exact lt_of_le_of_lt b2 hsc) (by rw [w35]; exact lt_of_le_of_lt b3 hsc)
      hu ((0 : ℕ) : C7)
    refine Norm22.fib_unit ?_ ?_ ?_ ?_ hDc
    · rw [Function.update_of_ne (by decide : (30 : ℕ) ≠ 1)]
      exact c30
    · rw [Function.update_of_ne (by decide : (31 : ℕ) ≠ 1)]
      exact c31
    · rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
        Function.update_of_ne (by decide : (26 : ℕ) ≠ 1)]
      exact s026
    · rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
      exact sT

/-! ## The census at a place -/

/-- The polynomials of a direction. -/
def dirG4 (H : G4) (c1 c2 c3 c4 : ℕ) : G4 :=
  (((H.map (Norm22.sv 3 c1)).map (Norm22.sv 4 c2)).map (Norm22.sv 5 c3)).map (Norm22.sv 6 c4)

theorem eval_dirG4_0 (w : ℕ → C7) (H : G4) (c1 c2 c3 c4 : ℕ) (h3 : w 3 = (c1 : C7))
    (h4 : w 4 = (c2 : C7)) (h5 : w 5 = (c3 : C7)) (h6 : w 6 = (c4 : C7)) :
    eval w (dirG4 H c1 c2 c3 c4).g0 = eval w H.g0 := by
  have e : (dirG4 H c1 c2 c3 c4).g0 =
      Norm22.sv 6 c4 (Norm22.sv 5 c3 (Norm22.sv 4 c2 (Norm22.sv 3 c1 H.g0))) := rfl
  rw [e, Norm22.eval_sv w 6 c4 _ h6, Norm22.eval_sv w 5 c3 _ h5, Norm22.eval_sv w 4 c2 _ h4,
    Norm22.eval_sv w 3 c1 _ h3]

theorem eval_dirG4_1 (w : ℕ → C7) (H : G4) (c1 c2 c3 c4 : ℕ) (h3 : w 3 = (c1 : C7))
    (h4 : w 4 = (c2 : C7)) (h5 : w 5 = (c3 : C7)) (h6 : w 6 = (c4 : C7)) :
    eval w (dirG4 H c1 c2 c3 c4).g1 = eval w H.g1 := by
  have e : (dirG4 H c1 c2 c3 c4).g1 =
      Norm22.sv 6 c4 (Norm22.sv 5 c3 (Norm22.sv 4 c2 (Norm22.sv 3 c1 H.g1))) := rfl
  rw [e, Norm22.eval_sv w 6 c4 _ h6, Norm22.eval_sv w 5 c3 _ h5, Norm22.eval_sv w 4 c2 _ h4,
    Norm22.eval_sv w 3 c1 _ h3]

theorem eval_dirG4_2 (w : ℕ → C7) (H : G4) (c1 c2 c3 c4 : ℕ) (h3 : w 3 = (c1 : C7))
    (h4 : w 4 = (c2 : C7)) (h5 : w 5 = (c3 : C7)) (h6 : w 6 = (c4 : C7)) :
    eval w (dirG4 H c1 c2 c3 c4).g2 = eval w H.g2 := by
  have e : (dirG4 H c1 c2 c3 c4).g2 =
      Norm22.sv 6 c4 (Norm22.sv 5 c3 (Norm22.sv 4 c2 (Norm22.sv 3 c1 H.g2))) := rfl
  rw [e, Norm22.eval_sv w 6 c4 _ h6, Norm22.eval_sv w 5 c3 _ h5, Norm22.eval_sv w 4 c2 _ h4,
    Norm22.eval_sv w 3 c1 _ h3]

theorem eval_dirG4_3 (w : ℕ → C7) (H : G4) (c1 c2 c3 c4 : ℕ) (h3 : w 3 = (c1 : C7))
    (h4 : w 4 = (c2 : C7)) (h5 : w 5 = (c3 : C7)) (h6 : w 6 = (c4 : C7)) :
    eval w (dirG4 H c1 c2 c3 c4).g3 = eval w H.g3 := by
  have e : (dirG4 H c1 c2 c3 c4).g3 =
      Norm22.sv 6 c4 (Norm22.sv 5 c3 (Norm22.sv 4 c2 (Norm22.sv 3 c1 H.g3))) := rfl
  rw [e, Norm22.eval_sv w 6 c4 _ h6, Norm22.eval_sv w 5 c3 _ h5, Norm22.eval_sv w 4 c2 _ h4,
    Norm22.eval_sv w 3 c1 _ h3]

/-- **A checked direction with `ω = 0`.** -/
theorem dir_soundZ {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) {dual : Bool} {H : G4} {Du : QPoly}
    (h : dirChkZ dual H Du = true) (h0 : ‖eval w H.g0‖ < 1) (h1 : ‖eval w H.g1‖ < 1)
    (h2 : ‖eval w H.g2‖ < 1) (h3 : ‖eval w H.g3‖ < 1) (hT : ‖w 0‖ = 1)
    (hU : ‖eval w (Norm22.unit1 dual)‖ = 1) (hD : ‖eval w Du‖ = 1) :
    ∃ t0 : ℕ, (buildZ (Norm22.badOf dual (sh Du)) (toFP 0 (sh H.g0)) (toFP 0 (sh H.g1))
      (toFP 0 (sh H.g2)) (toFP 0 (sh H.g3))).pt = some t0 ∧ ‖w 0 - (t0 : C7)‖ < 1 := by
  unfold dirChkZ at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨o0, o1⟩, o2⟩, o3⟩, oD⟩, hB⟩ := h
  refine Norm22.chkB_sound hw hB ?_ (Norm22.units_ok oD hT hU hD)
  intro s hs
  rcases List.mem_cons.mp hs with e | hs
  · rw [e, eval_sh _ _ o0]
    exact h0
  rcases List.mem_cons.mp hs with e | hs
  · rw [e, eval_sh _ _ o1]
    exact h1
  rcases List.mem_cons.mp hs with e | hs
  · rw [e, eval_sh _ _ o2]
    exact h2
  rw [List.mem_singleton.mp hs, eval_sh _ _ o3]
  exact h3

/-- The parts of the check of a fibre. -/
theorem fibChkZ_facts {dual : Bool} {G : G4} {Dc : QPoly} {a f : ℕ}
    (h : fibChkZ dual G Dc a f = true) :
    dirsZ1 dual (fibGZ G a f) (Norm22.clearW (Norm22.specAF a f Dc)) = true ∧
      dirsZ2 dual (fibGZ G a f) (Norm22.clearW (Norm22.specAF a f Dc)) = true ∧
      dirsZ3 dual (fibGZ G a f) (Norm22.clearW (Norm22.specAF a f Dc)) = true ∧
      dirsZ4 dual (fibGZ G a f) (Norm22.clearW (Norm22.specAF a f Dc)) = true := by
  have h' : (dirsZ1 dual (fibGZ G a f) (Norm22.clearW (Norm22.specAF a f Dc)) &&
      dirsZ2 dual (fibGZ G a f) (Norm22.clearW (Norm22.specAF a f Dc)) &&
      dirsZ3 dual (fibGZ G a f) (Norm22.clearW (Norm22.specAF a f Dc)) &&
      dirsZ4 dual (fibGZ G a f) (Norm22.clearW (Norm22.specAF a f Dc))) = true := h
  simp only [Bool.and_eq_true] at h'
  exact ⟨h'.1.1.1, h'.1.1.2, h'.1.2, h'.2⟩

/-- **Every normalized direction of a checked fibre is checked.** -/
theorem fibChkZ_dir {dual : Bool} {G : G4} {Dc : QPoly} {a f : ℕ}
    (h : fibChkZ dual G Dc a f = true) {c1 c2 c3 c4 : ℕ} (hc : Norm22.IsDir c1 c2 c3 c4) :
    dirChkZ dual (dirG4 (fibGZ G a f) c1 c2 c3 c4)
      (Norm22.clearW (Norm22.specAF a f Dc)) = true := by
  obtain ⟨h1, h2, h3, h4⟩ := fibChkZ_facts h
  rcases hc with ⟨rfl, hc2, hc3, hc4⟩ | ⟨rfl, rfl, hc3, hc4⟩ | ⟨rfl, rfl, rfl, hc4⟩ |
    ⟨rfl, rfl, rfl, rfl⟩
  · have h1' : ((List.range 7).all fun (x : ℕ) => (List.range 7).all fun (y : ℕ) =>
        (List.range 7).all fun (z : ℕ) =>
          dirChkZ dual (dirG4 (fibGZ G a f) 1 x y z)
            (Norm22.clearW (Norm22.specAF a f Dc))) = true := h1
    exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h1' c2
      (List.mem_range.mpr hc2)) c3 (List.mem_range.mpr hc3)) c4 (List.mem_range.mpr hc4)
  · have h2' : ((List.range 7).all fun (y : ℕ) => (List.range 7).all fun (z : ℕ) =>
        dirChkZ dual (dirG4 (fibGZ G a f) 0 1 y z)
          (Norm22.clearW (Norm22.specAF a f Dc))) = true := h2
    exact List.all_eq_true.mp (List.all_eq_true.mp h2' c3 (List.mem_range.mpr hc3)) c4
      (List.mem_range.mpr hc4)
  · have h3' : ((List.range 7).all fun (z : ℕ) =>
        dirChkZ dual (dirG4 (fibGZ G a f) 0 0 1 z)
          (Norm22.clearW (Norm22.specAF a f Dc))) = true := h3
    exact List.all_eq_true.mp h3' c4 (List.mem_range.mpr hc4)
  · exact h4

/-- The residue of `T` announced by the derivation of a direction of a fibre (or `none`). -/
def ptZ (dual : Bool) (F : Fam16) (a0 f0 c1 c2 c3 c4 : ℕ) : Option ℕ :=
  (buildZ (Norm22.badOf dual (sh (Norm22.clearW (Norm22.specAF a0 f0 (famDc F)))))
    (toFP 0 (sh (dirG4 (fibGZ (famG F) a0 f0) c1 c2 c3 c4).g0))
    (toFP 0 (sh (dirG4 (fibGZ (famG F) a0 f0) c1 c2 c3 c4).g1))
    (toFP 0 (sh (dirG4 (fibGZ (famG F) a0 f0) c1 c2 c3 c4).g2))
    (toFP 0 (sh (dirG4 (fibGZ (famG F) a0 f0) c1 c2 c3 c4).g3))).pt

/-- **The census of Section 16.5 at a place.** Under the hypotheses of `fibre_smallZ`, let the
residues `(c₁, c₂, c₃, c₄)` of the scaled normal coordinates be a normalized direction and let
the fibre `(a₀, f₀)` be checked. Then the derivation of this direction announces a residue `t₀`,
and `T ≡ t₀`. The number `t₀` depends only on the family, the fibre and the direction. -/
theorem normal_dirZ {dual : Bool} {F : Fam16} (hchk : famChk F = true) {a0 f0 : ℕ}
    (hfib : fibChkZ dual (famG F) (famDc F) a0 f0 = true)
    {T W sc z1 z2 z3 z4 th a' f' Om n1 n2 n3 om a b d B C r X Y : C7}
    (hrep : ChartRep16 F (Norm22.wN T W sc z1 z2 z3 z4 th a' f' Om n1 n2 n3) a b d B C r X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1)
    (hU : ∀ w : ℕ → C7, w 0 = T → ‖eval w (Norm22.unit1 dual)‖ = 1) (ha : ‖a'‖ ≤ 1)
    (hf : ‖f'‖ ≤ 1) (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (hom : ‖om‖ < 1) (rO : sc * om = Om)
    (r1 : sc * z1 = n1) (r2 : sc * z2 = n2) (r3 : sc * z3 = n3) (r4 : sc * z4 = th)
    {c1 c2 c3 c4 : ℕ} (ca : ‖a' - (a0 : C7)‖ < 1) (cf : ‖f' - (f0 : C7)‖ < 1)
    (k1 : ‖z1 - (c1 : C7)‖ < 1) (k2 : ‖z2 - (c2 : C7)‖ < 1) (k3 : ‖z3 - (c3 : C7)‖ < 1)
    (k4 : ‖z4 - (c4 : C7)‖ < 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0)
    (hdir : Norm22.IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, ptZ dual F a0 f0 c1 c2 c3 c4 = some t0 ∧ ‖T - (t0 : C7)‖ < 1 := by
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℕ → C7, w0 = Function.update (Norm22.wN T W sc (c1 : C7) (c2 : C7)
      (c3 : C7) (c4 : C7) th (a0 : C7) (f0 : C7) Om n1 n2 n3) 1 ((0 : ℕ) : C7) := ⟨_, rfl⟩
  obtain ⟨s0, s1, s2, s3, sD⟩ := fibre_smallZ hchk hrep hTW hT ha hf hsc0 hsc hom rO r1 r2 r3
    r4 ca cf k1 k2 k3 k4 hD hP1 hPj hw0
  have hW : ‖W‖ = 1 := by
    have h := congrArg norm hTW
    rw [norm_mul, hT, one_mul, norm_one] at h
    exact h
  have hsc1 : ‖sc‖ ≤ 1 := hsc.le
  have z0 : ‖((0 : ℕ) : C7)‖ ≤ 1 := TPoint.norm_nat_le_one 0
  have hw0i : ∀ i, ‖w0 i‖ ≤ 1 := by
    rw [hw0]
    exact Norm22.upd_le z0 (Norm22.wN_le hT.le hW.le hsc1 (TPoint.norm_nat_le_one c1)
      (TPoint.norm_nat_le_one c2) (TPoint.norm_nat_le_one c3) (TPoint.norm_nat_le_one c4)
      ((Norm22.mul_le_sc r4 (int_of_cong k4)).trans hsc1) (TPoint.norm_nat_le_one a0)
      (TPoint.norm_nat_le_one f0) ((Norm22.mul_le_sc rO hom.le).trans hsc1)
      ((Norm22.mul_le_sc r1 (int_of_cong k1)).trans hsc1)
      ((Norm22.mul_le_sc r2 (int_of_cong k2)).trans hsc1)
      ((Norm22.mul_le_sc r3 (int_of_cong k3)).trans hsc1))
  have e0 : w0 0 = T := by
    rw [hw0, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Norm22.wN0]
  have e3 : w0 3 = (c1 : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (3 : ℕ) ≠ 1), Norm22.wN3]
  have e4 : w0 4 = (c2 : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (4 : ℕ) ≠ 1), Norm22.wN4]
  have e5 : w0 5 = (c3 : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (5 : ℕ) ≠ 1), Norm22.wN5]
  have e6 : w0 6 = (c4 : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (6 : ℕ) ≠ 1), Norm22.wN6]
  have hT0 : ‖w0 0‖ = 1 := by
    rw [e0]
    exact hT
  have hres := dir_soundZ hw0i (fibChkZ_dir hfib hdir)
    (by rw [eval_dirG4_0 w0 _ c1 c2 c3 c4 e3 e4 e5 e6]; exact s0)
    (by rw [eval_dirG4_1 w0 _ c1 c2 c3 c4 e3 e4 e5 e6]; exact s1)
    (by rw [eval_dirG4_2 w0 _ c1 c2 c3 c4 e3 e4 e5 e6]; exact s2)
    (by rw [eval_dirG4_3 w0 _ c1 c2 c3 c4 e3 e4 e5 e6]; exact s3) hT0 (hU w0 e0) sD
  rw [e0] at hres
  unfold ptZ
  exact hres

end NahmDR.Sec16
