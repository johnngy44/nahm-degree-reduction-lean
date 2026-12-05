import NahmDR.TPoleGamDefs
import NahmDR.Sec16HPlace

/-!
# Theorem 11.16: the gamma fibres — semantics of the checks

`TPoleGamDefs.lean`: the check `famAllG` of a gamma family is the conjunction of the generic
checks `Sec16.famChkU` and of `fibChkG` (`famAllG_eq`), and `fibChkG` gives, for every direction
`(0, c₂, c₃, c₅, 0)`, the check `Sec16.dirChkH` of the rows `1, 2, 3` with the bound `2` and the
check `endG` of the end (`dirsG_spec`).

`normal_dirG` and `place_rootG` are `Sec16.normal_dirH` and `Sec16.place_rootH` with the check of
the one direction as a hypothesis (instead of the census `Sec16.fibChkH` of all directions): at a
place of the family whose scaled normal coordinates have the residues `c₁, c₂, c₃, c₅, c₆`, the
derivation of the rows `1, 2, 3` ends with a radical `rad`, and `rad(T)` is small.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.FPoly

namespace NahmDR.Sec16

/-! ## The parts of the check -/

/-- `famAllG` is the conjunction of the generic checks and of the census. -/
theorem famAllG_eq (uv : ℕ) (dual : Bool) (αn : ℕ) :
    famAllG uv dual αn = (famChkU uv (famGam αn) &&
      fibChkG αn dual (famGU uv (famGam αn)) (famDc (famGam αn))) :=
  rfl

theorem famChkU_of_allG {uv : ℕ} {dual : Bool} {αn : ℕ} (h : famAllG uv dual αn = true) :
    famChkU uv (famGam αn) = true := by
  rw [famAllG_eq, Bool.and_eq_true] at h
  exact h.1

theorem fibChkG_of_allG {uv : ℕ} {dual : Bool} {αn : ℕ} (h : famAllG uv dual αn = true) :
    fibChkG αn dual (famGU uv (famGam αn)) (famDc (famGam αn)) = true := by
  rw [famAllG_eq, Bool.and_eq_true] at h
  exact h.2

/-- The parts of the check of a fibre. -/
theorem fibChkG_facts {αn : ℕ} {dual : Bool} {G : G4} {Dc : QPoly}
    (h : fibChkG αn dual G Dc = true) :
    phaseChkX dual ss7 (fibGW G 0 0) (Norm22.clearW (Norm22.specAF 0 0 Dc)) = true ∧
      Norm22.varsOK vsNo6 (fibGW G 0 0).g1 = true ∧
      Norm22.varsOK vsNo6 (fibGW G 0 0).g2 = true ∧
      Norm22.varsOK vsNo6 (fibGW G 0 0).g3 = true ∧
      Norm22.varsOK vsNo6 (Norm22.clearW (Norm22.specAF 0 0 Dc)) = true ∧
      dirsG αn dual (Norm22.clearW (Norm22.specAF 0 0 Dc))
        (((fibGW G 0 0).map (Norm22.sv 6 0)).map (Norm22.sv 9 1)) = true := by
  have h' : (phaseChkX dual ss7 (fibGW G 0 0) (Norm22.clearW (Norm22.specAF 0 0 Dc)) &&
      Norm22.varsOK vsNo6 (fibGW G 0 0).g1 && Norm22.varsOK vsNo6 (fibGW G 0 0).g2 &&
      Norm22.varsOK vsNo6 (fibGW G 0 0).g3 &&
      Norm22.varsOK vsNo6 (Norm22.clearW (Norm22.specAF 0 0 Dc)) &&
      dirsG αn dual (Norm22.clearW (Norm22.specAF 0 0 Dc))
        (((fibGW G 0 0).map (Norm22.sv 6 0)).map (Norm22.sv 9 1))) = true := h
  simp only [Bool.and_eq_true] at h'
  exact ⟨h'.1.1.1.1.1, h'.1.1.1.1.2, h'.1.1.1.2, h'.1.1.2, h'.1.2, h'.2⟩

/-- The five scaled coordinates `b, d, B, C, a` fixed, one after the other. -/
theorem fixDir_five (c1 c2 c3 c5 c6 : ℕ) (H : G4) :
    fixDir ssH [c1, c2, c3, c5, c6] H =
      ((((H.map (Norm22.sv 3 c1)).map (Norm22.sv 4 c2)).map (Norm22.sv 5 c3)).map
        (Norm22.sv 7 c5)).map (Norm22.sv 8 c6) :=
  rfl

/-- **A direction `(0, c₂, c₃, c₅, 0)` of a checked fibre**: the check of the rows `1, 2, 3`
with the bound `2`, and the check of the end. -/
theorem dirsG_spec {αn : ℕ} {dual : Bool} {Du : QPoly} {H : G4}
    (h : dirsG αn dual Du H = true) {c2 c3 c5 : ℕ} (h2 : c2 < 7) (h3 : c3 < 7) (h5 : c5 < 7) :
    dirChkH dual (fixDir ssH [0, c2, c3, c5, 0] H) Du 2 = true ∧
      endG αn (buildHG dual (fixDir ssH [0, c2, c3, c5, 0] H) Du).fin = true := by
  have h' : ((List.range 7).all fun (x2 : ℕ) => (List.range 7).all fun (x3 : ℕ) =>
      (List.range 7).all fun (x5 : ℕ) =>
        (dirChkH dual (((((H.map (Norm22.sv 3 0)).map (Norm22.sv 4 x2)).map
            (Norm22.sv 5 x3)).map (Norm22.sv 7 x5)).map (Norm22.sv 8 0)) Du 2 &&
          endG αn (buildHG dual (((((H.map (Norm22.sv 3 0)).map (Norm22.sv 4 x2)).map
            (Norm22.sv 5 x3)).map (Norm22.sv 7 x5)).map (Norm22.sv 8 0)) Du).fin)) = true := h
  have h'' : (dirChkH dual (((((H.map (Norm22.sv 3 0)).map (Norm22.sv 4 c2)).map
        (Norm22.sv 5 c3)).map (Norm22.sv 7 c5)).map (Norm22.sv 8 0)) Du 2 &&
      endG αn (buildHG dual (((((H.map (Norm22.sv 3 0)).map (Norm22.sv 4 c2)).map
        (Norm22.sv 5 c3)).map (Norm22.sv 7 c5)).map (Norm22.sv 8 0)) Du).fin) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h' c2
      (List.mem_range.mpr h2)) c3 (List.mem_range.mpr h3)) c5 (List.mem_range.mpr h5)
  rw [← fixDir_five 0 c2 c3 c5 0 H, Bool.and_eq_true] at h''
  exact h''

/-! ## One checked direction at an abstract point -/

/-- **Lemma 16.1 at a place of a family in the half-shift layout**, at an abstract point, with
the check of the direction `cs` of `b, d, B, C, a` as a hypothesis (`Sec16.normal_dirH` without
the census of all directions): the derivation of the rows `1, 2, 3` ends with a radical `rad`,
and `rad(T)` is small. -/
theorem normal_dirG {dual : Bool} {uv : ℕ} (huv : uv ≠ 0) {F : Fam16}
    {k : ℕ} (hchk : famChkU uv F = true)
    (v1 : Norm22.varsOK vsNo6 (fibGW (famGU uv F) 0 0).g1 = true)
    (v2 : Norm22.varsOK vsNo6 (fibGW (famGU uv F) 0 0).g2 = true)
    (v3 : Norm22.varsOK vsNo6 (fibGW (famGU uv F) 0 0).g3 = true)
    (vD : Norm22.varsOK vsNo6 (Norm22.clearW (Norm22.specAF 0 0 (famDc F))) = true)
    {w wc : ℕ → C7} {sc om a b d B C r X Y : C7}
    (hrep : ChartRep16 F w a b d B C r X Y)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (hom : ‖om‖ ≤ 1)
    (hL : ∀ i ∈ L2X ex7, ‖w i‖ ≤ ‖sc‖) (h026 : w 0 * w 26 = 1) (h1 : w 1 = w 26)
    (h2 : w 2 = sc) (h32 : sc * om = w 32) (h33 : sc * w 3 = w 33) (h34 : sc * w 4 = w 34)
    (h35 : sc * w 5 = w 35) (h29 : sc * w 6 = w 29) (hex : ∀ p ∈ ex7, sc * w p.2 = w p.1)
    (hu : w 36 = (uv : C7))
    (hwc : ∀ i, ‖wc i‖ ≤ 1) (hd : ∀ i, ‖w i - wc i‖ < 1) (hc1 : wc 1 = wc 26)
    (hc30 : wc 30 = ((0 : ℕ) : C7)) (hc31 : wc 31 = ((0 : ℕ) : C7)) (hc026 : wc 0 * wc 26 = 1)
    (hcT : ‖wc 0‖ = 1) (hU : ∀ v : ℕ → C7, v 0 = wc 0 → ‖eval v (Norm22.unit1 dual)‖ = 1)
    (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0)
    {cs : List ℕ}
    (hchkd : dirChkH dual (fixDir ssH cs (((fibGW (famGU uv F) 0 0).map (Norm22.sv 6 0)).map
      (Norm22.sv 9 1))) (Norm22.clearW (Norm22.specAF 0 0 (famDc F))) k = true)
    (hres : ∀ q ∈ ssH.zip cs, wc q.1 = (q.2 : C7)) (hc9 : wc 9 = ((1 : ℕ) : C7)) :
    ∃ rad : FPoly.FP, finH dual uv F cs = some rad ∧ rad.length ≤ k + 1 ∧
      fzero rad = false ∧ ‖hornerC (wc 0) rad‖ < 1 := by
  obtain ⟨-, s1, s2, s3, sD⟩ := fibre_smallU huv hchk hrep hw hsc0 hsc hom hL h026 h1 h2 h32
    h33 h34 h35 h29 hex hu hwc hd hc1 hc30 hc31 hc026 hcT hD hP1 hPj
  -- the point with `ω` at `x₁` and `x₆ = 0`
  obtain ⟨w1, hw1⟩ : ∃ w1 : ℕ → C7, w1 = Function.update wc 1 om := ⟨_, rfl⟩
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℕ → C7, w0 = Function.update w1 6 ((0 : ℕ) : C7) := ⟨_, rfl⟩
  rw [← hw1] at s1 s2 s3 sD
  have hw1i : ∀ i, ‖w1 i‖ ≤ 1 := by
    rw [hw1]
    exact Norm22.upd_le hom hwc
  have hw0i : ∀ i, ‖w0 i‖ ≤ 1 := by
    rw [hw0]
    exact Norm22.upd_le (TPoint.norm_nat_le_one 0) hw1i
  have e0 : w0 0 = wc 0 := by
    rw [hw0, Function.update_of_ne (by decide : (0 : ℕ) ≠ 6), hw1,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
  have hT0 : ‖w0 0‖ = 1 := by
    rw [e0]
    exact hcT
  have agree : ∀ k ∈ vsNo6, w1 k = w0 k := by
    intro k hk
    have hk6 : k ≠ 6 := of_decide_eq_true (List.mem_filter.mp hk).2
    rw [hw0, Function.update_of_ne hk6]
  -- the rows 1–3 and `D` at the point with `x₆ = 0`
  set H := fibGW (famGU uv F) 0 0 with hH
  have t1 : ‖eval w0 H.g1‖ < 1 := by
    rw [← Norm22.eval_congr_vars vsNo6 _ v1 agree]
    exact s1
  have t2 : ‖eval w0 H.g2‖ < 1 := by
    rw [← Norm22.eval_congr_vars vsNo6 _ v2 agree]
    exact s2
  have t3 : ‖eval w0 H.g3‖ < 1 := by
    rw [← Norm22.eval_congr_vars vsNo6 _ v3 agree]
    exact s3
  have tD : ‖eval w0 (Norm22.clearW (Norm22.specAF 0 0 (famDc F)))‖ = 1 := by
    rw [← Norm22.eval_congr_vars vsNo6 _ vD agree]
    exact sD
  -- the direction
  have hres0 : ∀ q ∈ ssH.zip cs, w0 q.1 = (q.2 : C7) := by
    intro q hq
    have hq1 := (List.of_mem_zip hq).1
    have n1' : q.1 ≠ 1 := by
      intro e
      rw [e] at hq1
      exact absurd hq1 (by decide)
    have n6' : q.1 ≠ 6 := by
      intro e
      rw [e] at hq1
      exact absurd hq1 (by decide)
    rw [hw0, Function.update_of_ne n6', hw1, Function.update_of_ne n1']
    exact hres q hq
  have e9 : w0 9 = ((1 : ℕ) : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (9 : ℕ) ≠ 6), hw1,
      Function.update_of_ne (by decide : (9 : ℕ) ≠ 1)]
    exact hc9
  have e6 : w0 6 = ((0 : ℕ) : C7) := by rw [hw0, Function.update_self]
  have ev : ∀ p : QPoly,
      eval w0 (fixQ ssH cs (Norm22.sv 9 1 (Norm22.sv 6 0 p))) = eval w0 p := by
    intro p
    rw [eval_fixQ w0 ssH cs _ hres0, Norm22.eval_sv w0 9 1 _ e9, Norm22.eval_sv w0 6 0 _ e6]
  obtain ⟨-, g1, g2, g3⟩ := fixDir_g ssH cs ((H.map (Norm22.sv 6 0)).map (Norm22.sv 9 1))
  obtain ⟨rad, h1', h2', h3', h4'⟩ := dir_soundH hw0i hchkd
    (by rw [g1, G4.map_g1, G4.map_g1, ev]; exact t1)
    (by rw [g2, G4.map_g2, G4.map_g2, ev]; exact t2)
    (by rw [g3, G4.map_g3, G4.map_g3, ev]; exact t3) hT0 (hU w0 e0) tD
  rw [eval_polyT, e0] at h4'
  refine ⟨rad, ?_, h2', h3', h4'⟩
  unfold finH
  exact h1'

/-! ## One checked direction at a place -/

/-- **Lemma 16.1 at a place of a family in the half-shift layout**, with the check of the
direction as a hypothesis (`Sec16.place_rootH` without the census of all directions): the six
normal coordinates are at most `‖uv‖`; the residues of `n₁, n₂, n₃, f', a'` divided by `uv` are
`c₁, c₂, c₃, c₅, c₆`. The derivation of the rows `1, 2, 3` ends with a radical `rad` with
`rad(T)` small. -/
theorem place_rootG {dual : Bool} {uv : ℕ} (huv : uv ≠ 0) (hu1 : ‖(uv : C7)‖ < 1) {F : Fam16}
    {k : ℕ} (hchk : famChkU uv F = true)
    (hph : phaseChkX dual ss7 (fibGW (famGU uv F) 0 0)
      (Norm22.clearW (Norm22.specAF 0 0 (famDc F))) = true)
    (v1 : Norm22.varsOK vsNo6 (fibGW (famGU uv F) 0 0).g1 = true)
    (v2 : Norm22.varsOK vsNo6 (fibGW (famGU uv F) 0 0).g2 = true)
    (v3 : Norm22.varsOK vsNo6 (fibGW (famGU uv F) 0 0).g3 = true)
    (vD : Norm22.varsOK vsNo6 (Norm22.clearW (Norm22.specAF 0 0 (famDc F))) = true)
    {T W th a' f' Om n1 n2 n3 a b d B C r X Y : C7}
    (hrep : ∀ s v1 v2 v3 v4 v5 v6 v7 : C7,
      ChartRep16 F (wH T W s v1 v2 v3 v4 th a' f' Om n1 n2 n3 v5 v6 v7 (uv : C7))
        a b d B C r X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1)
    (hU : ∀ v : ℕ → C7, v 0 = T → ‖eval v (Norm22.unit1 dual)‖ = 1) (hOm : ‖Om‖ < 1)
    (b1 : ‖n1‖ ≤ ‖(uv : C7)‖) (b2 : ‖n2‖ ≤ ‖(uv : C7)‖) (b3 : ‖n3‖ ≤ ‖(uv : C7)‖)
    (b4 : ‖th‖ ≤ ‖(uv : C7)‖) (b5 : ‖f'‖ ≤ ‖(uv : C7)‖) (b6 : ‖a'‖ ≤ ‖(uv : C7)‖)
    {c1 c2 c3 c5 c6 : ℕ} (k1 : ‖n1 / (uv : C7) - (c1 : C7)‖ < 1)
    (k2 : ‖n2 / (uv : C7) - (c2 : C7)‖ < 1) (k3 : ‖n3 / (uv : C7) - (c3 : C7)‖ < 1)
    (k5 : ‖f' / (uv : C7) - (c5 : C7)‖ < 1) (k6 : ‖a' / (uv : C7) - (c6 : C7)‖ < 1)
    (hchkd : dirChkH dual (fixDir ssH [c1, c2, c3, c5, c6] (((fibGW (famGU uv F) 0 0).map
      (Norm22.sv 6 0)).map (Norm22.sv 9 1))) (Norm22.clearW (Norm22.specAF 0 0 (famDc F))) k =
        true)
    (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0) :
    ∃ rad : FPoly.FP, finH dual uv F [c1, c2, c3, c5, c6] = some rad ∧
      rad.length ≤ k + 1 ∧ fzero rad = false ∧ ‖hornerC T rad‖ < 1 := by
  have hW : ‖W‖ = 1 := by
    have h := congrArg norm hTW
    rw [norm_mul, hT, one_mul, norm_one] at h
    exact h
  have hOs := phaseAH huv hchk hph hrep hTW hT hU hOm b1 b2 b3 b4 b5 b6 hD hP1 hPj
  set s : C7 := (uv : C7) with hsd
  have hs0 : s ≠ 0 := Nat.cast_ne_zero.mpr huv
  have n0 : ‖((0 : ℕ) : C7)‖ ≤ 1 := TPoint.norm_nat_le_one 0
  have n1' : ‖((1 : ℕ) : C7)‖ ≤ 1 := TPoint.norm_nat_le_one 1
  have nl : ∀ n : ℕ, ‖(n : C7)‖ ≤ 1 := TPoint.norm_nat_le_one
  have sm : ∀ n : C7, ‖n‖ ≤ ‖s‖ → ‖n‖ < 1 := fun n hn => lt_of_le_of_lt hn hu1
  have dI : ∀ n : C7, ‖n‖ ≤ ‖s‖ → ‖n / s‖ ≤ 1 := fun n hn => div_int hs0 hn
  have hom : ‖Om / s‖ ≤ 1 := dI Om hOs
  have i1 := int_of_cong k1
  have i2 := int_of_cong k2
  have i3 := int_of_cong k3
  have i5 := int_of_cong k5
  have i6 := int_of_cong k6
  have hres : ∀ q ∈ ssH.zip [c1, c2, c3, c5, c6],
      wH T W s (c1 : C7) (c2 : C7) (c3 : C7) (th / s) th ((0 : ℕ) : C7) ((0 : ℕ) : C7) Om n1
        n2 n3 (c5 : C7) (c6 : C7) ((1 : ℕ) : C7) s q.1 = (q.2 : C7) := by
    intro q hq
    have e : ssH.zip [c1, c2, c3, c5, c6] = [(3, c1), (4, c2), (5, c3), (7, c5), (8, c6)] := rfl
    rw [e] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact wH3 ..
    · exact wH4 ..
    · exact wH5 ..
    · exact wH7 ..
    · exact wH8 ..
  have hnd := normal_dirG (dual := dual) (om := Om / s) (cs := [c1, c2, c3, c5, c6]) huv hchk v1 v2
    v3 vD
    (hrep s (n1 / s) (n2 / s) (n3 / s) (th / s) (f' / s) (a' / s) ((1 : ℕ) : C7))
    (wH_le hT.le hW.le hu1.le (dI n1 b1) (dI n2 b2) (dI n3 b3) (dI th b4) (sm th b4).le
      (sm a' b6).le (sm f' b5).le hOm.le (sm n1 b1).le (sm n2 b2).le (sm n3 b3).le (dI f' b5)
      (dI a' b6) n1' hu1.le)
    hs0 hu1 hom
    (hL_H b4 hOs b1 b2 b3 b5 b6 le_rfl)
    (by rw [wH0, wH26]; exact hTW) (by rw [wH1, wH26]) (wH2 ..)
    (by rw [wH32]; exact Norm22.sc_div hs0)
    (by rw [wH3, wH33]; exact Norm22.sc_div hs0) (by rw [wH4, wH34]; exact Norm22.sc_div hs0)
    (by rw [wH5, wH35]; exact Norm22.sc_div hs0) (by rw [wH6, wH29]; exact Norm22.sc_div hs0)
    (hex_H hs0 (by rw [Nat.cast_one, mul_one])) (wH36 ..)
    (wH_le hT.le hW.le hu1.le (nl c1) (nl c2) (nl c3) (dI th b4) (sm th b4).le n0 n0 hOm.le
      (sm n1 b1).le (sm n2 b2).le (sm n3 b3).le (nl c5) (nl c6) n1' hu1.le)
    (wH_sub_lt (Norm22.nself T) (Norm22.nself W) (Norm22.nself s) k1 k2 k3 (Norm22.nself _)
      (Norm22.nself th) (sub0_lt (sm a' b6)) (sub0_lt (sm f' b5)) (Norm22.nself Om)
      (Norm22.nself n1) (Norm22.nself n2) (Norm22.nself n3) k5 k6 (Norm22.nself _)
      (Norm22.nself s))
    (by rw [wH1, wH26]) (wH30 ..) (wH31 ..) (by rw [wH0, wH26]; exact hTW)
    (by rw [wH0]; exact hT) (fun v hv => hU v (by rw [hv, wH0])) hD hP1 hPj hchkd hres
    (wH9 ..)
  obtain ⟨rad, h1, h2, h3, h4⟩ := hnd
  rw [wH0] at h4
  exact ⟨rad, h1, h2, h3, h4⟩

end NahmDR.Sec16
