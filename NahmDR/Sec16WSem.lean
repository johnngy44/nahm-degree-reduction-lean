import NahmDR.Sec16W
import NahmDR.Sec16Sem
import NahmDR.Kap14
import NahmDR.Norm22Fam

/-!
# Lemma 16.1 at a place

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 16.2,
Lemma 16.1. The census of `Sec16W.lean` at a place: the point of the chart represents the place,
the normal coordinates are `sc` times integral numbers `z₁, …, z₄`, and the transverse coordinate
`Ω = Y - Y_c(T)` is small.

* `fibre_smallW`: with `Ω = sc ω`, `‖ω‖ ≤ 1`, the four polynomials of the fibre are small, and
  `D` is a unit, at the residue point (the kept parameters and the `zᵢ` replaced by their
  residues, `ω` kept).
* `phaseW`: if `Ω` is the scale and the `zᵢ` are small, the check of phase A gives a
  contradiction. So `‖Ω‖ ≤ ‖sc‖` (`place_rootW`).
* `normal_dirW`, `place_rootW`: for a normalized direction the derivation ends with a radical
  `rad` (the same for all places with the same parameters), and `rad(T)` is small.
* `hornerC`, `eval_polyT`, `RK_hornerC`, `card_le_roots`: the residue of `T` is a root of `rad`
  over the residue field, and a set of such residues has at most `deg rad` elements.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.FPoly

namespace NahmDR.Sec16

/-! ## Unfolding -/

theorem fibGW_g0 (G : G4) (a f : ℕ) :
    (fibGW G a f).g0 = Norm22.clearW (Norm22.specAF a f G.g0) := by
  unfold fibGW G4.map
  with_reducible rfl

theorem fibGW_g1 (G : G4) (a f : ℕ) :
    (fibGW G a f).g1 = Norm22.clearW (Norm22.specAF a f G.g1) := by
  unfold fibGW G4.map
  with_reducible rfl

theorem fibGW_g2 (G : G4) (a f : ℕ) :
    (fibGW G a f).g2 = Norm22.clearW (Norm22.specAF a f G.g2) := by
  unfold fibGW G4.map
  with_reducible rfl

theorem fibGW_g3 (G : G4) (a f : ℕ) :
    (fibGW G a f).g3 = Norm22.clearW (Norm22.specAF a f G.g3) := by
  unfold fibGW G4.map
  with_reducible rfl

theorem G4.map_g0 (f : QPoly → QPoly) (G : G4) : (G.map f).g0 = f G.g0 := rfl

theorem G4.map_g1 (f : QPoly → QPoly) (G : G4) : (G.map f).g1 = f G.g1 := rfl

theorem G4.map_g2 (f : QPoly → QPoly) (G : G4) : (G.map f).g2 = f G.g2 := rfl

theorem G4.map_g3 (f : QPoly → QPoly) (G : G4) : (G.map f).g3 = f G.g3 := rfl

/-! ## The fibre with the transverse coordinate -/

/-- **The polynomials of the fibre at the residue point.** The point of the chart represents the
place, the small coordinates are `sc` times integral numbers `ω, z₁, …, z₄`, and the place
satisfies `Ψ₁ = r D³`, `Ψ₂ = Ψ₃ = Ψ₄ = 0`. Replace the kept parameters and the `zᵢ` by their
residues: at this point `wz` (with `ω` at the place `1`) the four polynomials of the fibre are
small and `D` is a unit. -/
theorem fibre_smallW {F : Fam16} (hchk : famChk F = true)
    {T W sc z1 z2 z3 z4 th a' f' Om n1 n2 n3 om a b d B C r X Y : C7}
    (hrep : ChartRep16 F (Norm22.wN T W sc z1 z2 z3 z4 th a' f' Om n1 n2 n3) a b d B C r X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1) (ha : ‖a'‖ ≤ 1) (hf : ‖f'‖ ≤ 1) (hsc0 : sc ≠ 0)
    (hsc : ‖sc‖ < 1) (hom : ‖om‖ ≤ 1) (rO : sc * om = Om) (r1 : sc * z1 = n1)
    (r2 : sc * z2 = n2) (r3 : sc * z3 = n3) (r4 : sc * z4 = th) {a0 f0 c1 c2 c3 c4 : ℕ}
    (ca : ‖a' - (a0 : C7)‖ < 1) (cf : ‖f' - (f0 : C7)‖ < 1) (k1 : ‖z1 - (c1 : C7)‖ < 1)
    (k2 : ‖z2 - (c2 : C7)‖ < 1) (k3 : ‖z3 - (c3 : C7)‖ < 1) (k4 : ‖z4 - (c4 : C7)‖ < 1)
    (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0)
    {wz : ℕ → C7} (hwz : wz = Function.update (Norm22.wN T W sc (c1 : C7) (c2 : C7) (c3 : C7)
      (c4 : C7) th (a0 : C7) (f0 : C7) Om n1 n2 n3) 1 om) :
    ‖eval wz (fibGW (famG F) a0 f0).g0‖ < 1 ∧ ‖eval wz (fibGW (famG F) a0 f0).g1‖ < 1 ∧
      ‖eval wz (fibGW (famG F) a0 f0).g2‖ < 1 ∧ ‖eval wz (fibGW (famG F) a0 f0).g3‖ < 1 ∧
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
  have bO : ‖Om‖ ≤ ‖sc‖ := Norm22.mul_le_sc rO hom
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
      ‖eval (Function.update wc 1 om)
        (Norm22.clearW (Norm22.specAF a0 f0 (Norm22.postG e).1))‖ < 1 :=
    fun e hpost he => Norm22.one_small hpost hwi hsc0 hsc hL t026 t1 w2 q32 q33 q34 q35 q29 he hom
      hwci hdw c30 c31 s026 sT
  have m2 : (2 : ℕ) ∈ [2, 3, 4] := by simp
  have m3 : (3 : ℕ) ∈ [2, 3, 4] := by simp
  have m4 : (4 : ℕ) ∈ [2, 3, 4] := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [fibGW_g0, famG_g0]
    exact key _ p0 E0
  · rw [fibGW_g1, famG_g1]
    exact key _ p1 (EJ 2 m2 f2)
  · rw [fibGW_g2, famG_g2]
    exact key _ p2 (EJ 3 m3 f3)
  · rw [fibGW_g3, famG_g3]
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
      hu om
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


/-! ## The derivations at a point -/

/-- **A checked derivation with a radical end**: the end is a radical `rad` of degree at most
`k`, and `rad(w)` is small. -/
theorem chkW_sound {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) {bt : BuiltW} {k : ℕ} {S U : List QPoly}
    (h : chkW bt k S U = true) (hS : ∀ s ∈ S, ‖eval w s‖ < 1) (hU : ∀ u ∈ U, ‖eval w u‖ = 1) :
    ∃ rad : FPoly.FP, bt.fin = some rad ∧ rad.length ≤ k + 1 ∧ fzero rad = false ∧
      ‖eval w (polyT rad)‖ < 1 := by
  unfold chkW at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h2⟩ := h
  generalize hr : run nvB bt.steps S U = o at h2
  cases o with
  | none => exact absurd h2 Bool.false_ne_true
  | some SU =>
    obtain ⟨S', U'⟩ := SU
    generalize hf : bt.fin = fin at h2
    cases fin with
    | none =>
      have h4 : decide (const nvB 1 ∈ S') = true := h2
      exact (run_empty hw hr hS hU (of_decide_eq_true h4)).elim
    | some rad =>
      have h4 : (decide (rad.length ≤ k + 1) && !fzero rad && decide (polyT rad ∈ S')) =
          true := h2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h4
      obtain ⟨⟨hl, hz⟩, hm⟩ := h4
      exact ⟨rad, rfl, of_decide_eq_true hl, hz,
        (run_sound nvB hw bt.steps S U S' U' hr hS hU).1 _ (of_decide_eq_true hm)⟩

/-- **A checked direction.** -/
theorem dir_soundW {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) {dual : Bool} {H : G4} {Du : QPoly}
    {k : ℕ} (h : dirChkW dual H Du k = true) (h0 : ‖eval w H.g0‖ < 1) (h1 : ‖eval w H.g1‖ < 1)
    (h2 : ‖eval w H.g2‖ < 1) (h3 : ‖eval w H.g3‖ < 1) (hT : ‖w 0‖ = 1)
    (hU : ‖eval w (Norm22.unit1 dual)‖ = 1) (hD : ‖eval w Du‖ = 1) :
    ∃ rad : FPoly.FP, (buildWG dual H Du).fin = some rad ∧ rad.length ≤ k + 1 ∧ fzero rad = false ∧
      ‖eval w (polyT rad)‖ < 1 := by
  unfold dirChkW at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨o0, o1⟩, o2⟩, o3⟩, oD⟩, hB⟩ := h
  refine chkW_sound hw hB ?_ (Norm22.units_ok oD hT hU hD)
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

/-- **Phase A at a point**: the four polynomials at `ω = 1`, `ν = 0` cannot all be small. -/
theorem phase_soundW {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) {dual : Bool} {H : G4} {Du : QPoly}
    (h : phaseChkW dual H Du = true) (h0 : ‖eval w (H.map Norm22.specOne).g0‖ < 1)
    (h1 : ‖eval w (H.map Norm22.specOne).g1‖ < 1) (h2 : ‖eval w (H.map Norm22.specOne).g2‖ < 1)
    (h3 : ‖eval w (H.map Norm22.specOne).g3‖ < 1) (hT : ‖w 0‖ = 1)
    (hU : ‖eval w (Norm22.unit1 dual)‖ = 1) (hD : ‖eval w Du‖ = 1) : False := by
  unfold phaseChkW at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨o0, o1⟩, o2⟩, o3⟩, oD⟩, hpt⟩, hB⟩ := h
  have hS : ∀ s ∈ [sh (H.map Norm22.specOne).g0, sh (H.map Norm22.specOne).g1,
      sh (H.map Norm22.specOne).g2, sh (H.map Norm22.specOne).g3], ‖eval w s‖ < 1 := by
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
  obtain ⟨t0, ht0, -⟩ := Norm22.chkB_sound hw hB hS (Norm22.units_ok oD hT hU hD)
  rw [of_decide_eq_true hpt] at ht0
  exact Option.some_ne_none t0 ht0.symm

/-- The parts of the check of a fibre. -/
theorem fibChkW_facts {dual : Bool} {G : G4} {Dc : QPoly} {a f k : ℕ}
    (h : fibChkW dual G Dc a f k = true) :
    phaseChkW dual (fibGW G a f) (Norm22.clearW (Norm22.specAF a f Dc)) = true ∧
      dirsW1 dual (fibGW G a f) (Norm22.clearW (Norm22.specAF a f Dc)) k = true ∧
      dirsW2 dual (fibGW G a f) (Norm22.clearW (Norm22.specAF a f Dc)) k = true ∧
      dirsW3 dual (fibGW G a f) (Norm22.clearW (Norm22.specAF a f Dc)) k = true ∧
      dirsW4 dual (fibGW G a f) (Norm22.clearW (Norm22.specAF a f Dc)) k = true := by
  have h' : (phaseChkW dual (fibGW G a f) (Norm22.clearW (Norm22.specAF a f Dc)) &&
      dirsW1 dual (fibGW G a f) (Norm22.clearW (Norm22.specAF a f Dc)) k &&
      dirsW2 dual (fibGW G a f) (Norm22.clearW (Norm22.specAF a f Dc)) k &&
      dirsW3 dual (fibGW G a f) (Norm22.clearW (Norm22.specAF a f Dc)) k &&
      dirsW4 dual (fibGW G a f) (Norm22.clearW (Norm22.specAF a f Dc)) k) = true := h
  simp only [Bool.and_eq_true] at h'
  exact ⟨h'.1.1.1.1, h'.1.1.1.2, h'.1.1.2, h'.1.2, h'.2⟩

/-- **Every normalized direction of a checked fibre is checked.** -/
theorem fibChkW_dir {dual : Bool} {G : G4} {Dc : QPoly} {a f k : ℕ}
    (h : fibChkW dual G Dc a f k = true) {c1 c2 c3 c4 : ℕ} (hc : Norm22.IsDir c1 c2 c3 c4) :
    dirChkW dual (dirG4 (fibGW G a f) c1 c2 c3 c4)
      (Norm22.clearW (Norm22.specAF a f Dc)) k = true := by
  obtain ⟨-, h1, h2, h3, h4⟩ := fibChkW_facts h
  rcases hc with ⟨rfl, hc2, hc3, hc4⟩ | ⟨rfl, rfl, hc3, hc4⟩ | ⟨rfl, rfl, rfl, hc4⟩ |
    ⟨rfl, rfl, rfl, rfl⟩
  · have h1' : ((List.range 7).all fun (x : ℕ) => (List.range 7).all fun (y : ℕ) =>
        (List.range 7).all fun (z : ℕ) =>
          dirChkW dual (dirG4 (fibGW G a f) 1 x y z)
            (Norm22.clearW (Norm22.specAF a f Dc)) k) = true := h1
    exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h1' c2
      (List.mem_range.mpr hc2)) c3 (List.mem_range.mpr hc3)) c4 (List.mem_range.mpr hc4)
  · have h2' : ((List.range 7).all fun (y : ℕ) => (List.range 7).all fun (z : ℕ) =>
        dirChkW dual (dirG4 (fibGW G a f) 0 1 y z)
          (Norm22.clearW (Norm22.specAF a f Dc)) k) = true := h2
    exact List.all_eq_true.mp (List.all_eq_true.mp h2' c3 (List.mem_range.mpr hc3)) c4
      (List.mem_range.mpr hc4)
  · have h3' : ((List.range 7).all fun (z : ℕ) =>
        dirChkW dual (dirG4 (fibGW G a f) 0 0 1 z)
          (Norm22.clearW (Norm22.specAF a f Dc)) k) = true := h3
    exact List.all_eq_true.mp h3' c4 (List.mem_range.mpr hc4)
  · exact h4

/-- The census of a list of fibres contains the check of each. -/
theorem fibChkW_of_census {dual : Bool} {G : G4} {Dc : QPoly} {fibs : List (ℕ × ℕ × ℕ)}
    (h : censusW dual G Dc fibs = true) {a f k : ℕ} (hmem : (a, f, k) ∈ fibs) :
    fibChkW dual G Dc a f k = true := by
  have h' : (fibs.all fun (e : ℕ × ℕ × ℕ) => fibChkW dual G Dc e.1 e.2.1 e.2.2) = true := h
  exact List.all_eq_true.mp h' (a, f, k) hmem

/-- `famAllW` is the conjunction of the generic checks and of the census. -/
theorem famAllW_eq (dual : Bool) (F : Fam16) (fibs : List (ℕ × ℕ × ℕ)) :
    famAllW dual F fibs = (famChk F && censusW dual (famG F) (famDc F) fibs) := rfl

theorem famChk_of_allW {dual : Bool} {F : Fam16} {fibs : List (ℕ × ℕ × ℕ)}
    (h : famAllW dual F fibs = true) : famChk F = true := by
  rw [famAllW_eq, Bool.and_eq_true] at h
  exact h.1

theorem fibChkW_of_allW {dual : Bool} {F : Fam16} {fibs : List (ℕ × ℕ × ℕ)}
    (h : famAllW dual F fibs = true) {a f k : ℕ} (hmem : (a, f, k) ∈ fibs) :
    fibChkW dual (famG F) (famDc F) a f k = true := by
  rw [famAllW_eq, Bool.and_eq_true] at h
  exact fibChkW_of_census h.2 hmem

/-! ## The values of the end -/

/-- `∑ cₖ xᵏ`, with the natural representatives of the coefficients. -/
def hornerC (x : C7) : FPoly.FP → C7
  | [] => 0
  | c :: l => ((c.val : ℕ) : C7) + x * hornerC x l

theorem monAt0 (k : ℕ) : monAt 0 k = [k, 0] := rfl

theorem eval_polyTAux (w : ℕ → C7) : ∀ (l : FPoly.FP) (k : ℕ),
    eval w (polyTAux k l) = w 0 ^ k * hornerC (w 0) l
  | [], k => by
    show (0 : C7) = w 0 ^ k * 0
    rw [mul_zero]
  | c :: l, k => by
    have e : evalMon w (monAt 0 k) = w 0 ^ k := by
      rw [monAt0]
      simp [evalMon, evalMonAux]
    have ih := eval_polyTAux w l (k + 1)
    show algebraMap ℚ C7 (((c.val : ℕ) : ℚ)) * evalMon w (monAt 0 k) +
        eval w (polyTAux (k + 1) l) = w 0 ^ k * (((c.val : ℕ) : C7) + w 0 * hornerC (w 0) l)
    rw [ih, e, algebraMap_F, Rat.cast_natCast]
    ring

theorem eval_polyT (w : ℕ → C7) (l : FPoly.FP) : eval w (polyT l) = hornerC (w 0) l := by
  rw [polyT, eval_polyTAux, pow_zero, one_mul]

/-- **The residue of the end.** -/
theorem RK_hornerC {x : Kap14.κ7} {X : C7} (rX : Kap14.RK x X) :
    ∀ l : FPoly.FP, Kap14.RK (BPoly.ev1 Kap14.φκ x l) (hornerC X l)
  | [] => by
    rw [BPoly.ev1_nil]
    exact Kap14.RK.zero
  | c :: l => by
    rw [BPoly.ev1_cons]
    have hc : Kap14.RK (Kap14.φκ c) (((c.val : ℕ) : C7)) := by
      have h := Kap14.RK.φnat c.val
      rwa [ZMod.natCast_zmod_val] at h
    exact hc.add (rX.mul (RK_hornerC rX l))

open Classical in
/-- **At most `deg g` roots.** -/
theorem card_le_roots {g : FPoly.FP} (hz : fzero g = false) (S : Finset Kap14.κ7)
    (hS : ∀ t ∈ S, BPoly.ev1 Kap14.φκ t g = 0) : S.card ≤ g.length - 1 := by
  have hinj : Function.Injective Kap14.φκ := ZMod.castHom_injective Kap14.κ7
  have hne : (FPoly.toPoly g).map Kap14.φκ ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr (FPoly.toPoly_ne_zero hz)
  calc S.card ≤ ((FPoly.toPoly g).map Kap14.φκ).roots.toFinset.card := by
        apply Finset.card_le_card
        intro t ht
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
          Polynomial.eval_map]
        exact hS t ht
    _ ≤ ((FPoly.toPoly g).map Kap14.φκ).roots.card := Multiset.toFinset_card_le _
    _ ≤ ((FPoly.toPoly g).map Kap14.φκ).natDegree := Polynomial.card_roots' _
    _ ≤ (FPoly.toPoly g).natDegree := by apply Polynomial.natDegree_map_le
    _ ≤ g.length - 1 := FPoly.natDegree_toPoly_le _

/-- A small value of the end: the residue is a root. -/
theorem root_of_small {g : FPoly.FP} {T : C7} (hT : ‖T‖ ≤ 1) (h : ‖hornerC T g‖ < 1) :
    BPoly.ev1 Kap14.φκ (Kap14.res T) g = 0 :=
  (RK_hornerC (Kap14.RK_res hT) g).eq_zero_iff.mpr h

/-! ## The census at a place -/

/-- The end announced by the derivation of a direction of a fibre (or `none`). -/
def finW (dual : Bool) (F : Fam16) (a0 f0 c1 c2 c3 c4 : ℕ) : Option FPoly.FP :=
  (buildWG dual (dirG4 (fibGW (famG F) a0 f0) c1 c2 c3 c4)
    (Norm22.clearW (Norm22.specAF a0 f0 (famDc F)))).fin

/-- **The census of Lemma 16.1 at a place.** Under the hypotheses of `fibre_smallW`, let the
residues `(c₁, c₂, c₃, c₄)` of the scaled normal coordinates be a normalized direction and let the
fibre `(a₀, f₀)` be checked. Then the derivation of this direction ends with a radical `rad` of
degree at most `k` (`finW`, which depends only on the family, the fibre and the direction), and
`rad(T)` is small. -/
theorem normal_dirW {dual : Bool} {F : Fam16} (hchk : famChk F = true) {a0 f0 k : ℕ}
    (hfib : fibChkW dual (famG F) (famDc F) a0 f0 k = true)
    {T W sc z1 z2 z3 z4 th a' f' Om n1 n2 n3 om a b d B C r X Y : C7}
    (hrep : ChartRep16 F (Norm22.wN T W sc z1 z2 z3 z4 th a' f' Om n1 n2 n3) a b d B C r X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1)
    (hU : ∀ w : ℕ → C7, w 0 = T → ‖eval w (Norm22.unit1 dual)‖ = 1) (ha : ‖a'‖ ≤ 1)
    (hf : ‖f'‖ ≤ 1) (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (hom : ‖om‖ ≤ 1) (rO : sc * om = Om)
    (r1 : sc * z1 = n1) (r2 : sc * z2 = n2) (r3 : sc * z3 = n3) (r4 : sc * z4 = th)
    {c1 c2 c3 c4 : ℕ} (ca : ‖a' - (a0 : C7)‖ < 1) (cf : ‖f' - (f0 : C7)‖ < 1)
    (k1 : ‖z1 - (c1 : C7)‖ < 1) (k2 : ‖z2 - (c2 : C7)‖ < 1) (k3 : ‖z3 - (c3 : C7)‖ < 1)
    (k4 : ‖z4 - (c4 : C7)‖ < 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0)
    (hdir : Norm22.IsDir c1 c2 c3 c4) :
    ∃ rad : FPoly.FP, finW dual F a0 f0 c1 c2 c3 c4 = some rad ∧ rad.length ≤ k + 1 ∧
      fzero rad = false ∧ ‖hornerC T rad‖ < 1 := by
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℕ → C7, w0 = Function.update (Norm22.wN T W sc (c1 : C7) (c2 : C7)
      (c3 : C7) (c4 : C7) th (a0 : C7) (f0 : C7) Om n1 n2 n3) 1 om := ⟨_, rfl⟩
  obtain ⟨s0, s1, s2, s3, sD⟩ := fibre_smallW hchk hrep hTW hT ha hf hsc0 hsc hom rO r1 r2 r3
    r4 ca cf k1 k2 k3 k4 hD hP1 hPj hw0
  have hW : ‖W‖ = 1 := by
    have h := congrArg norm hTW
    rw [norm_mul, hT, one_mul, norm_one] at h
    exact h
  have hsc1 : ‖sc‖ ≤ 1 := hsc.le
  have hw0i : ∀ i, ‖w0 i‖ ≤ 1 := by
    rw [hw0]
    exact Norm22.upd_le hom (Norm22.wN_le hT.le hW.le hsc1 (TPoint.norm_nat_le_one c1)
      (TPoint.norm_nat_le_one c2) (TPoint.norm_nat_le_one c3) (TPoint.norm_nat_le_one c4)
      ((Norm22.mul_le_sc r4 (int_of_cong k4)).trans hsc1) (TPoint.norm_nat_le_one a0)
      (TPoint.norm_nat_le_one f0) ((Norm22.mul_le_sc rO hom).trans hsc1)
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
  obtain ⟨rad, h1, h2, h3, h4⟩ := dir_soundW hw0i (fibChkW_dir hfib hdir)
    (by rw [eval_dirG4_0 w0 _ c1 c2 c3 c4 e3 e4 e5 e6]; exact s0)
    (by rw [eval_dirG4_1 w0 _ c1 c2 c3 c4 e3 e4 e5 e6]; exact s1)
    (by rw [eval_dirG4_2 w0 _ c1 c2 c3 c4 e3 e4 e5 e6]; exact s2)
    (by rw [eval_dirG4_3 w0 _ c1 c2 c3 c4 e3 e4 e5 e6]; exact s3) hT0 (hU w0 e0) sD
  rw [eval_polyT, e0] at h4
  refine ⟨rad, ?_, h2, h3, h4⟩
  unfold finW
  exact h1

/-- **Phase A.** Under the hypotheses of `fibre_smallW` with the scale `Ω` itself (`ω = 1`) and
all `zᵢ` small, the check of phase A gives a contradiction. -/
theorem phaseW {dual : Bool} {F : Fam16} (hchk : famChk F = true) {a0 f0 k : ℕ}
    (hfib : fibChkW dual (famG F) (famDc F) a0 f0 k = true)
    {T W sc z1 z2 z3 z4 th a' f' Om n1 n2 n3 a b d B C r X Y : C7}
    (hrep : ChartRep16 F (Norm22.wN T W sc z1 z2 z3 z4 th a' f' Om n1 n2 n3) a b d B C r X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1)
    (hU : ∀ w : ℕ → C7, w 0 = T → ‖eval w (Norm22.unit1 dual)‖ = 1) (ha : ‖a'‖ ≤ 1)
    (hf : ‖f'‖ ≤ 1) (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (rO : sc = Om) (r1 : sc * z1 = n1)
    (r2 : sc * z2 = n2) (r3 : sc * z3 = n3) (r4 : sc * z4 = th)
    (ca : ‖a' - (a0 : C7)‖ < 1) (cf : ‖f' - (f0 : C7)‖ < 1) (k1 : ‖z1‖ < 1) (k2 : ‖z2‖ < 1)
    (k3 : ‖z3‖ < 1) (k4 : ‖z4‖ < 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0) : False := by
  have z0 : ∀ x : C7, ‖x‖ < 1 → ‖x - ((0 : ℕ) : C7)‖ < 1 := by
    intro x hx
    rw [Nat.cast_zero, sub_zero]
    exact hx
  have hom : ‖(((1 : ℕ) : C7))‖ ≤ 1 := TPoint.norm_nat_le_one 1
  have rO' : sc * (((1 : ℕ) : C7)) = Om := by rw [Nat.cast_one, mul_one, rO]
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℕ → C7, w0 = Function.update
      (Norm22.wN T W sc ((0 : ℕ) : C7) ((0 : ℕ) : C7) ((0 : ℕ) : C7) ((0 : ℕ) : C7) th (a0 : C7)
        (f0 : C7) Om n1 n2 n3) 1 ((1 : ℕ) : C7) := ⟨_, rfl⟩
  obtain ⟨s0, s1, s2, s3, sD⟩ := fibre_smallW hchk hrep hTW hT ha hf hsc0 hsc hom rO' r1 r2 r3
    r4 ca cf (z0 z1 k1) (z0 z2 k2) (z0 z3 k3) (z0 z4 k4) hD hP1 hPj hw0
  have hW : ‖W‖ = 1 := by
    have h := congrArg norm hTW
    rw [norm_mul, hT, one_mul, norm_one] at h
    exact h
  have hsc1 : ‖sc‖ ≤ 1 := hsc.le
  have hw0i : ∀ i, ‖w0 i‖ ≤ 1 := by
    rw [hw0]
    exact Norm22.upd_le hom (Norm22.wN_le hT.le hW.le hsc1 (TPoint.norm_nat_le_one 0)
      (TPoint.norm_nat_le_one 0) (TPoint.norm_nat_le_one 0) (TPoint.norm_nat_le_one 0)
      ((Norm22.mul_le_sc r4 k4.le).trans hsc1) (TPoint.norm_nat_le_one a0)
      (TPoint.norm_nat_le_one f0) ((Norm22.mul_le_sc rO' hom).trans hsc1)
      ((Norm22.mul_le_sc r1 k1.le).trans hsc1) ((Norm22.mul_le_sc r2 k2.le).trans hsc1)
      ((Norm22.mul_le_sc r3 k3.le).trans hsc1))
  have e0 : w0 0 = T := by
    rw [hw0, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Norm22.wN0]
  have e1 : w0 1 = ((1 : ℕ) : C7) := by rw [hw0, Function.update_self]
  have e3 : w0 3 = ((0 : ℕ) : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (3 : ℕ) ≠ 1), Norm22.wN3]
  have e4 : w0 4 = ((0 : ℕ) : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (4 : ℕ) ≠ 1), Norm22.wN4]
  have e5 : w0 5 = ((0 : ℕ) : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (5 : ℕ) ≠ 1), Norm22.wN5]
  have e6 : w0 6 = ((0 : ℕ) : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (6 : ℕ) ≠ 1), Norm22.wN6]
  have hT0 : ‖w0 0‖ = 1 := by
    rw [e0]
    exact hT
  have sp : ∀ p : QPoly, eval w0 (Norm22.specOne p) = eval w0 p := fun p =>
    Norm22.eval_specOne w0 p e1 e3 e4 e5 e6
  exact phase_soundW hw0i (fibChkW_facts hfib).1
    (by rw [G4.map_g0, sp]; exact s0) (by rw [G4.map_g1, sp]; exact s1)
    (by rw [G4.map_g2, sp]; exact s2) (by rw [G4.map_g3, sp]; exact s3) hT0 (hU w0 e0) sD

/-- **Lemma 16.1 at a place.** The chart represents the place for every scale; the normal
coordinates are `sc` times integral numbers with a normalized direction of residues, and the
transverse coordinate `Ω` is small. Then `‖Ω‖ ≤ ‖sc‖` (phase A), and the derivation of the
direction ends with a radical `rad` with `rad(T)` small. -/
theorem place_rootW {dual : Bool} {F : Fam16} (hchk : famChk F = true) {a0 f0 k : ℕ}
    (hfib : fibChkW dual (famG F) (famDc F) a0 f0 k = true)
    {T W sc z1 z2 z3 z4 th a' f' Om n1 n2 n3 a b d B C r X Y : C7}
    (hrep : ∀ s v1 v2 v3 v4 : C7,
      ChartRep16 F (Norm22.wN T W s v1 v2 v3 v4 th a' f' Om n1 n2 n3) a b d B C r X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1)
    (hU : ∀ w : ℕ → C7, w 0 = T → ‖eval w (Norm22.unit1 dual)‖ = 1) (ha : ‖a'‖ ≤ 1)
    (hf : ‖f'‖ ≤ 1) (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (hOm : ‖Om‖ < 1)
    (r1 : sc * z1 = n1) (r2 : sc * z2 = n2) (r3 : sc * z3 = n3) (r4 : sc * z4 = th)
    {c1 c2 c3 c4 : ℕ} (ca : ‖a' - (a0 : C7)‖ < 1) (cf : ‖f' - (f0 : C7)‖ < 1)
    (k1 : ‖z1 - (c1 : C7)‖ < 1) (k2 : ‖z2 - (c2 : C7)‖ < 1) (k3 : ‖z3 - (c3 : C7)‖ < 1)
    (k4 : ‖z4 - (c4 : C7)‖ < 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0)
    (hdir : Norm22.IsDir c1 c2 c3 c4) :
    ∃ rad : FPoly.FP, finW dual F a0 f0 c1 c2 c3 c4 = some rad ∧ rad.length ≤ k + 1 ∧
      fzero rad = false ∧ ‖hornerC T rad‖ < 1 := by
  have hOs : ‖Om‖ ≤ ‖sc‖ := by
    by_contra hlt
    push_neg at hlt
    have hO0 : Om ≠ 0 := by
      intro e
      rw [e, norm_zero] at hlt
      exact absurd hlt (not_lt.mpr (norm_nonneg sc))
    have hOpos : 0 < ‖Om‖ := norm_pos_iff.mpr hO0
    have sm : ∀ (n z : C7), sc * z = n → ‖z‖ ≤ 1 → ‖n / Om‖ < 1 := by
      intro n z hz hz1
      rw [norm_div, div_lt_one hOpos]
      exact lt_of_le_of_lt (Norm22.mul_le_sc hz hz1) hlt
    exact phaseW hchk hfib (hrep Om (n1 / Om) (n2 / Om) (n3 / Om) (th / Om)) hTW hT hU ha hf
      hO0 hOm rfl (Norm22.sc_div hO0) (Norm22.sc_div hO0) (Norm22.sc_div hO0)
      (Norm22.sc_div hO0) ca cf (sm n1 z1 r1 (int_of_cong k1)) (sm n2 z2 r2 (int_of_cong k2))
      (sm n3 z3 r3 (int_of_cong k3)) (sm th z4 r4 (int_of_cong k4)) hD hP1 hPj
  have hom : ‖Om / sc‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hsc0)]
    exact hOs
  exact normal_dirW hchk hfib (hrep sc z1 z2 z3 z4) hTW hT hU ha hf hsc0 hsc hom
    (Norm22.sc_div hsc0) r1 r2 r3 r4 ca cf k1 k2 k3 k4 hD hP1 hPj hdir

end NahmDR.Sec16
