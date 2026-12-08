import NahmDR.Sec16H
import NahmDR.Sec16XSem

/-!
# Lemma 16.1 at the half-shift representatives: the semantics

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 16.1 and
16.3. The statements of `Sec16XSem.lean` for the layout `ex7` with the constant term moved to
`u = x₃₆` (`Sec16H.lean`), at an abstract point `w` of the chart (with `w 36 = uv`) and an
abstract residue point `wc`.

* `eval_uFix`, `eval_cut36`, `G_smallU`, `one_smallU`, `fibre_smallU`: the four polynomials of
  the fibre are small at the residue point, `D` is a unit.
* `phaseU`: phase A.
* `dir_soundH`, `dirsAH_spec`, `normal_dirH`: the census from the rows `1, 2, 3`.
* `no_placeU`: the third row is a unit, so there is no place.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.FPoly

namespace NahmDR.Sec16

/-! ## The constant term moved to `u` -/

/-- At a point with `x₃₆ = uv`, `uFix` does not change the value. -/
theorem eval_uFix {uv : ℕ} (huv : uv ≠ 0) (L : List ℕ) (p : QPoly) {w : ℕ → C7}
    (hu : w 36 = (uv : C7)) : eval w (uFix uv L p) = eval w p := by
  have hu0 : (uv : C7) ≠ 0 := Nat.cast_ne_zero.mpr huv
  unfold uFix
  rw [eval_add, eval_sub, eval_mul, eval_smul, xC, eval_var, hu, map_div₀, map_one,
    map_natCast, ← mul_assoc, mul_one_div_cancel hu0, one_mul]
  ring

/-! ## Cutting the monomials to `36` variables -/

section Cut

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem evalMonAux_allZero (v : ℕ → R) :
    ∀ (m : Mon) (i : ℕ), (m.all fun e => e == 0) = true → evalMonAux v i m = 1
  | [], _, _ => rfl
  | e :: es, i, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have e1 : evalMonAux v i (e :: es) = v i ^ e * evalMonAux v (i + 1) es := rfl
    rw [e1, h.1, pow_zero, one_mul]
    exact evalMonAux_allZero v es (i + 1) h.2

theorem evalMonAux_take (v : ℕ → R) :
    ∀ (m : Mon) (i n : ℕ), ((m.drop n).all fun e => e == 0) = true →
      evalMonAux v i (m.take n) = evalMonAux v i m
  | [], _, _, _ => by rw [List.take_nil]
  | e :: es, i, 0, h => by
    have e1 : evalMonAux v i ((e :: es).take 0) = 1 := rfl
    rw [e1, evalMonAux_allZero v (e :: es) i h]
  | e :: es, i, n + 1, h => by
    have h' : ((es.drop n).all fun e => e == 0) = true := h
    have e1 : evalMonAux v i ((e :: es).take (n + 1)) =
        v i ^ e * evalMonAux v (i + 1) (es.take n) := rfl
    have e2 : evalMonAux v i (e :: es) = v i ^ e * evalMonAux v (i + 1) es := rfl
    rw [e1, e2, evalMonAux_take v es (i + 1) n h']

/-- **Cutting the monomials** does not change the value when nothing is cut away. -/
theorem eval_cut36 (v : ℕ → R) {p : QPoly} (h : cut36OK p = true) :
    eval v (cut36 p) = eval v p := by
  rw [cut36, eval_normalize, eval_eq_sum, eval_eq_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨m, c⟩ := t
  have hm : ((m.drop 36).all fun e => e == 0) = true := by
    unfold cut36OK at h
    rw [List.all_eq_true] at h
    exact h (m, c) ht
  have hmon : evalMon v (m.take 36) = evalMon v m := evalMonAux_take v m 0 36 hm
  simp only [Function.comp_apply]
  rw [hmon]

end Cut

def toRWU (uv : ℕ) (e : QPoly) : QPoly :=
  uFix uv (L2X ex7) (cancelXW (substVar 1 (xC 26) (truncL (L2X ex7) e)))

def toRpiU (uv : ℕ) (e : QPoly) : QPoly := cut36 (substAll (subsPiX ex7) (toRWU uv e))

def toGU (uv : ℕ) (e : QPoly) : QPoly := lowerD 1 (toRpiU uv e)

theorem postGU_fst (uv : ℕ) (e : QPoly) : (postGU uv e).1 = toGU uv e := by
  unfold postGU toGU toRpiU toRWU
  with_reducible rfl

theorem postGU_snd (uv : ℕ) (e : QPoly) : (postGU uv e).2 =
    (intOK e && Norm22.varsOK vsRWU (toRWU uv e) &&
      cut36OK (substAll (subsPiX ex7) (toRWU uv e)) &&
      decide (normalize (sub (toRpiU uv e) (mul (xC 2) (toGU uv e))) = []) &&
      intOK (toGU uv e)) := by
  unfold postGU toGU toRpiU toRWU
  with_reducible rfl

theorem postGU_facts {uv : ℕ} {e : QPoly} (h : (postGU uv e).2 = true) :
    intOK e = true ∧ Norm22.varsOK vsRWU (toRWU uv e) = true ∧
      cut36OK (substAll (subsPiX ex7) (toRWU uv e)) = true ∧
      normalize (sub (toRpiU uv e) (mul (xC 2) (toGU uv e))) = [] ∧
      intOK (toGU uv e) = true := by
  rw [postGU_snd] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, of_decide_eq_true h.1.2, h.2⟩

/-- **The equation divided by the scale**, the constant term moved to `u`. -/
theorem G_smallU {uv : ℕ} (huv : uv ≠ 0) (hlay : layoutChk ex7 = true) {e : QPoly}
    (hpost : (postGU uv e).2 = true) {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1)
    {sc om : C7} (hsc0 : sc ≠ 0) (hsc1 : ‖sc‖ ≤ 1) (hL : ∀ i ∈ L2X ex7, ‖w i‖ ≤ ‖sc‖)
    (h026 : w 0 * w 26 = 1) (h1 : w 1 = w 26) (h2 : w 2 = sc) (h32 : sc * om = w 32)
    (h33 : sc * w 3 = w 33) (h34 : sc * w 4 = w 34) (h35 : sc * w 5 = w 35)
    (h29 : sc * w 6 = w 29) (hex : ∀ p ∈ ex7, sc * w p.2 = w p.1) (hu : w 36 = (uv : C7))
    (he : ‖eval w e‖ ≤ ‖sc‖ ^ 2) :
    ‖eval (Function.update w 1 om) (toGU uv e)‖ ≤ ‖sc‖ := by
  obtain ⟨hsub, hex2, -, hnd2, -⟩ := layoutChk_facts hlay
  obtain ⟨hie, hvars, hcut, hdiv, -⟩ := postGU_facts hpost
  have ht : ‖eval w (truncL (L2X ex7) e)‖ ≤ ‖sc‖ ^ 2 := by
    have h := norm_trunc_le hw (norm_nonneg sc) hsc1 hnd2 hL e hie
    have e' : eval w (truncL (L2X ex7) e) =
        eval w e + -(eval w e - eval w (truncL (L2X ex7) e)) := by ring
    rw [e']
    refine nle_add he ?_
    rw [norm_neg]
    exact h
  have hRW : eval w (toRWU uv e) = eval w (truncL (L2X ex7) e) := by
    have e26 : eval w (xC 26) = w 1 := by rw [xC, eval_var, h1]
    rw [toRWU, eval_uFix huv _ _ hu, UProd.eval_cancelXW w h026, eval_substVar, e26,
      Function.update_eq_self]
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → C7, w' = Function.update w 1 om := ⟨_, rfl⟩
  have w'k : ∀ k, k ≠ 1 → w' k = w k := by
    intro k hk
    rw [hw', Function.update_of_ne hk]
  obtain ⟨hs1, hnd⟩ := subsChk_facts hsub
  obtain ⟨w2, hw2⟩ : ∃ w2 : ℕ → C7, w2 = applyAll w' (subsPiX ex7) := ⟨_, rfl⟩
  have hm : ∀ i s, (i, s) ∈ subsPiX ex7 → w2 i = eval w' s := by
    rw [hw2]
    exact applyAll_mem _ (subsPiX ex7) hnd
  have hval := eval_subsPiX (ex := ex7) (om := om) h2 h32 h33 h34 h35 h29 hex
    (fun p hp => by have := (hex2 p hp).1; omega)
  have hagree : ∀ k ∈ vsRWU, w2 k = w k := by
    intro k hk
    have hk1 : k ≠ 1 := by
      intro e1
      rw [e1] at hk
      simp [vsRWU, Norm22.vsRW] at hk
    by_cases hkey : ∃ s, (k, s) ∈ subsPiX ex7
    · obtain ⟨s, hs⟩ := hkey
      rw [hm k s hs, hw']
      exact hval (k, s) hs
    · push_neg at hkey
      rw [hw2, applyAll_notMem w' (subsPiX ex7) k (fun is his heq => hkey is.2 (by
        rw [← heq]
        exact his)), w'k k hk1]
  have hRp : eval w' (toRpiU uv e) = eval w (toRWU uv e) := by
    rw [toRpiU, eval_cut36 w' hcut, UProd.eval_substAll' w' (subsPiX ex7) _ hs1, ← hw2]
    exact Norm22.eval_congr_vars vsRWU (toRWU uv e) hvars hagree
  have e3 := congrArg (eval w') hdiv
  rw [eval_normalize, eval_sub, eval_mul, xC, eval_var, eval_nil, w'k 2 (by decide), h2] at e3
  have hkey : sc * eval w' (toGU uv e) = eval w (truncL (L2X ex7) e) := by
    rw [← hRW, ← hRp]
    exact (sub_eq_zero.mp e3).symm
  have hpos : 0 < ‖sc‖ := norm_pos_iff.mpr hsc0
  have hmul : ‖sc‖ * ‖eval w' (toGU uv e)‖ ≤ ‖sc‖ * ‖sc‖ := by
    have e5 : ‖sc‖ * ‖eval w' (toGU uv e)‖ = ‖eval w (truncL (L2X ex7) e)‖ := by
      rw [← norm_mul, hkey]
    rw [e5, ← sq]
    exact ht
  rw [← hw']
  exact le_of_mul_le_mul_left hmul hpos

/-- One equation, from the point of the chart to the residue point of the fibre. -/
theorem one_smallU {uv : ℕ} (huv : uv ≠ 0) (hlay : layoutChk ex7 = true) {e : QPoly}
    (hpost : (postGU uv e).2 = true) {w wc : ℕ → C7} {sc om : C7}
    (hw : ∀ i, ‖w i‖ ≤ 1) (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1)
    (hL : ∀ i ∈ L2X ex7, ‖w i‖ ≤ ‖sc‖) (h026 : w 0 * w 26 = 1) (h1 : w 1 = w 26)
    (h2 : w 2 = sc) (h32 : sc * om = w 32) (h33 : sc * w 3 = w 33) (h34 : sc * w 4 = w 34)
    (h35 : sc * w 5 = w 35) (h29 : sc * w 6 = w 29) (hex : ∀ p ∈ ex7, sc * w p.2 = w p.1)
    (hu : w 36 = (uv : C7)) (he : ‖eval w e‖ ≤ ‖sc‖ ^ 2) (hom : ‖om‖ ≤ 1)
    (hwc : ∀ i, ‖wc i‖ ≤ 1) (hd : ∀ i, ‖w i - wc i‖ < 1) (h30 : wc 30 = ((0 : ℕ) : C7))
    (h31 : wc 31 = ((0 : ℕ) : C7)) (hc026 : wc 0 * wc 26 = 1) (hT : ‖wc 0‖ = 1) :
    ‖eval (Function.update wc 1 om) (Norm22.clearW (Norm22.specAF 0 0 (postGU uv e).1))‖ <
      1 := by
  obtain ⟨-, -, -, -, hiG⟩ := postGU_facts hpost
  rw [postGU_fst]
  have hG := G_smallU huv hlay hpost hw hsc0 hsc.le hL h026 h1 h2 h32 h33 h34 h35 h29 hex hu he
  have hG1 : ‖eval (Function.update w 1 om) (toGU uv e)‖ < 1 := lt_of_le_of_lt hG hsc
  have hG0 : ‖eval (Function.update wc 1 om) (toGU uv e)‖ < 1 :=
    Norm22.res_small hiG (Norm22.upd_le hom hw) (Norm22.upd_le hom hwc)
      (Norm22.upd_sub_lt (Norm22.nself om) hd) hG1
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

/-! ## The checks of a half-shift family -/

theorem famGU_g0 (uv : ℕ) (F : Fam16) :
    (famGU uv F).g0 = (postGU uv (e0Of F (eqPX ex7 F 1).1)).1 := by
  unfold famGU
  with_reducible rfl

theorem famGU_g1 (uv : ℕ) (F : Fam16) : (famGU uv F).g1 = (postGU uv (eqPX ex7 F 2).1).1 := by
  unfold famGU
  with_reducible rfl

theorem famGU_g2 (uv : ℕ) (F : Fam16) : (famGU uv F).g2 = (postGU uv (eqPX ex7 F 3).1).1 := by
  unfold famGU
  with_reducible rfl

theorem famGU_g3 (uv : ℕ) (F : Fam16) : (famGU uv F).g3 = (postGU uv (eqPX ex7 F 4).1).1 := by
  unfold famGU
  with_reducible rfl

theorem famChkU_facts {uv : ℕ} {F : Fam16} (h : famChkU uv F = true) :
    layoutChk ex7 = true ∧ baseF F = true ∧ midAll = true ∧
      ((eqPX ex7 F 1).2 = true ∧ (eqPX ex7 F 2).2 = true ∧ (eqPX ex7 F 3).2 = true ∧
        (eqPX ex7 F 4).2 = true) ∧
      ((postGU uv (e0Of F (eqPX ex7 F 1).1)).2 = true ∧ (postGU uv (eqPX ex7 F 2).1).2 = true ∧
        (postGU uv (eqPX ex7 F 3).1).2 = true ∧ (postGU uv (eqPX ex7 F 4).1).2 = true) := by
  unfold famChkU at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, ⟨h.1.2.1.1.1, h.1.2.1.1.2, h.1.2.1.2, h.1.2.2⟩,
    ⟨h.2.1.1.1, h.2.1.1.2, h.2.1.2, h.2.2⟩⟩

/-- `famAllH` is the conjunction of the generic checks and of the census. -/
theorem famAllH_eq (uv : ℕ) (dual : Bool) (F : Fam16) (flat : List (List ℕ)) (k : ℕ) :
    famAllH uv dual F flat k = (famChkU uv F && fibChkH dual flat (famGU uv F) (famDc F) k) :=
  rfl

theorem famChkU_of_allH {uv : ℕ} {dual : Bool} {F : Fam16} {flat : List (List ℕ)} {k : ℕ}
    (h : famAllH uv dual F flat k = true) : famChkU uv F = true := by
  rw [famAllH_eq, Bool.and_eq_true] at h
  exact h.1

theorem fibChkH_of_allH {uv : ℕ} {dual : Bool} {F : Fam16} {flat : List (List ℕ)} {k : ℕ}
    (h : famAllH uv dual F flat k = true) : fibChkH dual flat (famGU uv F) (famDc F) k = true := by
  rw [famAllH_eq, Bool.and_eq_true] at h
  exact h.2

/-- `famAll3` is the conjunction of the generic checks and of the unit check. -/
theorem famAll3_eq (uv : ℕ) (dual : Bool) (F : Fam16) :
    famAll3 uv dual F = (famChkU uv F && unit3Chk dual (famGU uv F) (famDc F)) :=
  rfl

theorem famChkU_of_all3 {uv : ℕ} {dual : Bool} {F : Fam16} (h : famAll3 uv dual F = true) :
    famChkU uv F = true := by
  rw [famAll3_eq, Bool.and_eq_true] at h
  exact h.1

theorem unit3Chk_of_all3 {uv : ℕ} {dual : Bool} {F : Fam16} (h : famAll3 uv dual F = true) :
    unit3Chk dual (famGU uv F) (famDc F) = true := by
  rw [famAll3_eq, Bool.and_eq_true] at h
  exact h.2

theorem fibChkH_facts {dual : Bool} {flat : List (List ℕ)} {G : G4} {Dc : QPoly} {k : ℕ}
    (h : fibChkH dual flat G Dc k = true) :
    phaseChkX dual ss7 (fibGW G 0 0) (Norm22.clearW (Norm22.specAF 0 0 Dc)) = true ∧
      Norm22.varsOK vsNo6 (fibGW G 0 0).g1 = true ∧
      Norm22.varsOK vsNo6 (fibGW G 0 0).g2 = true ∧
      Norm22.varsOK vsNo6 (fibGW G 0 0).g3 = true ∧
      Norm22.varsOK vsNo6 (Norm22.clearW (Norm22.specAF 0 0 Dc)) = true ∧
      dirsAH dual (Norm22.clearW (Norm22.specAF 0 0 Dc)) k flat [] ssH
        (((fibGW G 0 0).map (Norm22.sv 6 0)).map (Norm22.sv 9 1)) = true := by
  have h' : (phaseChkX dual ss7 (fibGW G 0 0) (Norm22.clearW (Norm22.specAF 0 0 Dc)) &&
      Norm22.varsOK vsNo6 (fibGW G 0 0).g1 && Norm22.varsOK vsNo6 (fibGW G 0 0).g2 &&
      Norm22.varsOK vsNo6 (fibGW G 0 0).g3 &&
      Norm22.varsOK vsNo6 (Norm22.clearW (Norm22.specAF 0 0 Dc)) &&
      dirsAH dual (Norm22.clearW (Norm22.specAF 0 0 Dc)) k flat [] ssH
        (((fibGW G 0 0).map (Norm22.sv 6 0)).map (Norm22.sv 9 1))) = true := h
  simp only [Bool.and_eq_true] at h'
  exact ⟨h'.1.1.1.1.1, h'.1.1.1.1.2, h'.1.1.1.2, h'.1.1.2, h'.1.2, h'.2⟩

theorem unit3Chk_facts {dual : Bool} {G : G4} {Dc : QPoly} (h : unit3Chk dual G Dc = true) :
    phaseChkX dual ss7 (fibGW G 0 0) (Norm22.clearW (Norm22.specAF 0 0 Dc)) = true ∧
      smallOK (normalize (sub (Norm22.sv 9 1 (fibGW G 0 0).g3) (specU (fibGW G 0 0).g3))) =
        true ∧
      Norm22.phaseChk dual (specU (fibGW G 0 0).g3) (Norm22.clearW (Norm22.specAF 0 0 Dc)) =
        true := by
  have h' : (phaseChkX dual ss7 (fibGW G 0 0) (Norm22.clearW (Norm22.specAF 0 0 Dc)) &&
      smallOK (normalize (sub (Norm22.sv 9 1 (fibGW G 0 0).g3) (specU (fibGW G 0 0).g3))) &&
      Norm22.phaseChk dual (specU (fibGW G 0 0).g3)
        (Norm22.clearW (Norm22.specAF 0 0 Dc))) = true := h
  simp only [Bool.and_eq_true] at h'
  exact ⟨h'.1.1, h'.1.2, h'.2⟩

/-! ## The fibre at the residue point -/

/-- **The polynomials of the fibre at the residue point** (half-shift layout), for an abstract
point `w` of the chart with `u = uv`, and its residue point `wc`. -/
theorem fibre_smallU {uv : ℕ} (huv : uv ≠ 0) {F : Fam16} (hchk : famChkU uv F = true)
    {w wc : ℕ → C7} {sc om a b d B C r X Y : C7}
    (hrep : ChartRep16 F w a b d B C r X Y)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (hom : ‖om‖ ≤ 1)
    (hL : ∀ i ∈ L2X ex7, ‖w i‖ ≤ ‖sc‖) (h026 : w 0 * w 26 = 1) (h1 : w 1 = w 26)
    (h2 : w 2 = sc) (h32 : sc * om = w 32) (h33 : sc * w 3 = w 33) (h34 : sc * w 4 = w 34)
    (h35 : sc * w 5 = w 35) (h29 : sc * w 6 = w 29) (hex : ∀ p ∈ ex7, sc * w p.2 = w p.1)
    (hu : w 36 = (uv : C7))
    (hwc : ∀ i, ‖wc i‖ ≤ 1) (hd : ∀ i, ‖w i - wc i‖ < 1) (hc1 : wc 1 = wc 26)
    (hc30 : wc 30 = ((0 : ℕ) : C7)) (hc31 : wc 31 = ((0 : ℕ) : C7)) (hc026 : wc 0 * wc 26 = 1)
    (hcT : ‖wc 0‖ = 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0) :
    ‖eval (Function.update wc 1 om) (fibGW (famGU uv F) 0 0).g0‖ < 1 ∧
      ‖eval (Function.update wc 1 om) (fibGW (famGU uv F) 0 0).g1‖ < 1 ∧
      ‖eval (Function.update wc 1 om) (fibGW (famGU uv F) 0 0).g2‖ < 1 ∧
      ‖eval (Function.update wc 1 om) (fibGW (famGU uv F) 0 0).g3‖ < 1 ∧
      ‖eval (Function.update wc 1 om) (Norm22.clearW (Norm22.specAF 0 0 (famDc F)))‖ = 1 := by
  obtain ⟨hlay, hbase, hmidA, ⟨f1, f2, f3, f4⟩, ⟨p0, p1, p2, p3⟩⟩ := famChkU_facts hchk
  obtain ⟨-, -, -, -, hiD⟩ := baseF_facts hbase
  have hsc1 : ‖sc‖ ≤ 1 := hsc.le
  have hL1 : ∀ i ∈ L1X ex7, ‖w i‖ ≤ ‖sc‖ := fun i hi => hL i (L1X_sub_L2X hi)
  have h01 : w 0 * w 1 = 1 := by
    rw [h1]
    exact h026
  have E0 : ‖eval w (e0Of F (eqPX ex7 F 1).1)‖ ≤ ‖sc‖ ^ 2 :=
    eq0_smallX hlay hrep hbase (mid_facts hmidA (by simp)) f1 hw (norm_nonneg _) hsc1 hL1 h01
      hP1
  have EJ : ∀ j ∈ [2, 3, 4], (eqPX ex7 F j).2 = true → ‖eval w (eqPX ex7 F j).1‖ ≤ ‖sc‖ ^ 2 := by
    intro j hj hfl
    have hj' : j ∈ [1, 2, 3, 4] := List.mem_cons_of_mem _ hj
    exact eqJ_smallX hlay hrep hbase (mid_facts hmidA hj') hfl hw (norm_nonneg _) hsc1 hL1 h01
      (hPj j hj)
  have key : ∀ e : QPoly, (postGU uv e).2 = true → ‖eval w e‖ ≤ ‖sc‖ ^ 2 →
      ‖eval (Function.update wc 1 om)
        (Norm22.clearW (Norm22.specAF 0 0 (postGU uv e).1))‖ < 1 :=
    fun e hpost he => one_smallU huv hlay hpost hw hsc0 hsc hL h026 h1 h2 h32 h33 h34 h35 h29
      hex hu he hom hwc hd hc30 hc31 hc026 hcT
  have m2 : (2 : ℕ) ∈ [2, 3, 4] := by simp
  have m3 : (3 : ℕ) ∈ [2, 3, 4] := by simp
  have m4 : (4 : ℕ) ∈ [2, 3, 4] := by simp
  have small : ∀ i ∈ L2X ex7, ‖w i‖ < 1 := fun i hi => lt_of_le_of_lt (hL i hi) hsc
  have mem2 : ∀ i ∈ Norm22.L2, i ∈ L2X ex7 := fun i hi => List.mem_append_left _ hi
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [fibGW_g0, famGU_g0]
    exact key _ p0 E0
  · rw [fibGW_g1, famGU_g1]
    exact key _ p1 (EJ 2 m2 f2)
  · rw [fibGW_g2, famGU_g2]
    exact key _ p2 (EJ 3 m3 f3)
  · rw [fibGW_g3, famGU_g3]
    exact key _ p3 (EJ 4 m4 f4)
  · have hu' : ‖eval w (famD F)‖ = 1 := by
      rw [hrep.D]
      exact hD
    have hdc : ∀ i, ‖wc i - w i‖ < 1 := by
      intro i
      rw [norm_sub_rev]
      exact hd i
    have hDc := Dc_unit16 hiD hw hwc hdc hc1
      (small 32 (mem2 32 (by simp [Norm22.L2]))) (small 33 (mem2 33 (by simp [Norm22.L2])))
      (small 34 (mem2 34 (by simp [Norm22.L2]))) (small 35 (mem2 35 (by simp [Norm22.L2]))) hu'
      om
    refine Norm22.fib_unit ?_ ?_ ?_ ?_ hDc
    · rw [Function.update_of_ne (by decide : (30 : ℕ) ≠ 1)]
      exact hc30
    · rw [Function.update_of_ne (by decide : (31 : ℕ) ≠ 1)]
      exact hc31
    · rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
        Function.update_of_ne (by decide : (26 : ℕ) ≠ 1)]
      exact hc026
    · rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
      exact hcT

/-! ## Phase A -/

/-- **Phase A** at an abstract point of the half-shift chart: if `Ω` is the scale (`ω = 1`) and
all scaled coordinates are small, the check of phase A gives a contradiction. -/
theorem phaseU {dual : Bool} {uv : ℕ} (huv : uv ≠ 0) {F : Fam16} (hchk : famChkU uv F = true)
    (hph : phaseChkX dual ss7 (fibGW (famGU uv F) 0 0)
      (Norm22.clearW (Norm22.specAF 0 0 (famDc F))) = true)
    {w wc : ℕ → C7} {sc a b d B C r X Y : C7}
    (hrep : ChartRep16 F w a b d B C r X Y)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1)
    (hL : ∀ i ∈ L2X ex7, ‖w i‖ ≤ ‖sc‖) (h026 : w 0 * w 26 = 1) (h1 : w 1 = w 26)
    (h2 : w 2 = sc) (h32 : sc = w 32) (h33 : sc * w 3 = w 33) (h34 : sc * w 4 = w 34)
    (h35 : sc * w 5 = w 35) (h29 : sc * w 6 = w 29) (hex : ∀ p ∈ ex7, sc * w p.2 = w p.1)
    (hu : w 36 = (uv : C7))
    (hwc : ∀ i, ‖wc i‖ ≤ 1) (hd : ∀ i, ‖w i - wc i‖ < 1) (hc1 : wc 1 = wc 26)
    (hc30 : wc 30 = ((0 : ℕ) : C7)) (hc31 : wc 31 = ((0 : ℕ) : C7)) (hc026 : wc 0 * wc 26 = 1)
    (hcT : ‖wc 0‖ = 1) (hU : ∀ v : ℕ → C7, v 0 = wc 0 → ‖eval v (Norm22.unit1 dual)‖ = 1)
    (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0)
    (hzero : ∀ s ∈ ss7, wc s = ((0 : ℕ) : C7)) : False := by
  have hss1 : ∀ s ∈ ss7, s ≠ 1 := by decide
  have hom : ‖(((1 : ℕ) : C7))‖ ≤ 1 := TPoint.norm_nat_le_one 1
  have h32' : sc * (((1 : ℕ) : C7)) = w 32 := by rw [Nat.cast_one, mul_one, h32]
  obtain ⟨s0, s1, s2, s3, sD⟩ := fibre_smallU huv hchk hrep hw hsc0 hsc hom hL h026 h1 h2 h32'
    h33 h34 h35 h29 hex hu hwc hd hc1 hc30 hc31 hc026 hcT hD hP1 hPj
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℕ → C7, w0 = Function.update wc 1 ((1 : ℕ) : C7) := ⟨_, rfl⟩
  rw [← hw0] at s0 s1 s2 s3 sD
  have hw0i : ∀ i, ‖w0 i‖ ≤ 1 := by
    rw [hw0]
    exact Norm22.upd_le hom hwc
  have e0 : w0 0 = wc 0 := by rw [hw0, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
  have e1 : w0 1 = ((1 : ℕ) : C7) := by rw [hw0, Function.update_self]
  have hz0 : ∀ s ∈ ss7, w0 s = ((0 : ℕ) : C7) := by
    intro s hs
    rw [hw0, Function.update_of_ne (hss1 s hs)]
    exact hzero s hs
  have hT0 : ‖w0 0‖ = 1 := by
    rw [e0]
    exact hcT
  have sp : ∀ p : QPoly, eval w0 (specOneX ss7 p) = eval w0 p := eval_specOneX w0 e1 _ hz0
  exact phase_soundX hw0i hph
    (by rw [G4.map_g0, sp]; exact s0) (by rw [G4.map_g1, sp]; exact s1)
    (by rw [G4.map_g2, sp]; exact s2) (by rw [G4.map_g3, sp]; exact s3) hT0 (hU w0 e0) sD

/-! ## The census from the rows 1–3 -/

/-- **A checked direction**, from the rows `1, 2, 3`. -/
theorem dir_soundH {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) {dual : Bool} {H : G4} {Du : QPoly}
    {k : ℕ} (h : dirChkH dual H Du k = true) (h1 : ‖eval w H.g1‖ < 1)
    (h2 : ‖eval w H.g2‖ < 1) (h3 : ‖eval w H.g3‖ < 1) (hT : ‖w 0‖ = 1)
    (hU : ‖eval w (Norm22.unit1 dual)‖ = 1) (hD : ‖eval w Du‖ = 1) :
    ∃ rad : FPoly.FP, (buildHG dual H Du).fin = some rad ∧ rad.length ≤ k + 1 ∧
      fzero rad = false ∧ ‖eval w (polyT rad)‖ < 1 := by
  unfold dirChkH at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, oD⟩, hB⟩ := h
  refine chkW_sound hw hB ?_ (Norm22.units_ok oD hT hU hD)
  intro s hs
  rcases List.mem_cons.mp hs with e | hs
  · rw [e, eval_sh _ _ o1]
    exact h1
  rcases List.mem_cons.mp hs with e | hs
  · rw [e, eval_sh _ _ o2]
    exact h2
  rw [List.mem_singleton.mp hs, eval_sh _ _ o3]
  exact h3

theorem dirsAH_spec (dual : Bool) (Du : QPoly) (k : ℕ) (flat : List (List ℕ)) :
    ∀ (acc ss : List ℕ) (H : G4) (cs : List ℕ),
      dirsAH dual Du k flat acc ss H = true → cs.length = ss.length → (∀ x ∈ cs, x < 7) →
        acc.reverse ++ cs ∉ flat → dirChkH dual (fixDir ss cs H) Du k = true
  | acc, [], H, [], h, _, _, hfl => by
    have h' : (decide (acc.reverse ∈ flat) || dirChkH dual H Du k) = true := h
    rw [Bool.or_eq_true] at h'
    rw [List.append_nil] at hfl
    rcases h' with h' | h'
    · exact absurd (of_decide_eq_true h') hfl
    · exact h'
  | _, [], _, _ :: _, _, hl, _, _ => absurd hl (by simp)
  | _, _ :: _, _, [], _, hl, _, _ => absurd hl (by simp)
  | acc, s :: ss, H, c :: cs, h, hl, hc, hfl => by
    have h' : ((List.range 7).all fun (x : ℕ) =>
        dirsAH dual Du k flat (x :: acc) ss (H.map (Norm22.sv s x))) = true := h
    have hc7 : c < 7 := hc c (List.mem_cons_self ..)
    have hcs := List.all_eq_true.mp h' c (List.mem_range.mpr hc7)
    have e : fixDir (s :: ss) (c :: cs) H = fixDir ss cs (H.map (Norm22.sv s c)) := rfl
    rw [e]
    refine dirsAH_spec dual Du k flat (c :: acc) ss _ cs hcs (by simpa using hl)
      (fun x hx => hc x (List.mem_cons_of_mem _ hx)) ?_
    rw [List.reverse_cons, List.append_assoc]
    exact hfl

/-- The radical of a direction of a half-shift family. -/
def finH (dual : Bool) (uv : ℕ) (F : Fam16) (cs : List ℕ) : Option FPoly.FP :=
  (buildHG dual (fixDir ssH cs (((fibGW (famGU uv F) 0 0).map (Norm22.sv 6 0)).map
    (Norm22.sv 9 1))) (Norm22.clearW (Norm22.specAF 0 0 (famDc F)))).fin

/-- **Lemma 16.1 at a place of a half-shift family**, at an abstract point: the residues of the
scaled coordinates `b, d, B, C, a` are `cs` (not flat), the scaled `u` is `1`; the derivation of
the rows `1, 2, 3` ends with a radical `rad`, and `rad(T)` is small. -/
theorem normal_dirH {dual : Bool} {uv : ℕ} (huv : uv ≠ 0) {F : Fam16} {flat : List (List ℕ)}
    {k : ℕ} (hchk : famChkU uv F = true)
    (hfib : fibChkH dual flat (famGU uv F) (famDc F) k = true)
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
    {cs : List ℕ} (hlen : cs.length = ssH.length) (hc7 : ∀ x ∈ cs, x < 7) (hfl : cs ∉ flat)
    (hres : ∀ q ∈ ssH.zip cs, wc q.1 = (q.2 : C7)) (hc9 : wc 9 = ((1 : ℕ) : C7)) :
    ∃ rad : FPoly.FP, finH dual uv F cs = some rad ∧ rad.length ≤ k + 1 ∧
      fzero rad = false ∧ ‖hornerC (wc 0) rad‖ < 1 := by
  obtain ⟨-, s1, s2, s3, sD⟩ := fibre_smallU huv hchk hrep hw hsc0 hsc hom hL h026 h1 h2 h32
    h33 h34 h35 h29 hex hu hwc hd hc1 hc30 hc31 hc026 hcT hD hP1 hPj
  obtain ⟨-, v1, v2, v3, vD, hdirs⟩ := fibChkH_facts hfib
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
  have hchkd := dirsAH_spec dual _ k flat [] ssH _ cs hdirs hlen hc7 (by simpa using hfl)
  obtain ⟨rad, h1', h2', h3', h4'⟩ := dir_soundH hw0i hchkd
    (by rw [g1, G4.map_g1, G4.map_g1, ev]; exact t1)
    (by rw [g2, G4.map_g2, G4.map_g2, ev]; exact t2)
    (by rw [g3, G4.map_g3, G4.map_g3, ev]; exact t3) hT0 (hU w0 e0) tD
  rw [eval_polyT, e0] at h4'
  refine ⟨rad, ?_, h2', h3', h4'⟩
  unfold finH
  exact h1'

/-! ## No place -/

/-- **There is no place** when the third row is a unit (`unit3Chk`), at an abstract point of the
chart with `u = uv` and `ω` small, and its residue point with the scaled `u` equal to `1`. -/
theorem no_placeU {dual : Bool} {uv : ℕ} (huv : uv ≠ 0) {F : Fam16}
    (hchk : famChkU uv F = true) (h3 : unit3Chk dual (famGU uv F) (famDc F) = true)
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
    (hc9 : wc 9 = ((1 : ℕ) : C7)) : False := by
  obtain ⟨-, -, -, s3, sD⟩ := fibre_smallU huv hchk hrep hw hsc0 hsc hom hL h026 h1 h2 h32 h33
    h34 h35 h29 hex hu hwc hd hc1 hc30 hc31 hc026 hcT hD hP1 hPj
  obtain ⟨-, hsm, hph3⟩ := unit3Chk_facts h3
  obtain ⟨w1, hw1⟩ : ∃ w1 : ℕ → C7, w1 = Function.update wc 1 om := ⟨_, rfl⟩
  rw [← hw1] at s3 sD
  have hw1i : ∀ i, ‖w1 i‖ ≤ 1 := by
    rw [hw1]
    exact Norm22.upd_le hom hwc
  have e0 : w1 0 = wc 0 := by rw [hw1, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
  have hT1 : ‖w1 0‖ = 1 := by
    rw [e0]
    exact hcT
  have e9 : w1 9 = ((1 : ℕ) : C7) := by
    rw [hw1, Function.update_of_ne (by decide : (9 : ℕ) ≠ 1)]
    exact hc9
  set H := fibGW (famGU uv F) 0 0 with hH
  have a1 : eval w1 (Norm22.sv 9 1 H.g3) = eval w1 H.g3 := Norm22.eval_sv w1 9 1 _ e9
  have a2 : ‖eval w1 (Norm22.sv 9 1 H.g3) - eval w1 (specU H.g3)‖ < 1 := by
    have h := norm_eval_small hw1i _ hsm
    rwa [eval_normalize, eval_sub] at h
  have a3 : ‖eval w1 (specU H.g3)‖ < 1 := by
    have e : eval w1 (specU H.g3) = eval w1 (Norm22.sv 9 1 H.g3) +
        -(eval w1 (Norm22.sv 9 1 H.g3) - eval w1 (specU H.g3)) := by ring
    rw [e]
    refine nlt_add (by rw [a1]; exact s3) ?_
    rw [norm_neg]
    exact a2
  exact Norm22.phase_sound hw1i hph3 a3 hT1 (hU w1 e0) sD

end NahmDR.Sec16
