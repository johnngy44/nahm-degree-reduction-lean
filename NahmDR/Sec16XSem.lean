import NahmDR.Sec16X
import NahmDR.Sec16WSem
import NahmDR.Lemma223

/-!
# Lemma 16.1 at a place, with five or six normal coordinates

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 16.2.
The statements of `Sec16Sem.lean` and `Sec16WSem.lean` for the layouts of `Sec16X.lean`, at an
abstract point `w` of the chart and an abstract residue point `wc`.

* `G_smallX`, `one_smallX`: the division by the scale with the extra pairs.
* `eqPX_approx`, `eq0_smallX`, `eqJ_smallX`: the four equations to first order in `L1 ++ ex`.
* `fibre_smallX`: the four polynomials of the fibre are small at the residue point, `D` is a unit.
* `fixDir`, `dirsN_spec`, `eval_fixQ`: the directions over a list of scaled coordinates.
* `normal_dirX`, `phaseX`: Lemma 16.1 and phase A at a place.
* `select_dirL`: the scale and the normalized direction of a list of small rational numbers.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.Trunc16
  NahmDR.FlatExtra NahmDR.FPoly

namespace NahmDR.Sec16

/-! ## Dividing by the scale -/

def toRWX (ex : List (ℕ × ℕ)) (e : QPoly) : QPoly :=
  cancelXW (substVar 1 (xC 26) (truncL (L2X ex) e))

def toRpiX (ex : List (ℕ × ℕ)) (e : QPoly) : QPoly := substAll (subsPiX ex) (toRWX ex e)

def toGX (ex : List (ℕ × ℕ)) (e : QPoly) : QPoly := lowerD 1 (toRpiX ex e)

theorem postGX_fst (ex : List (ℕ × ℕ)) (e : QPoly) : (postGX ex e).1 = toGX ex e := by
  unfold postGX toGX toRpiX toRWX
  with_reducible rfl

theorem postGX_snd (ex : List (ℕ × ℕ)) (e : QPoly) : (postGX ex e).2 =
    (intOK e && Norm22.varsOK Norm22.vsRW (toRWX ex e) &&
      decide (normalize (sub (toRpiX ex e) (mul (xC 2) (toGX ex e))) = []) &&
      intOK (toGX ex e)) := by
  unfold postGX toGX toRpiX toRWX
  with_reducible rfl

theorem postGX_facts {ex : List (ℕ × ℕ)} {e : QPoly} (h : (postGX ex e).2 = true) :
    intOK e = true ∧ Norm22.varsOK Norm22.vsRW (toRWX ex e) = true ∧
      normalize (sub (toRpiX ex e) (mul (xC 2) (toGX ex e))) = [] ∧
      intOK (toGX ex e) = true := by
  rw [postGX_snd] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, of_decide_eq_true h.1.2, h.2⟩

theorem layoutChk_facts {ex : List (ℕ × ℕ)} (h : layoutChk ex = true) :
    Cen22.subsChk 29 37 (subsPiX ex) = true ∧ (∀ p ∈ ex, 2 < p.2 ∧ p.2 < 26) ∧
      (L1X ex).Nodup ∧ (L2X ex).Nodup ∧ ∀ i ∈ L1X ex, i < 2 ∨ 30 ≤ i := by
  unfold layoutChk at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem L1X_sub_L2X {ex : List (ℕ × ℕ)} {i : ℕ} (hi : i ∈ L1X ex) : i ∈ L2X ex := by
  unfold L1X at hi
  unfold L2X
  rcases List.mem_append.mp hi with h | h
  · exact List.mem_append_left _ (Norm22.L1_sub_L2 h)
  · exact List.mem_append_right _ h

/-- The values of the substitutions of the scale. -/
theorem eval_subsPiX {ex : List (ℕ × ℕ)} {w : ℕ → C7} {sc om : C7}
    (h2 : w 2 = sc) (h32 : sc * om = w 32) (h33 : sc * w 3 = w 33) (h34 : sc * w 4 = w 34)
    (h35 : sc * w 5 = w 35) (h29 : sc * w 6 = w 29) (hex : ∀ p ∈ ex, sc * w p.2 = w p.1)
    (hex2 : ∀ p ∈ ex, p.2 ≠ 1) :
    ∀ ks ∈ subsPiX ex, eval (Function.update w 1 om) ks.2 = w ks.1 := by
  have hx : ∀ k, k ≠ 1 → eval (Function.update w 1 om) (mul (xC 2) (xC k)) = sc * w k := by
    intro k hk
    simp only [eval_mul, xC, eval_var]
    rw [Function.update_of_ne (by decide : (2 : ℕ) ≠ 1), Function.update_of_ne hk, h2]
  intro ks hks
  rcases List.mem_append.mp hks with h | h
  · simp only [Norm22.subsPi, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · show eval (Function.update w 1 om) (mul (xC 2) (xC 1)) = w 32
      simp only [eval_mul, xC, eval_var]
      rw [Function.update_of_ne (by decide : (2 : ℕ) ≠ 1), Function.update_self, h2, h32]
    · show eval (Function.update w 1 om) (mul (xC 2) (xC 3)) = w 33
      rw [hx 3 (by decide), h33]
    · show eval (Function.update w 1 om) (mul (xC 2) (xC 4)) = w 34
      rw [hx 4 (by decide), h34]
    · show eval (Function.update w 1 om) (mul (xC 2) (xC 5)) = w 35
      rw [hx 5 (by decide), h35]
    · show eval (Function.update w 1 om) (mul (xC 2) (xC 6)) = w 29
      rw [hx 6 (by decide), h29]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    show eval (Function.update w 1 om) (mul (xC 2) (xC p.2)) = w p.1
    rw [hx p.2 (hex2 p hp), hex p hp]

/-- **The equation divided by the scale** (`Norm22.G_small` with the extra pairs). -/
theorem G_smallX {ex : List (ℕ × ℕ)} (hlay : layoutChk ex = true) {e : QPoly}
    (hpost : (postGX ex e).2 = true) {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1)
    {sc om : C7} (hsc0 : sc ≠ 0) (hsc1 : ‖sc‖ ≤ 1) (hL : ∀ i ∈ L2X ex, ‖w i‖ ≤ ‖sc‖)
    (h026 : w 0 * w 26 = 1) (h1 : w 1 = w 26) (h2 : w 2 = sc) (h32 : sc * om = w 32)
    (h33 : sc * w 3 = w 33) (h34 : sc * w 4 = w 34) (h35 : sc * w 5 = w 35)
    (h29 : sc * w 6 = w 29) (hex : ∀ p ∈ ex, sc * w p.2 = w p.1)
    (he : ‖eval w e‖ ≤ ‖sc‖ ^ 2) :
    ‖eval (Function.update w 1 om) (toGX ex e)‖ ≤ ‖sc‖ := by
  obtain ⟨hsub, hex2, -, hnd2, -⟩ := layoutChk_facts hlay
  obtain ⟨hie, hvars, hdiv, -⟩ := postGX_facts hpost
  have ht : ‖eval w (truncL (L2X ex) e)‖ ≤ ‖sc‖ ^ 2 := by
    have h := norm_trunc_le hw (norm_nonneg sc) hsc1 hnd2 hL e hie
    have e' : eval w (truncL (L2X ex) e) =
        eval w e + -(eval w e - eval w (truncL (L2X ex) e)) := by ring
    rw [e']
    refine nle_add he ?_
    rw [norm_neg]
    exact h
  have hRW : eval w (toRWX ex e) = eval w (truncL (L2X ex) e) := by
    have e26 : eval w (xC 26) = w 1 := by rw [xC, eval_var, h1]
    rw [toRWX, UProd.eval_cancelXW w h026, eval_substVar, e26, Function.update_eq_self]
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → C7, w' = Function.update w 1 om := ⟨_, rfl⟩
  have w'k : ∀ k, k ≠ 1 → w' k = w k := by
    intro k hk
    rw [hw', Function.update_of_ne hk]
  obtain ⟨hs1, hnd⟩ := subsChk_facts hsub
  obtain ⟨w2, hw2⟩ : ∃ w2 : ℕ → C7, w2 = applyAll w' (subsPiX ex) := ⟨_, rfl⟩
  have hm : ∀ i s, (i, s) ∈ subsPiX ex → w2 i = eval w' s := by
    rw [hw2]
    exact applyAll_mem _ (subsPiX ex) hnd
  have hval := eval_subsPiX (ex := ex) (om := om) h2 h32 h33 h34 h35 h29 hex
    (fun p hp => by have := (hex2 p hp).1; omega)
  have hagree : ∀ k ∈ Norm22.vsRW, w2 k = w k := by
    intro k hk
    have hk1 : k ≠ 1 := by
      intro e1
      rw [e1] at hk
      simp [Norm22.vsRW] at hk
    by_cases hkey : ∃ s, (k, s) ∈ subsPiX ex
    · obtain ⟨s, hs⟩ := hkey
      rw [hm k s hs, hw']
      exact hval (k, s) hs
    · push_neg at hkey
      rw [hw2, applyAll_notMem w' (subsPiX ex) k (fun is his heq => hkey is.2 (by
        rw [← heq]
        exact his)), w'k k hk1]
  have hRp : eval w' (toRpiX ex e) = eval w (toRWX ex e) := by
    rw [toRpiX, UProd.eval_substAll' w' (subsPiX ex) _ hs1, ← hw2]
    exact Norm22.eval_congr_vars Norm22.vsRW (toRWX ex e) hvars hagree
  have e3 := congrArg (eval w') hdiv
  rw [eval_normalize, eval_sub, eval_mul, xC, eval_var, eval_nil, w'k 2 (by decide), h2] at e3
  have hkey : sc * eval w' (toGX ex e) = eval w (truncL (L2X ex) e) := by
    rw [← hRW, ← hRp]
    exact (sub_eq_zero.mp e3).symm
  have hpos : 0 < ‖sc‖ := norm_pos_iff.mpr hsc0
  have hmul : ‖sc‖ * ‖eval w' (toGX ex e)‖ ≤ ‖sc‖ * ‖sc‖ := by
    have e5 : ‖sc‖ * ‖eval w' (toGX ex e)‖ = ‖eval w (truncL (L2X ex) e)‖ := by
      rw [← norm_mul, hkey]
    rw [e5, ← sq]
    exact ht
  rw [← hw']
  exact le_of_mul_le_mul_left hmul hpos

/-- One equation, from the point of the chart to the residue point of the fibre. -/
theorem one_smallX {ex : List (ℕ × ℕ)} (hlay : layoutChk ex = true) {e : QPoly}
    (hpost : (postGX ex e).2 = true) {w wc : ℕ → C7} {sc om : C7} {a0 f0 : ℕ}
    (hw : ∀ i, ‖w i‖ ≤ 1) (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1)
    (hL : ∀ i ∈ L2X ex, ‖w i‖ ≤ ‖sc‖) (h026 : w 0 * w 26 = 1) (h1 : w 1 = w 26) (h2 : w 2 = sc)
    (h32 : sc * om = w 32) (h33 : sc * w 3 = w 33) (h34 : sc * w 4 = w 34)
    (h35 : sc * w 5 = w 35) (h29 : sc * w 6 = w 29) (hex : ∀ p ∈ ex, sc * w p.2 = w p.1)
    (he : ‖eval w e‖ ≤ ‖sc‖ ^ 2) (hom : ‖om‖ ≤ 1) (hwc : ∀ i, ‖wc i‖ ≤ 1)
    (hd : ∀ i, ‖w i - wc i‖ < 1) (h30 : wc 30 = (a0 : C7)) (h31 : wc 31 = (f0 : C7))
    (hc026 : wc 0 * wc 26 = 1) (hT : ‖wc 0‖ = 1) :
    ‖eval (Function.update wc 1 om) (Norm22.clearW (Norm22.specAF a0 f0 (postGX ex e).1))‖ < 1 := by
  obtain ⟨-, -, -, hiG⟩ := postGX_facts hpost
  rw [postGX_fst]
  have hG := G_smallX hlay hpost hw hsc0 hsc.le hL h026 h1 h2 h32 h33 h34 h35 h29 hex he
  have hG1 : ‖eval (Function.update w 1 om) (toGX ex e)‖ < 1 := lt_of_le_of_lt hG hsc
  have hG0 : ‖eval (Function.update wc 1 om) (toGX ex e)‖ < 1 :=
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

/-! ## The four equations -/

theorem eqPX_fst (ex : List (ℕ × ℕ)) (F : Fam16) (j : ℕ) :
    (eqPX ex F j).1 = add (psiJX ex F j).1.1 (psiJX ex F j).1.2 := by
  unfold eqPX
  with_reducible rfl

theorem eqPX_snd (ex : List (ℕ × ℕ)) (F : Fam16) (j : ℕ) :
    (eqPX ex F j).2 = (intOK (padC (BP.psiLit j)) && (psiJX ex F j).2) := by
  unfold eqPX
  with_reducible rfl

theorem psiJX_eq (ex : List (ℕ × ℕ)) (F : Fam16) (j : ℕ) :
    psiJX ex F j = substAllC (L1X ex) (subs16 F) (padC (BP.psiLit j), []) true := by
  unfold psiJX
  with_reducible rfl

theorem famGX_g0 (ex : List (ℕ × ℕ)) (F : Fam16) :
    (famGX ex F).g0 = (postGX ex (e0Of F (eqPX ex F 1).1)).1 := by
  unfold famGX
  with_reducible rfl

theorem famGX_g1 (ex : List (ℕ × ℕ)) (F : Fam16) :
    (famGX ex F).g1 = (postGX ex (eqPX ex F 2).1).1 := by
  unfold famGX
  with_reducible rfl

theorem famGX_g2 (ex : List (ℕ × ℕ)) (F : Fam16) :
    (famGX ex F).g2 = (postGX ex (eqPX ex F 3).1).1 := by
  unfold famGX
  with_reducible rfl

theorem famGX_g3 (ex : List (ℕ × ℕ)) (F : Fam16) :
    (famGX ex F).g3 = (postGX ex (eqPX ex F 4).1).1 := by
  unfold famGX
  with_reducible rfl

theorem famChkX_facts {ex : List (ℕ × ℕ)} {F : Fam16} (h : famChkX ex F = true) :
    layoutChk ex = true ∧ baseF F = true ∧ midAll = true ∧
      ((eqPX ex F 1).2 = true ∧ (eqPX ex F 2).2 = true ∧ (eqPX ex F 3).2 = true ∧
        (eqPX ex F 4).2 = true) ∧
      ((postGX ex (e0Of F (eqPX ex F 1).1)).2 = true ∧ (postGX ex (eqPX ex F 2).1).2 = true ∧
        (postGX ex (eqPX ex F 3).1).2 = true ∧ (postGX ex (eqPX ex F 4).1).2 = true) := by
  unfold famChkX at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, ⟨h.1.2.1.1.1, h.1.2.1.1.2, h.1.2.1.2, h.1.2.2⟩,
    ⟨h.2.1.1.1, h.2.1.1.2, h.2.1.2, h.2.2⟩⟩

/-- `famAllX` is the conjunction of the generic checks and of the census. -/
theorem famAllX_eq (dual : Bool) (ex : List (ℕ × ℕ)) (F : Fam16) (fibs : List (ℕ × ℕ × ℕ)) :
    famAllX dual ex F fibs = (famChkX ex F && fibs.all fun (e : ℕ × ℕ × ℕ) =>
      fibChkX dual ([3, 4, 5, 6] ++ ex.map Prod.snd) (famGX ex F) (famDc F) e.1 e.2.1 e.2.2) :=
  rfl

theorem famChkX_of_all {dual : Bool} {ex : List (ℕ × ℕ)} {F : Fam16}
    {fibs : List (ℕ × ℕ × ℕ)} (h : famAllX dual ex F fibs = true) : famChkX ex F = true := by
  rw [famAllX_eq, Bool.and_eq_true] at h
  exact h.1

theorem fibChkX_of_all {dual : Bool} {ex : List (ℕ × ℕ)} {F : Fam16}
    {fibs : List (ℕ × ℕ × ℕ)} (h : famAllX dual ex F fibs = true) {a f k : ℕ}
    (hmem : (a, f, k) ∈ fibs) :
    fibChkX dual ([3, 4, 5, 6] ++ ex.map Prod.snd) (famGX ex F) (famDc F) a f k = true := by
  rw [famAllX_eq, Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2 (a, f, k) hmem

section Chart

variable {F : Fam16} {w : ℕ → C7} {a b d B C r X Y : C7}

/-- **`Ψⱼ` to first order in `L1 ++ ex`.** -/
theorem eqPX_approx {ex : List (ℕ × ℕ)} (hlay : layoutChk ex = true) {ε : ℝ} {j : ℕ}
    (hrep : ChartRep16 F w a b d B C r X Y) (hbase : baseF F = true)
    (hmid : mid16 (BP.psiLit j) = true) (hfl : (eqPX ex F j).2 = true) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hL : ∀ i ∈ L1X ex, ‖w i‖ ≤ ε) (h01 : w 0 * w 1 = 1) :
    ‖eval w (eqPX ex F j).1 - eval (uval5 a b d B C X Y) (BP.psiLit j)‖ ≤ ε ^ 2 := by
  obtain ⟨-, -, hnd1, -, hout⟩ := layoutChk_facts hlay
  obtain ⟨hsub, -, -, -, -⟩ := baseF_facts hbase
  have hS := subs16_facts hbase
  have hfl' := hfl
  rw [eqPX_snd, Bool.and_eq_true] at hfl'
  obtain ⟨hit, hch⟩ := hfl'
  rw [psiJX_eq] at hch
  have hp0 : pairOK (L1X ex) (padC (BP.psiLit j), []) = true :=
    Norm22.pairOK_nil (L1X ex) _ hit
  have h1 := approx_substAllC hw hε0 hε1 hnd1 hL hout le_rfl h01 (subs16 F)
    (padC (BP.psiLit j), []) true hS hp0 hch
  have ep1 : (padC (BP.psiLit j), ([] : QPoly)).1 = padC (BP.psiLit j) := rfl
  have ep2 : (padC (BP.psiLit j), ([] : QPoly)).2 = [] := rfl
  have eU : eval w (substAll (subs16 F) (padC (BP.psiLit j))) =
      eval (uval5 a b d B C X Y) (BP.psiLit j) := eval_subs16 hrep hsub _ hmid
  have eZ : eval w (substAll (subs16 F) []) = 0 := by
    rw [UProd.eval_substAll' w (subs16 F) [] (subsChk_facts hsub).1, eval_nil]
  rw [← psiJX_eq ex F j, ep1, ep2, eU, eZ, add_zero] at h1
  rw [eqPX_fst, eval_add]
  exact h1

theorem eqJ_smallX {ex : List (ℕ × ℕ)} (hlay : layoutChk ex = true) {ε : ℝ} {j : ℕ}
    (hrep : ChartRep16 F w a b d B C r X Y) (hbase : baseF F = true)
    (hmid : mid16 (BP.psiLit j) = true) (hfl : (eqPX ex F j).2 = true) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hL : ∀ i ∈ L1X ex, ‖w i‖ ≤ ε) (h01 : w 0 * w 1 = 1)
    (hP : eval (uval5 a b d B C X Y) (BP.psiLit j) = 0) :
    ‖eval w (eqPX ex F j).1‖ ≤ ε ^ 2 := by
  have h := eqPX_approx hlay hrep hbase hmid hfl hw hε0 hε1 hL h01
  rw [hP, sub_zero] at h
  exact h

theorem eq0_smallX {ex : List (ℕ × ℕ)} (hlay : layoutChk ex = true) {ε : ℝ}
    (hrep : ChartRep16 F w a b d B C r X Y) (hbase : baseF F = true)
    (hmid : mid16 (BP.psiLit 1) = true) (hfl : (eqPX ex F 1).2 = true) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hL : ∀ i ∈ L1X ex, ‖w i‖ ≤ ε) (h01 : w 0 * w 1 = 1)
    (hP : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3) :
    ‖eval w (e0Of F (eqPX ex F 1).1)‖ ≤ ε ^ 2 := by
  obtain ⟨-, -, hc1, -, -⟩ := baseF_facts hbase
  have h := eqPX_approx hlay hrep hbase hmid hfl hw hε0 hε1 hL h01
  have hc : ‖eval w F.c1‖ ≤ 1 := norm_eval_int hw F.c1 hc1
  have e : eval w (e0Of F (eqPX ex F 1).1) =
      eval w F.c1 * (eval w (eqPX ex F 1).1 - eval (uval5 a b d B C X Y) (BP.psiLit 1)) := by
    unfold e0Of
    rw [eval_sub, eval_mul, eval_mul, eval_pow, hrep.D, hrep.hr, hP]
    ring
  rw [e, norm_mul]
  exact (mul_le_mul hc h (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))

end Chart

/-! ## The fibre at the residue point -/

/-- **The polynomials of the fibre at the residue point**, for an abstract point `w` of the chart
and residue point `wc`. -/
theorem fibre_smallX {ex : List (ℕ × ℕ)} {F : Fam16} (hchk : famChkX ex F = true)
    {w wc : ℕ → C7} {sc om a b d B C r X Y : C7} {a0 f0 : ℕ}
    (hrep : ChartRep16 F w a b d B C r X Y)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (hom : ‖om‖ ≤ 1)
    (hL : ∀ i ∈ L2X ex, ‖w i‖ ≤ ‖sc‖) (h026 : w 0 * w 26 = 1) (h1 : w 1 = w 26)
    (h2 : w 2 = sc) (h32 : sc * om = w 32) (h33 : sc * w 3 = w 33) (h34 : sc * w 4 = w 34)
    (h35 : sc * w 5 = w 35) (h29 : sc * w 6 = w 29) (hex : ∀ p ∈ ex, sc * w p.2 = w p.1)
    (hwc : ∀ i, ‖wc i‖ ≤ 1) (hd : ∀ i, ‖w i - wc i‖ < 1) (hc1 : wc 1 = wc 26)
    (hc30 : wc 30 = (a0 : C7)) (hc31 : wc 31 = (f0 : C7)) (hc026 : wc 0 * wc 26 = 1)
    (hcT : ‖wc 0‖ = 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0) :
    ‖eval (Function.update wc 1 om) (fibGW (famGX ex F) a0 f0).g0‖ < 1 ∧
      ‖eval (Function.update wc 1 om) (fibGW (famGX ex F) a0 f0).g1‖ < 1 ∧
      ‖eval (Function.update wc 1 om) (fibGW (famGX ex F) a0 f0).g2‖ < 1 ∧
      ‖eval (Function.update wc 1 om) (fibGW (famGX ex F) a0 f0).g3‖ < 1 ∧
      ‖eval (Function.update wc 1 om) (Norm22.clearW (Norm22.specAF a0 f0 (famDc F)))‖ = 1 := by
  obtain ⟨hlay, hbase, hmidA, ⟨f1, f2, f3, f4⟩, ⟨p0, p1, p2, p3⟩⟩ := famChkX_facts hchk
  obtain ⟨-, -, -, -, hiD⟩ := baseF_facts hbase
  have hsc1 : ‖sc‖ ≤ 1 := hsc.le
  have hL1 : ∀ i ∈ L1X ex, ‖w i‖ ≤ ‖sc‖ := fun i hi => hL i (L1X_sub_L2X hi)
  have h01 : w 0 * w 1 = 1 := by
    rw [h1]
    exact h026
  have E0 : ‖eval w (e0Of F (eqPX ex F 1).1)‖ ≤ ‖sc‖ ^ 2 :=
    eq0_smallX hlay hrep hbase (mid_facts hmidA (by simp)) f1 hw (norm_nonneg _) hsc1 hL1 h01
      hP1
  have EJ : ∀ j ∈ [2, 3, 4], (eqPX ex F j).2 = true → ‖eval w (eqPX ex F j).1‖ ≤ ‖sc‖ ^ 2 := by
    intro j hj hfl
    have hj' : j ∈ [1, 2, 3, 4] := List.mem_cons_of_mem _ hj
    exact eqJ_smallX hlay hrep hbase (mid_facts hmidA hj') hfl hw (norm_nonneg _) hsc1 hL1 h01
      (hPj j hj)
  have key : ∀ e : QPoly, (postGX ex e).2 = true → ‖eval w e‖ ≤ ‖sc‖ ^ 2 →
      ‖eval (Function.update wc 1 om)
        (Norm22.clearW (Norm22.specAF a0 f0 (postGX ex e).1))‖ < 1 :=
    fun e hpost he => one_smallX hlay hpost hw hsc0 hsc hL h026 h1 h2 h32 h33 h34 h35 h29 hex
      he hom hwc hd hc30 hc31 hc026 hcT
  have m2 : (2 : ℕ) ∈ [2, 3, 4] := by simp
  have m3 : (3 : ℕ) ∈ [2, 3, 4] := by simp
  have m4 : (4 : ℕ) ∈ [2, 3, 4] := by simp
  have small : ∀ i ∈ L2X ex, ‖w i‖ < 1 := fun i hi => lt_of_le_of_lt (hL i hi) hsc
  have mem2 : ∀ i ∈ Norm22.L2, i ∈ L2X ex := fun i hi => List.mem_append_left _ hi
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [fibGW_g0, famGX_g0]
    exact key _ p0 E0
  · rw [fibGW_g1, famGX_g1]
    exact key _ p1 (EJ 2 m2 f2)
  · rw [fibGW_g2, famGX_g2]
    exact key _ p2 (EJ 3 m3 f3)
  · rw [fibGW_g3, famGX_g3]
    exact key _ p3 (EJ 4 m4 f4)
  · have hu : ‖eval w (famD F)‖ = 1 := by
      rw [hrep.D]
      exact hD
    have hdc : ∀ i, ‖wc i - w i‖ < 1 := by
      intro i
      rw [norm_sub_rev]
      exact hd i
    have hDc := Dc_unit16 hiD hw hwc hdc hc1
      (small 32 (mem2 32 (by simp [Norm22.L2]))) (small 33 (mem2 33 (by simp [Norm22.L2])))
      (small 34 (mem2 34 (by simp [Norm22.L2]))) (small 35 (mem2 35 (by simp [Norm22.L2]))) hu om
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

/-! ## Directions over a list of scaled coordinates -/

/-- Fix the scaled coordinates `ss` to the values `cs`, in one polynomial. -/
def fixQ : List ℕ → List ℕ → QPoly → QPoly
  | s :: ss, c :: cs, p => fixQ ss cs (Norm22.sv s c p)
  | _, _, p => p

/-- Fix the scaled coordinates `ss` to the values `cs`. -/
def fixDir : List ℕ → List ℕ → G4 → G4
  | s :: ss, c :: cs, H => fixDir ss cs (H.map (Norm22.sv s c))
  | _, _, H => H

theorem fixDir_g (ss cs : List ℕ) (H : G4) :
    (fixDir ss cs H).g0 = fixQ ss cs H.g0 ∧ (fixDir ss cs H).g1 = fixQ ss cs H.g1 ∧
      (fixDir ss cs H).g2 = fixQ ss cs H.g2 ∧ (fixDir ss cs H).g3 = fixQ ss cs H.g3 := by
  induction ss generalizing cs H with
  | nil =>
    cases cs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | cons s ss ih =>
    cases cs with
    | nil => exact ⟨rfl, rfl, rfl, rfl⟩
    | cons c cs => exact ih cs (H.map (Norm22.sv s c))

theorem eval_fixQ (w : ℕ → C7) : ∀ (ss cs : List ℕ) (p : QPoly),
    (∀ q ∈ ss.zip cs, w q.1 = (q.2 : C7)) → eval w (fixQ ss cs p) = eval w p
  | [], _, p, _ => rfl
  | _ :: _, [], p, _ => rfl
  | s :: ss, c :: cs, p, h => by
    have h0 : w s = (c : C7) := h (s, c) (by simp)
    have h1 : ∀ q ∈ ss.zip cs, w q.1 = (q.2 : C7) := fun q hq => h q (by simp [hq])
    show eval w (fixQ ss cs (Norm22.sv s c p)) = eval w p
    rw [eval_fixQ w ss cs _ h1, Norm22.eval_sv w s c p h0]

/-- A normalized direction: the first nonzero value is `1`, the others are digits. -/
def IsDirL : List ℕ → Prop
  | [] => False
  | c :: cs => (c = 1 ∧ ∀ x ∈ cs, x < 7) ∨ (c = 0 ∧ IsDirL cs)

theorem dirsA_spec (dual : Bool) (Du : QPoly) (k : ℕ) : ∀ (ss : List ℕ) (H : G4) (cs : List ℕ),
    dirsA dual Du k ss H = true → cs.length = ss.length → (∀ x ∈ cs, x < 7) →
      dirChkW dual (fixDir ss cs H) Du k = true
  | [], H, [], h, _, _ => h
  | [], _, _ :: _, _, hl, _ => absurd hl (by simp)
  | _ :: _, _, [], _, hl, _ => absurd hl (by simp)
  | s :: ss, H, c :: cs, h, hl, hc => by
    have h' : ((List.range 7).all fun (x : ℕ) =>
        dirsA dual Du k ss (H.map (Norm22.sv s x))) = true := h
    have hc0 : c < 7 := hc c (by simp)
    exact dirsA_spec dual Du k ss _ cs (List.all_eq_true.mp h' c (List.mem_range.mpr hc0))
      (by simpa using hl) (fun x hx => hc x (by simp [hx]))

theorem dirsN_spec (dual : Bool) (Du : QPoly) (k : ℕ) : ∀ (ss : List ℕ) (H : G4) (cs : List ℕ),
    dirsN dual Du k ss H = true → cs.length = ss.length → IsDirL cs →
      dirChkW dual (fixDir ss cs H) Du k = true
  | _, _, [], _, _, hd => hd.elim
  | [], _, _ :: _, _, hl, _ => absurd hl (by simp)
  | s :: ss, H, c :: cs, h, hl, hd => by
    have h' : (dirsA dual Du k ss (H.map (Norm22.sv s 1)) &&
        dirsN dual Du k ss (H.map (Norm22.sv s 0))) = true := h
    rw [Bool.and_eq_true] at h'
    have hl' : cs.length = ss.length := by simpa using hl
    rcases hd with ⟨rfl, hcs⟩ | ⟨rfl, hd'⟩
    · exact dirsA_spec dual Du k ss _ cs h'.1 hl' hcs
    · exact dirsN_spec dual Du k ss _ cs h'.2 hl' hd'

/-- `ω = 1` and the scaled coordinates `0`. -/
theorem eval_specOneX (w : ℕ → C7) (h1 : w 1 = ((1 : ℕ) : C7)) :
    ∀ (ss : List ℕ), (∀ s ∈ ss, w s = ((0 : ℕ) : C7)) → ∀ p : QPoly,
      eval w (specOneX ss p) = eval w p := by
  intro ss hss p
  unfold specOneX
  have key : ∀ (ss : List ℕ), (∀ s ∈ ss, w s = ((0 : ℕ) : C7)) → ∀ q : QPoly,
      eval w (ss.foldl (fun q s => Norm22.sv s 0 q) q) = eval w q := by
    intro ss
    induction ss with
    | nil => intro _ q; rfl
    | cons s ss ih =>
      intro h q
      rw [List.foldl_cons, ih (fun t ht => h t (by simp [ht])),
        Norm22.eval_sv w s 0 q (h s (by simp))]
  rw [key ss hss, Norm22.eval_sv w 1 1 p h1]

/-! ## The census at a place -/

/-- The parts of the check of a fibre. -/
theorem fibChkX_facts {dual : Bool} {ss : List ℕ} {G : G4} {Dc : QPoly} {a f k : ℕ}
    (h : fibChkX dual ss G Dc a f k = true) :
    phaseChkX dual ss (fibGW G a f) (Norm22.clearW (Norm22.specAF a f Dc)) = true ∧
      dirsN dual (Norm22.clearW (Norm22.specAF a f Dc)) k ss (fibGW G a f) = true := by
  have h' : (phaseChkX dual ss (fibGW G a f) (Norm22.clearW (Norm22.specAF a f Dc)) &&
      dirsN dual (Norm22.clearW (Norm22.specAF a f Dc)) k ss (fibGW G a f)) = true := h
  rw [Bool.and_eq_true] at h'
  exact h'

/-- **Phase A at a point**, with the scaled coordinates `ss`. -/
theorem phase_soundX {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) {dual : Bool} {ss : List ℕ} {H : G4}
    {Du : QPoly} (h : phaseChkX dual ss H Du = true)
    (h0 : ‖eval w (H.map (specOneX ss)).g0‖ < 1) (h1 : ‖eval w (H.map (specOneX ss)).g1‖ < 1)
    (h2 : ‖eval w (H.map (specOneX ss)).g2‖ < 1) (h3 : ‖eval w (H.map (specOneX ss)).g3‖ < 1)
    (hT : ‖w 0‖ = 1) (hU : ‖eval w (Norm22.unit1 dual)‖ = 1) (hD : ‖eval w Du‖ = 1) : False := by
  unfold phaseChkX at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨o0, o1⟩, o2⟩, o3⟩, oD⟩, hpt⟩, hB⟩ := h
  have hS : ∀ s ∈ [sh (H.map (specOneX ss)).g0, sh (H.map (specOneX ss)).g1,
      sh (H.map (specOneX ss)).g2, sh (H.map (specOneX ss)).g3], ‖eval w s‖ < 1 := by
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

/-- The end of the derivation of a direction `cs` of a fibre. -/
def finX (dual : Bool) (ex : List (ℕ × ℕ)) (F : Fam16) (a0 f0 : ℕ) (cs : List ℕ) :
    Option FPoly.FP :=
  (buildWG dual (fixDir ([3, 4, 5, 6] ++ ex.map Prod.snd) cs (fibGW (famGX ex F) a0 f0))
    (Norm22.clearW (Norm22.specAF a0 f0 (famDc F)))).fin

/-- **Lemma 16.1 at a place**, at an abstract point of the chart: the residues of the scaled
coordinates `ss` are a normalized direction `cs`; the derivation ends with a radical `rad`
(depending only on the family, the fibre and the direction), and `rad(T)` is small. -/
theorem normal_dirX {dual : Bool} {ex : List (ℕ × ℕ)} {F : Fam16} (hchk : famChkX ex F = true)
    {a0 f0 k : ℕ}
    (hfib : fibChkX dual ([3, 4, 5, 6] ++ ex.map Prod.snd) (famGX ex F) (famDc F) a0 f0 k = true)
    {w wc : ℕ → C7} {sc om a b d B C r X Y : C7}
    (hrep : ChartRep16 F w a b d B C r X Y)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (hom : ‖om‖ ≤ 1)
    (hL : ∀ i ∈ L2X ex, ‖w i‖ ≤ ‖sc‖) (h026 : w 0 * w 26 = 1) (h1 : w 1 = w 26)
    (h2 : w 2 = sc) (h32 : sc * om = w 32) (h33 : sc * w 3 = w 33) (h34 : sc * w 4 = w 34)
    (h35 : sc * w 5 = w 35) (h29 : sc * w 6 = w 29) (hex : ∀ p ∈ ex, sc * w p.2 = w p.1)
    (hwc : ∀ i, ‖wc i‖ ≤ 1) (hd : ∀ i, ‖w i - wc i‖ < 1) (hc1 : wc 1 = wc 26)
    (hc30 : wc 30 = (a0 : C7)) (hc31 : wc 31 = (f0 : C7)) (hc026 : wc 0 * wc 26 = 1)
    (hcT : ‖wc 0‖ = 1) (hU : ∀ v : ℕ → C7, v 0 = wc 0 → ‖eval v (Norm22.unit1 dual)‖ = 1)
    (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0)
    {cs : List ℕ} (hlen : cs.length = ([3, 4, 5, 6] ++ ex.map Prod.snd).length)
    (hdir : IsDirL cs)
    (hres : ∀ q ∈ ([3, 4, 5, 6] ++ ex.map Prod.snd).zip cs, wc q.1 = (q.2 : C7))
    (hss1 : ∀ s ∈ [3, 4, 5, 6] ++ ex.map Prod.snd, s ≠ 1) :
    ∃ rad : FPoly.FP, finX dual ex F a0 f0 cs = some rad ∧ rad.length ≤ k + 1 ∧
      fzero rad = false ∧ ‖hornerC (wc 0) rad‖ < 1 := by
  obtain ⟨s0, s1, s2, s3, sD⟩ := fibre_smallX hchk hrep hw hsc0 hsc hom hL h026 h1 h2 h32 h33
    h34 h35 h29 hex hwc hd hc1 hc30 hc31 hc026 hcT hD hP1 hPj
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℕ → C7, w0 = Function.update wc 1 om := ⟨_, rfl⟩
  rw [← hw0] at s0 s1 s2 s3 sD
  have hw0i : ∀ i, ‖w0 i‖ ≤ 1 := by
    rw [hw0]
    exact Norm22.upd_le hom hwc
  have e0 : w0 0 = wc 0 := by rw [hw0, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
  have hT0 : ‖w0 0‖ = 1 := by
    rw [e0]
    exact hcT
  have hres0 : ∀ q ∈ ([3, 4, 5, 6] ++ ex.map Prod.snd).zip cs, w0 q.1 = (q.2 : C7) := by
    intro q hq
    rw [hw0, Function.update_of_ne (hss1 q.1 (List.of_mem_zip hq).1)]
    exact hres q hq
  obtain ⟨g0, g1, g2, g3⟩ := fixDir_g ([3, 4, 5, 6] ++ ex.map Prod.snd) cs
    (fibGW (famGX ex F) a0 f0)
  have hchkd := dirsN_spec dual _ k _ _ cs (fibChkX_facts hfib).2 hlen hdir
  obtain ⟨rad, h1', h2', h3', h4'⟩ := dir_soundW hw0i hchkd
    (by rw [g0, eval_fixQ w0 _ _ _ hres0]; exact s0)
    (by rw [g1, eval_fixQ w0 _ _ _ hres0]; exact s1)
    (by rw [g2, eval_fixQ w0 _ _ _ hres0]; exact s2)
    (by rw [g3, eval_fixQ w0 _ _ _ hres0]; exact s3) hT0 (hU w0 e0) sD
  rw [eval_polyT, e0] at h4'
  refine ⟨rad, ?_, h2', h3', h4'⟩
  unfold finX
  exact h1'

/-- **Phase A**, at an abstract point: if `Ω` is the scale (`ω = 1`) and all scaled
coordinates are small, the check of phase A gives a contradiction. -/
theorem phaseX {dual : Bool} {ex : List (ℕ × ℕ)} {F : Fam16} (hchk : famChkX ex F = true)
    {a0 f0 k : ℕ}
    (hfib : fibChkX dual ([3, 4, 5, 6] ++ ex.map Prod.snd) (famGX ex F) (famDc F) a0 f0 k = true)
    {w wc : ℕ → C7} {sc a b d B C r X Y : C7}
    (hrep : ChartRep16 F w a b d B C r X Y)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1)
    (hL : ∀ i ∈ L2X ex, ‖w i‖ ≤ ‖sc‖) (h026 : w 0 * w 26 = 1) (h1 : w 1 = w 26)
    (h2 : w 2 = sc) (h32 : sc = w 32) (h33 : sc * w 3 = w 33) (h34 : sc * w 4 = w 34)
    (h35 : sc * w 5 = w 35) (h29 : sc * w 6 = w 29) (hex : ∀ p ∈ ex, sc * w p.2 = w p.1)
    (hwc : ∀ i, ‖wc i‖ ≤ 1) (hd : ∀ i, ‖w i - wc i‖ < 1) (hc1 : wc 1 = wc 26)
    (hc30 : wc 30 = (a0 : C7)) (hc31 : wc 31 = (f0 : C7)) (hc026 : wc 0 * wc 26 = 1)
    (hcT : ‖wc 0‖ = 1) (hU : ∀ v : ℕ → C7, v 0 = wc 0 → ‖eval v (Norm22.unit1 dual)‖ = 1)
    (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3)
    (hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0)
    (hzero : ∀ s ∈ [3, 4, 5, 6] ++ ex.map Prod.snd, wc s = ((0 : ℕ) : C7))
    (hss1 : ∀ s ∈ [3, 4, 5, 6] ++ ex.map Prod.snd, s ≠ 1) : False := by
  have hom : ‖(((1 : ℕ) : C7))‖ ≤ 1 := TPoint.norm_nat_le_one 1
  have h32' : sc * (((1 : ℕ) : C7)) = w 32 := by rw [Nat.cast_one, mul_one, h32]
  obtain ⟨s0, s1, s2, s3, sD⟩ := fibre_smallX hchk hrep hw hsc0 hsc hom hL h026 h1 h2 h32' h33
    h34 h35 h29 hex hwc hd hc1 hc30 hc31 hc026 hcT hD hP1 hPj
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℕ → C7, w0 = Function.update wc 1 ((1 : ℕ) : C7) := ⟨_, rfl⟩
  rw [← hw0] at s0 s1 s2 s3 sD
  have hw0i : ∀ i, ‖w0 i‖ ≤ 1 := by
    rw [hw0]
    exact Norm22.upd_le hom hwc
  have e0 : w0 0 = wc 0 := by rw [hw0, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
  have e1 : w0 1 = ((1 : ℕ) : C7) := by rw [hw0, Function.update_self]
  have hz0 : ∀ s ∈ [3, 4, 5, 6] ++ ex.map Prod.snd, w0 s = ((0 : ℕ) : C7) := by
    intro s hs
    rw [hw0, Function.update_of_ne (hss1 s hs)]
    exact hzero s hs
  have hT0 : ‖w0 0‖ = 1 := by
    rw [e0]
    exact hcT
  have sp : ∀ p : QPoly, eval w0 (specOneX ([3, 4, 5, 6] ++ ex.map Prod.snd) p) = eval w0 p :=
    eval_specOneX w0 e1 _ hz0
  exact phase_soundX hw0i (fibChkX_facts hfib).1
    (by rw [G4.map_g0, sp]; exact s0) (by rw [G4.map_g1, sp]; exact s1)
    (by rw [G4.map_g2, sp]; exact s2) (by rw [G4.map_g3, sp]; exact s3) hT0 (hU w0 e0) sD

/-! ## The scale and the direction of a list -/

/-- Residues for every element of a list. -/
theorem exists_forall₂ {P : C7 → ℕ → Prop} : ∀ ns : List C7,
    (∀ m ∈ ns, ∃ c : ℕ, c < 7 ∧ P m c) → ∃ cs : List ℕ, List.Forall₂ P ns cs ∧ ∀ c ∈ cs, c < 7
  | [], _ => ⟨[], List.Forall₂.nil, fun c hc => absurd hc (by simp)⟩
  | m :: ns, h => by
    obtain ⟨c, hc7, hc⟩ := h m (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨cs, hcs, h7⟩ := exists_forall₂ ns fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨c :: cs, List.Forall₂.cons hc hcs, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hc7
    · exact h7 x hx'

/-- **The scale and the direction** of a list of small rational numbers, not all `0`: the first
one of the largest norm is the scale `s`, and the residues of the quotients by `s` are a
normalized direction. -/
theorem select_dirL : ∀ (ns : List C7), (∀ n ∈ ns, Lemma223.IsRat n) → (∃ n ∈ ns, n ≠ 0) →
    (∀ n ∈ ns, ‖n‖ < 1) →
    ∃ (s : C7) (cs : List ℕ), Lemma223.IsRat s ∧ s ≠ 0 ∧ ‖s‖ < 1 ∧ (∀ n ∈ ns, ‖n‖ ≤ ‖s‖) ∧
      IsDirL cs ∧ List.Forall₂ (fun n (c : ℕ) => ‖n / s - (c : C7)‖ < 1) ns cs
  | [], _, hne, _ => by
    obtain ⟨n, hn, -⟩ := hne
    exact absurd hn (by simp)
  | n :: ns, hq, hne, hs => by
    classical
    by_cases hmax : ∀ m ∈ ns, ‖m‖ ≤ ‖n‖
    · have hn0 : n ≠ 0 := by
        intro h0
        obtain ⟨m, hm, hm0⟩ := hne
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hm0 h0
        · have h := hmax m hm'
          rw [h0, norm_zero] at h
          exact hm0 (norm_le_zero_iff.mp h)
      obtain ⟨cs, hcs, h7⟩ := exists_forall₂ (P := fun m c => ‖m / n - (c : C7)‖ < 1) ns
        fun m hm => Lemma223.res_div (hq m (List.mem_cons_of_mem _ hm))
          (hq n (List.mem_cons.mpr (Or.inl rfl))) hn0 (hmax m hm)
      refine ⟨n, 1 :: cs, hq n (List.mem_cons.mpr (Or.inl rfl)), hn0, hs n (List.mem_cons.mpr (Or.inl rfl)), ?_,
        ?_, List.Forall₂.cons (Lemma223.res_one hn0) hcs⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact le_refl _
        · exact hmax m hm'
      · show (1 = 1 ∧ ∀ x ∈ cs, x < 7) ∨ (1 = 0 ∧ IsDirL cs)
        exact Or.inl ⟨rfl, h7⟩
    · push_neg at hmax
      obtain ⟨m, hm, hlt⟩ := hmax
      have hm0 : m ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hlt
        exact absurd hlt (not_lt.mpr (norm_nonneg n))
      obtain ⟨s, cs, qs, hs0, hss, hle, hdir, hf⟩ := select_dirL ns
        (fun x hx => hq x (List.mem_cons_of_mem _ hx)) ⟨m, hm, hm0⟩
        (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      have hns : ‖n‖ < ‖s‖ := lt_of_lt_of_le hlt (hle m hm)
      refine ⟨s, 0 :: cs, qs, hs0, hss, ?_, ?_, List.Forall₂.cons (Lemma223.res_zero hns) hf⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hns.le
        · exact hle x hx'
      · show (0 = 1 ∧ ∀ x ∈ cs, x < 7) ∨ (0 = 0 ∧ IsDirL cs)
        exact Or.inr ⟨rfl, hdir⟩

end NahmDR.Sec16
